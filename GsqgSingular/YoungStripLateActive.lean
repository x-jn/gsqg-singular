/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateCell
public import GsqgSingular.YoungStripLateCompat

@[expose] public section

/-!
# Nonconstant horizontal forcing from a genuine younger layer
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Filter MeasureTheory
open Horizontal.Capped
open PreparedYoung (potential Accurate packetGrid)
open PV.Convolution (square square_one taper_mem green green_eq green_differentiable)
open EarlyKernel (outer)
open PacketBudget (radius)
open LateGraph (Moving)
open scoped Real Topology

namespace Late

variable {G : Grid} {k α l d R : ℝ} {θ : Field}

section

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- On either vertical band there is a positive contribution from
a neighborhood of zero. The sign uses the actual Fourier normalization. -/
theorem center_positive (ha : 1 < α) (hb : α < 2) (hd : 8 ≤ d)
    (h : Accurate α d R θ) (hn : ∀ x, 0 ≤ θ x)
    (hp : ∀ᶠ x in 𝓝 (0 : Point), 0 < θ x)
    {y : ℝ} (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) :
    0 < potential α d θ (0,y) := by
  let z : Point := (0,y)
  let F := outer d * green α
  have hc : 0 < -(PV.coefficient α / α) :=
    neg_pos.mpr (div_neg_of_neg_of_pos (PV.coefficient_neg ha hb) (zero_lt_one.trans ha))
  have hD : 0 < d := by linarith only [hd]
  have hr : PV.radius z = |y| := by simp [PV.radius,PV.sqLen,z,Real.sqrt_sq_eq_abs]
  have h₀ : z ≠ 0 := by
    intro hz
    have he : y = 0 := congrArg Prod.snd hz
    norm_num [he] at hy
  have h₁ (x : Point) : 0 ≤ F x := by
    have ho : 0 ≤ outer d x :=
      mul_nonneg (taper_mem (EarlyKernel.dilate d x).1).1 (taper_mem (EarlyKernel.dilate d x).2).1
    rw [show F x = outer d x * green α x from rfl,green_eq]
    exact mul_nonneg ho (mul_nonneg hc.le (Real.rpow_nonneg (PV.radius_nonneg _) _))
  have h₂ : outer d z = 1 := by
    change square (EarlyKernel.dilate d z) = 1
    apply square_one
    rw [EarlyKernel.radius_dilate hD,inv_mul_le_iff₀ hD,hr]
    linarith only [hy',hd]
  have h₃ : 0 < F (z-0) := by
    rw [sub_zero,show F z = outer d z * green α z from rfl,h₂,one_mul,green_eq,hr]
    exact mul_pos hc (Real.rpow_pos_of_pos (by linarith only [hy] : 0 < |y|) _)
  have h₄ : ContinuousAt F (z-0) := by
    rw [sub_zero]
    exact (EarlyKernel.outer_smooth d).continuous.continuousAt.mul
      (green_differentiable α h₀).continuousAt
  have h₅ : ContinuousAt (fun x : Point => F (z-x)) 0 :=
    h₄.comp (show ContinuousAt (fun x : Point => z-x) 0 from
      continuousAt_const.sub continuousAt_id)
  obtain ⟨hi,he,_,_⟩ := h.2.2.2.1 z hy
  rw [he]
  refine (integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (hn x) (h₁ (z-x))) hi).mpr ?_
  apply volume.measure_pos_of_mem_nhds (x:=(0:Point))
  filter_upwards [hp,h₅.eventually (lt_mem_nhds h₃)] with x hθ hF
  exact (mul_pos hθ hF).ne'

end

section

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {K : ℝ≥0∞}
    {W : Weights Y} {m : ℕ} {ε : ℝ}
    {u : Space G K W (domain ε) m}

theorem oscillates (h : Hermitian u) (s : Y) (y : domain ε) {x x' : ℝ}
    (hne : field u s (x,y) ≠ field u s (x',y)) :
    ∃ j : ℤ, j ≠ 0 ∧ atom u s y j ≠ 0 := by
  by_contra! hz
  apply hne
  apply Complex.ofReal_injective
  rw [← eval_field h,← eval_field h,
    ← (eval_hasSum u s y x).tsum_eq,← (eval_hasSum u s y x').tsum_eq]
  apply tsum_congr
  intro j
  by_cases hj : j = 0
  · simp [hj,phase]
  rw [hz j hj,mul_zero,mul_zero]

theorem shifted_band (he : ε ≤ 1/10) (hr : Hermitian u)
    (hu : ‖(normalize G K W).map (domain ε) m u‖ ≤ 1/32) (s : Y) (x : ℝ) (y : domain ε) :
    1/2 ≤ |y.val + field u s (x,y)| ∧ |y.val + field u s (x,y)| ≤ 3/2 := by
  have h := eval_le x s y ((normalize G K W).map (domain ε) m u)
  rw [normalize_eval,eval_field hr,Complex.norm_real,Real.norm_eq_abs,
    show (uniform W).w s = 1 from rfl,one_mul] at h
  obtain ⟨hl,hh⟩ := abs_le.mp (h.trans hu)
  rcases y.property with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [abs_of_nonpos (by linarith : y.val + field u s (x,y) ≤ 0)]
    constructor <;> linarith
  rw [abs_of_nonneg (by linarith : 0 ≤ y.val + field u s (x,y))]
  constructor <;> linarith

end

section

variable {X : Type*} [TopologicalSpace X] {P : Moving}
    {ε C H T D : ℝ} {m : ℕ}
    {a : X → Path} {τ : X → P.Time → Icc 0 T} {L U : X → P.Time → ℝ}
    {g : X → Graph P.W ε C H l m → Graph P.W ε C H l m}

/-- No horizontal mean can remove this forcing. At every point in the
vertical domain there is at least one nonzero horizontal mode. Its
index can depend on the graph, time, parameter and vertical point. -/
theorem MovingEstimates.active (h : MovingEstimates P ε α C H l D m a τ L U g)
    (ha : 1 < α) (hb : α < 2)
    (he : ε ≤ 1/10) (z : X) (s : P.Time) (hU : 0 < U z s)
    (hcell : PhysicalCell (packetGrid H l) (L z s) α l (a z (τ z s)))
    (hn : ∀ x, 0 ≤ a z (τ z s) x) (hp : ∀ᶠ x in 𝓝 (0:Point), 0 < a z (τ z s) x)
    {u : Graph P.W ε C H l m} (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32)
    (hr : Hermitian u) (y : domain ε) :
    0 < field (g z u) s (0,y) ∧ field (g z u) s (π * (packetGrid H l).N,y) = 0 ∧
      ∃ j : ℤ, j ≠ 0 ∧ atom (g z u) s y j ≠ 0 := by
  let G := packetGrid H l
  have hm : 0 < π * G.N := mul_pos Real.pi_pos (Nat.cast_pos.mpr G.positive)
  have h₀ : 0 < field (g z u) s (0,y) := by
    obtain ⟨h₁,h₂⟩ := shifted_band he hr hu s 0 y
    rw [h.field_physical z hu hr s 0 y (by rw [abs_zero]; exact hm.le),zero_div]
    exact mul_pos hU (center_positive ha hb hcell.large hcell.accurate hn hp h₁ h₂)
  have h₁ : field (g z u) s (π * G.N,y) = 0 := by
    have hR : radius α 25 l ≤ |π * G.N / L z s| := by
      rw [abs_of_pos (div_pos hm hcell.positive)]
      exact hcell.half.le.trans_eq (by change G.period / L z s / 2 = _; unfold Grid.period; ring)
    have hv := (hcell.accurate.2.2.2.2.1
      (π * G.N / L z s,y.val + field u s (π * G.N,y)) hR).1
    rw [h.field_physical z hu hr s _ y (abs_of_pos hm).le,hv,mul_zero]
  exact ⟨h₀,h₁,oscillates (h.real z hu hr) s y (h₀.ne'.trans_eq h₁.symm)⟩

end

open FrameChain Scales
open TrialUpdate (Trials)

set_option maxHeartbeats 1400000 in
/-- Every trial with a strictly younger layer gives a genuinely
oscillatory exterior trace on every real graph in the analytic ball.
This statement concerns the young field itself. Cancellation with
another source would require a separate argument. -/
theorem trial_active {lo hi c C τ : ℝ} (ha : 1 < α) (hb : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo ≤ hi) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first →
    ∀ (W : ℕ → Schauder.Window), (∀ j, (0:Point) ∈ (W j).plateau) →
    ∀ (B : ℝ) (n i : ℕ), i+1 < n →
    ∀ (y : Trials W α b first c C → Stage b), FrameChain.Family y →
    (∀ z, (y z).admissible c C τ i) →
      let X := Trials W α b first c C
      let l := Scales.L b i
      let G := packetGrid C l
      let a := fun z => TrialYoung.movingData ha hb.le B n i z (y z)
      ∀ {P : Moving} {ε Cₘ D : ℝ} {m : ℕ} {σ : X → P.Time → Icc 0 (T b)}
        {L U : X → P.Time → ℝ} {g : X → Graph P.W ε Cₘ C l m → Graph P.W ε Cₘ C l m},
      MovingEstimates P ε α Cₘ C l D m a σ L U g → ε ≤ 1/10 →
      ∀ f ∈ Icc lo hi, ∀ z s, 0 < U z s →
        L z s = TimeChange.freq f (T b) (y z).F.g (σ z s) →
      ∀ u, ‖plain P.W ε Cₘ C l m u‖ ≤ 1/32 → Hermitian u → ∀ w : domain ε,
        0 < field (g z u) s (0,w) ∧ field (g z u) s (π * G.N,w) = 0 ∧
        ∃ j : ℤ, j ≠ 0 ∧ atom (g z u) s w j ≠ 0 := by
  filter_upwards [trial_cell ha hb hc hC ht ht' hlo hhi] with b h
  intro first hfirst W hW B n i hn y hy had X l G a P ε Cₘ D m σ L U g hg he f hf z s hU hL
  have hcell : PhysicalCell G (L z s) α l (a z (σ z s)) := by
    rw [hL]
    exact h first hfirst W B n i y hy had f hf z _ (σ z s).property
  obtain ⟨h₁,h₂⟩ := Origin.moving_positive ha hb hfirst hW B hn z (y z) (σ z s)
  exact fun _ hu hr => hg.active ha hb he z s hU hcell h₁ h₂ hu hr

end Late
end GsqgSingular.YoungStrip

