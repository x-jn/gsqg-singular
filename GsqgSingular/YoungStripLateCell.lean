/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateSmooth
public import GsqgSingular.YoungStripOrigin

@[expose] public section

/-!
# The physical comparison cell over the entire stage
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Filter FrameChain Scales
open Horizontal.Capped (Grid)
open PreparedYoung (potential Accurate packetGrid)
open PacketBudget (radius boxSize)
open Synthesis (rotatedGradient)
open TrialUpdate (Trials)
open scoped ContDiff Real Topology

namespace Late

variable {G : Grid} {k α l : ℝ} {θ : Field}

/-- Support and integrability conditions used for removing the periodic
copies. The all-stage theorem below constructs them at the physical
frequency, including before the joining time. -/
structure PhysicalCell (G : Grid) (k α l : ℝ) (θ : Field) : Prop where
  positive : 0 < k
  room : 4 * radius α 25 l < G.period / k
  large : 8 ≤ radius α 20 l
  accurate : Accurate α (radius α 20 l) (radius α 25 l) θ

namespace PhysicalCell

variable (h : PhysicalCell G k α l θ)

include h

theorem half : radius α 25 l < G.period/k/2 := by
  linarith only [h.room,PacketBudget.radius_pos α 25 l]

theorem smooth : ContDiff ℝ ∞ (repeated G k (potential α (radius α 20 l) θ)) :=
  (repeated_accurate h.positive h.half h.accurate).1

theorem chart (x : ℝ) (hx : |x| ≤ π * G.N) (y : ℝ) :
    let φ := potential α (radius α 20 l) θ
    let z : Point := (x/k,y)
    repeated G k φ =ᶠ[𝓝 z] φ ∧
    (1/2 ≤ |y| → rotatedGradient (repeated G k φ) z =
      EarlyKernel.Kd α (radius α 20 l) θ z) := by
  intro φ z
  have he := (repeated_accurate h.positive h.half h.accurate).2.2.2.1
    z (scaled_cell G h.positive hx)
  exact ⟨he.1,he.2.2⟩

/-- The source and its increment in the iteration may use the old
potential plus the single physical copy throughout the closed cell. -/
theorem stream (Ψ : Field) :
    ∀ x, |x| ≤ π * G.N → ∀ y,
      (Ψ + repeated G k (potential α (radius α 20 l) θ)) (x/k,y) =
        (Ψ + potential α (radius α 20 l) θ) (x/k,y) := by
  intro x hx y
  rw [Pi.add_apply,Pi.add_apply,(h.chart x hx y).1.eq_of_nhds]

theorem stream_on (Ψ : Field) {R : ℝ} (hR : R ≤ π * G.N) :
    ∀ x, |x| ≤ R → ∀ y,
      (Ψ + repeated G k (potential α (radius α 20 l) θ)) (x/k,y) =
        (Ψ + potential α (radius α 20 l) θ) (x/k,y) :=
  fun x hx => h.stream Ψ x (hx.trans hR)

theorem jets {Ψ : Field} (hΨ : ContDiff ℝ ∞ Ψ) :
    let φ := potential α (radius α 20 l) θ
    ContDiff ℝ ∞ (Ψ + repeated G k φ) ∧ ContDiff ℝ ∞ (Ψ + φ) ∧
    ∀ x, |x| ≤ π * G.N → ∀ y, ∀ j : ℕ,
      iteratedFDeriv ℝ j (Ψ + repeated G k φ) (x/k,y) =
        iteratedFDeriv ℝ j (Ψ + φ) (x/k,y) := by
  intro φ
  refine ⟨hΨ.add h.smooth,hΨ.add h.accurate.1,?_⟩
  intro x hx y j
  have he : Ψ + repeated G k φ =ᶠ[𝓝 (x/k,y)] Ψ + φ := by
    filter_upwards [(h.chart x hx y).1] with p hp
    exact congrArg (Ψ p + ·) hp
  exact (he.iteratedFDeriv ℝ j).eq_of_nhds

theorem velocity {Ψ : Field} (x : ℝ) (hx : |x| ≤ π * G.N) (y : ℝ)
    (hy : 1/2 ≤ |y|) (hΨ : DifferentiableAt ℝ Ψ (x/k,y)) :
    let z : Point := (x/k,y)
    rotatedGradient (Ψ + repeated G k (potential α (radius α 20 l) θ)) z =
      rotatedGradient Ψ z + EarlyKernel.Kd α (radius α 20 l) θ z := by
  intro z
  let Φ := repeated G k (potential α (radius α 20 l) θ)
  have hΦ : DifferentiableAt ℝ Φ z := h.smooth.differentiable (by simp) z
  rw [← (h.chart x hx y).2 hy]
  unfold rotatedGradient
  rw [fderiv_add hΨ hΦ]
  apply Prod.ext
  · change -(fderiv ℝ Ψ z (0,1) + fderiv ℝ Φ z (0,1)) =
      -(fderiv ℝ Ψ z (0,1)) + -(fderiv ℝ Φ z (0,1))
    ring
  · rfl

end PhysicalCell

/-- On the full physical time interval the frequency need only satisfy
the coarse exponential estimate. This avoids imposing a late-time
polynomial bound on the initial part of the trajectory. -/
theorem trial_cell {lo hi c C τ : ℝ} (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo ≤ hi) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials W α b first c C → Stage b), FrameChain.Family y →
    (∀ z, (y z).admissible c C τ i) →
      let l := L b i
      let G := packetGrid C l
      ∀ f ∈ Icc lo hi, ∀ z, ∀ t ∈ Icc 0 (T b),
        PhysicalCell G (TimeChange.freq f (T b) (y z).F.g t) α l
          (TrialYoung.movingData ha hu.le B n i z (y z) t) := by
  filter_upwards [PreparedYoung.trial_preparation ha hu hc hC ht ht' hlo hhi 1 0,
    eventually_all_L (PreparedYoung.packet_period (zero_le_one.trans hC) α)]
      with b hs hp first hfirst W B n i y hy had l G f hf z t h
  obtain ⟨hr,hθ,hf'⟩ := hs first hfirst W B n i y hy had
  obtain ⟨h₁,h₂⟩ := (hf' f hf).2 z t h
  have hl := L_pos b i
  have hk := (show 0 < lo/(L b i)^2 by positivity).trans_le h₁
  refine ⟨hk,?_,hr.2.1,hθ.accurate ha hu hr z h⟩
  have h₃ := hp i _ hk h₂
  rw [PreparedYoung.mesh,div_div_eq_mul_div] at h₃
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (support_box ha l) (by norm_num)) h₃

end Late
end GsqgSingular.YoungStrip

