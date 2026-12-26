/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungCell
public import GsqgSingular.YoungStripProduct
public import GsqgSingular.LateGraphMask
public import GsqgSingular.Horizontal.LatticeInverse
public import GsqgSingular.Horizontal.VerticalSmooth

@[expose] public section

/-!
# Absorption of the moving young source by every packet cutoff

The field and its derivative cutoff are identified in the actual capped
space. Equality on one physical cell suffices by inversion, including all
jet coordinates on the two closed intervals.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set Filter MeasureTheory Real
open scoped Topology ENNReal

namespace GsqgSingular.PreparedYoung
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Admissible CutBound eta etaCoeff dxCoeff)
open StripTimes (q q_pos)
open PacketBudget (radius radius_pos)
open YoungStrip (eval)

section
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  {W : Weights Y} {G : Grid} {K ρ ε Δ B c : ℝ} {i m : ℕ}
  {E : Set ℝ} [CompactSpace E]

def Inside (Δ : ℝ) {κ : ℝ≥0∞} (u : Space G κ W E m) : Prop :=
  ∀ t x, |x| ≤ G.period/2 → Δ/8 ≤ |x| → synth G κ W E m x t u = 0

theorem cell_ext {κ : ℝ≥0∞} {u v : Space G κ W E m}
    (he : ∀ t x, |x| ≤ G.period/2 → synth G κ W E m x t u = synth G κ W E m x t v) :
    u = v := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [inversion u,inversion v]
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun x hx =>
    congrArg (fun a => phase G (-j) x • a) (he t x (abs_le.mpr hx))

theorem inside_eval {κ : ℝ≥0∞} {u : Space G κ W (domain ε) m}
    (he : 0 < ε) (he' : ε ≤ 1/10)
    (h : ∀ t x, |x| ≤ π*G.N → Δ/8 ≤ |x| → ∀ y, eval G κ W m x t y u = 0) :
    Inside Δ u := by
  intro t x hx hy
  apply coord_zero_injective _ m (domain_geometry he he').1 (domain_geometry he he').2
  rw [map_zero]
  exact ContinuousMap.ext fun y => h t x
    (by rwa [show π*(G.N:ℝ) = G.period/2 by rw [Grid.period]; ring]) hy y

theorem Inside.sub {κ : ℝ≥0∞} {u v : Space G κ W E m}
    (hu : Inside Δ u) (hv : Inside Δ v) : Inside Δ (u-v) := by
  intro t x hx ht
  rw [map_sub,hu t x hx ht,hv t x hx ht,sub_zero]

theorem local_eta (hΔ : 0 < Δ) (hf : LateGraph.Fits G Δ i)
    {x : ℝ} (hx : |x| ≤ Δ/8) :
    eta G Δ i =ᶠ[𝓝 x] fun _ => 1 := by
  have hmid : Δ ≤ ((i:ℝ)+2-1/8)*Δ :=
    le_mul_of_one_le_left hΔ.le (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hcell : Δ ≤ G.period/2 := le_trans
    (le_mul_of_one_le_left hΔ.le
      (by linarith [Nat.cast_nonneg (α:=ℝ) i] : (1:ℝ) ≤ (i:ℝ)+2+1/8)) hf
  have h : |x| < Δ := by linarith
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with y hy
  exact LateGraph.eta_one hΔ (hy.le.trans hcell) (hy.le.trans hmid)

theorem Inside.mask {u : Space G (ENNReal.ofReal K) W E m}
    (hu : Inside Δ u) (hΔ : 0 < Δ)
    (a : Admissible W K ρ) (hb : CutBound G Δ i m K ρ B c) :
    a.mask G E m (etaCoeff G Δ i) u = u ∧
    a.mask G E m (dxCoeff G (etaCoeff G Δ i)) u = 0 := by
  constructor
  · apply cell_ext
    intro t x hx
    rw [a.eta_mask hb]
    rcases le_total (Δ/8) |x| with ht|ht
    · rw [hu t x hx ht,smul_zero]
    rw [(local_eta hΔ hb.fits ht).eq_of_nhds,Complex.ofReal_one,one_smul]
  · apply cell_ext
    intro t x hx
    rw [a.derivative_mask hb,map_zero]
    rcases le_total (Δ/8) |x| with ht|ht
    · rw [hu t x hx ht,smul_zero]
    rw [(local_eta hΔ hb.fits ht).deriv_eq,deriv_const,Complex.ofReal_zero,zero_smul]
end


variable {α c T l A : ℝ} {X : Type*} [TopologicalSpace X] {a : X → Path}

/-- Geometric room for the single copy in the moving coordinate. -/
def CompactRoom (α A l : ℝ) : Prop :=
  1 ≤ radius α 20 l ∧
  q l ^ A * (radius α 20 l + q l ^ 2) ≤ radius α 30 l/8

theorem compact_room (ha : 1 < α) (hb : α < 2) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, CompactRoom α A l := by
  filter_upwards [
    PacketBudget.radius_large (zero_lt_one.trans ha) hb
      (by norm_num : (1:ℝ) ≤ 20) zero_lt_one 2,
    PacketBudget.radius_gap ha (by norm_num : (0:ℝ) < 20) (by norm_num : (20:ℝ) < 30)
      (by norm_num : (0:ℝ) < 1/16) A,
    StripTimes.tendsto_q.eventually_ge_atTop 1] with l h₁ h₂ h₃
  rw [one_mul, Real.rpow_two] at h₁
  have hq := Real.rpow_pos_of_pos (q_pos l) A
  exact ⟨(one_le_pow₀ h₃).trans h₁,by
    rw [mul_add]
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hq.le]⟩

theorem Source.compact_x (h : Source c l T a) (hr : CompactRoom α A l)
    (z : X) {t : ℝ} (ht : t ∈ Icc 0 T) {ω x : ℝ} (hω : 0 < ω) (hΛ : ω ≤ q l ^ A)
    (hx : radius α 30 l/8 ≤ |x|) (y : ℝ) :
    potential α (radius α 20 l) (a z t) (x/ω,y) = 0 := by
  apply potential_zero _ hr.1 (h.2 z t ht).2.2.1
  change _ ≤ |x/ω|
  rw [abs_div,abs_of_pos hω,le_div_iff₀ hω,mul_comm]
  exact (mul_le_mul_of_nonneg_right hΛ
    (add_nonneg (zero_le_one.trans hr.1) (sq_nonneg _))).trans (hr.2.trans hx)

end GsqgSingular.PreparedYoung

