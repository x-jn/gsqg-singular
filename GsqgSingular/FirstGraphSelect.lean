/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphSource

@[expose] public section

/-!
# A quantitative selection theorem on the full lattice

The two independent inputs are the selected linear estimates and a
tangent estimate. All other terms are estimated in the ordinary strip
norm. Explicit inequalities test the radius and the contraction factor.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory Filter
open scoped Topology
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

variable (p : Scale) {G : Grid} {M : ℕ} {ε : ℝ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C K r b d e₀ : ℝ}
    {D : Family ε M} (R : D.TorusResponse p.W G.measure)
    (ι : Jet (domain ε) M →L[ℝ] H)
    (hc : 0 ≤ C) (hι : Dominated ι C)

theorem periodic_nonneg (D : Family ε M) (hr : 0 ≤ r) : 0 ≤ periodicCost D r := by
  have hq := (D.weight.profile (Nat.zero_le _)).nonneg
  have ha := errorSize_nonneg D.ha D.hb
  have hα := sub_pos.mpr D.ha
  have hL := D.period.pos
  refine mul_nonneg ?_ (Real.rpow_nonneg hL.le _)
  unfold Family.lipschitzCost Series.majorant
  exact tsum_nonneg fun n => by positivity

theorem expansion_nonneg (D : Family ε M) (hr : 0 ≤ r) : 0 ≤ expansionCost D r := by
  have hq := D.toKernelData.cost_nonneg
  unfold expansionCost Series.constant Series.majorant
  exact tsum_nonneg fun n => by positivity

/-- Cost of the two-increment remainder and the exterior and periodic
differences, relative to weighted correction mass. -/
def remainderCost (D : Family ε M) (C r b e₀ : ℝ) :=
  p.sourceCost M C * ((expansionCost D r * (2 * (p.lowerCost M * b)) +
    periodicCost D r + e₀) * p.lowerCost M)

def source (w e : p.Layer G ε M) (g : p.Layer G ε M → p.Layer G ε M)
    (z : p.Layer G ε M) := R.source w z (g (w+z)) e

section

variable {z z' : p.Layer G ε M}
include hc hι

theorem ordinary_le (hz : p.mass ι z ≤ b) : ‖z‖ ≤ p.lowerCost M * b :=
  (p.norm_le ι hc hι z).trans (mul_le_mul_of_nonneg_left hz (p.lowerCost_pos _).le)

theorem price_difference (hr : 8*r < 1) (hb : 0 ≤ b)
    (w e : p.Layer G ε M) (g : p.Layer G ε M → p.Layer G ε M)
    (hw : ‖w‖ + 2 * (p.lowerCost M * b) ≤ r)
    (ht : ∀ u, p.bill ι (p.tangent R w u) ≤ d * p.mass ι u)
    (he₀ : 0 ≤ e₀)
    (hg : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖g u - g v‖ ≤ e₀ * ‖u-v‖)
    (hz : p.mass ι z ≤ b) (hz' : p.mass ι z' ≤ b) :
    p.bill ι (p.source R w e g z - p.source R w e g z') ≤
      (d + p.remainderCost D C r b e₀) * p.mass ι (z-z') := by
  have h₁ := p.ordinary_le ι hc hι hz
  have h₂ := p.ordinary_le ι hc hι hz'
  have hs : ‖z‖ + ‖z'‖ ≤ 2 * (p.lowerCost M * b) := by linarith only [h₁,h₂]
  have h : ‖w‖ + (‖z‖ + ‖z'‖) ≤ r := (add_le_add le_rfl hs).trans hw
  have ha := hg (w+z) (w+z') ((norm_add_le _ _).trans (by linarith only [h,norm_nonneg z']))
    ((norm_add_le _ _).trans (by linarith only [h,norm_nonneg z]))
  rw [add_sub_add_left_eq_sub] at ha
  have hr₀ : 0 ≤ r := le_trans (by positivity) h
  have hQ := expansion_nonneg D hr₀
  have hD := periodic_nonneg D hr₀
  have hM := (p.lowerCost_pos M).le
  refine (p.source_price R ι hc hι hr w z z' _ _ e h).trans ?_
  rw [add_mul d,remainderCost,mul_assoc (p.sourceCost M C)]
  refine add_le_add (ht _) (mul_le_mul_of_nonneg_left ?_ (p.sourceCost_nonneg M hc))
  rw [mul_assoc (_ + e₀)]
  refine (add_le_add le_rfl ha).trans ?_
  rw [← add_mul]
  exact mul_le_mul (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs hQ) le_rfl)
    le_rfl) (p.norm_le ι hc hι _) (norm_nonneg _) (by positivity)

/-- The correction itself is selected, with its zero frequency
included in the identities. The optional closed set s can impose
central oddness and Hermitian symmetry. -/
theorem select (hr : 8*r < 1) (hb : 0 ≤ b)
    (w e : p.Layer G ε M) (g A : p.Layer G ε M → p.Layer G ε M)
    (hw : ‖w‖ + 2 * (p.lowerCost M * b) ≤ r)
    (ht : ∀ u, p.bill ι (p.tangent R w u) ≤ d * p.mass ι u)
    (he₀ : 0 ≤ e₀)
    (hg : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖g u - g v‖ ≤ e₀ * ‖u-v‖)
    (hA : ∀ u v, A (u-v) = A u - A v)
    (hB : ∀ u, p.mass ι (A u) ≤ cost M K 1 * p.bill ι u)
    (hsmall : cost M K 1 * (p.sourceCost M C *
      (‖g w‖ + (periodicCost D r * ‖w‖ + ‖e‖))) ≤ b/4)
    (hstep : cost M K 1 * (d + p.remainderCost D C r b e₀) ≤ 1/4)
    {s : Set (p.Layer G ε M)} (hs : IsClosed s) (hz : 0 ∈ s)
    (hp : ∀ z ∈ s, p.mass ι z ≤ b → A (p.source R w e g z) ∈ s) :
    Selection (p.gauge ι hc hι G) s b (fun z => A (p.source R w e g z)) := by
  have hk := cost_nonneg M K 1
  refine ⟨hs,hz,hb,hp,?_,?_⟩
  · change p.mass ι (A (p.source R w e g 0)) ≤ b/4
    rw [source,add_zero]
    have hw' : ‖w‖ ≤ r :=
      (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
        (mul_nonneg (p.lowerCost_pos _).le hb))).trans hw
    refine (hB _).trans ((mul_le_mul_of_nonneg_left ?_ hk).trans hsmall)
    exact (p.price_bounds ι hc hι _).2.trans
      (mul_le_mul_of_nonneg_left (p.source_zero R hr w (g w) e hw') (p.sourceCost_nonneg M hc))

  · intro x _ y _ hx hy
    change p.mass ι (A (p.source R w e g x) - A (p.source R w e g y)) ≤
      1/4 * p.mass ι (x-y)
    rw [← hA]
    refine (hB _).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (p.price_difference R ι hc hι hr hb w e g hw ht he₀ hg hx hy) hk).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hstep (p.mass_nonneg _ _)

end

theorem source_continuous {X : Type*} [TopologicalSpace X]
    (w e : p.Layer G ε M) {g : X → p.Layer G ε M → p.Layer G ε M}
    (z : p.Layer G ε M) (hc : Continuous fun x => g x (w+z)) :
    Continuous (fun x => p.source R w e (g x) z) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_iff_dist_tendsto_zero.mp (hc.tendsto x)))
  intro y
  rw [dist_eq_norm,dist_eq_norm]
  exact p.source_increment R w z _ _ e

end GsqgSingular.FirstGraph.Scale
