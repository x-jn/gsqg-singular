/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeDiscard
public import GsqgSingular.GraphLevelLatticeRegular
public import GsqgSingular.GraphLevelResidual
public import GsqgSingular.GraphLevelSolution
public import GsqgSingular.WaveClockGraph

@[expose] public section

/-!
# Recovering the physical graph and scalar equations

The source identity is checked on the graph at a single time modulo a
horizontal constant. The clock derivative is then taken at fixed x.
The original time derivative of the scalar has the opposite sign on the
residual multiplied by its vertical derivative.
-/

noncomputable section
open Set
open scoped ENNReal Real
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open TimeChange (physicalGraph Change)

variable {a t χ β : ℝ} {J : Set ℝ} {σ lam p : ℝ → ℝ} {m n : ℕ} {ε : ℝ}
    {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    {κ : ℝ → ℝ → ℝ} {Ψ : Field} {I : Set ℤ}
    {u H F : Space G K W (domain ε) m}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000

def physical (ha : a ≤ 0) (σ : ℝ → ℝ) (u : Space G K W (domain ε) m) (q : Event) : ℝ :=
  graph ha u ((σ q.1.1,q.1.2),q.2)

def error (ha : a ≤ 0) (I : Set ℤ) (F : Space G K W (domain ε) m)
    (ν l : ℝ) (s : Window a) : Field :=
  fun q => projectionError ha I F (ν*l) s q.1 q.2

def Bracket (ha : a ≤ 0) (κ : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (I : Set ℤ)
    (u H F : Space G K W (domain ε) m) (s : Window a) (l ν β : ℝ) (Ψ : Field) : Prop :=
  ∀ y ∈ bands ε, ∃ c : ℝ, bracket κ p l ν β (slice (graph ha u) s) Ψ y = fun x =>
    ν * (W.ω s / l * graph ha H ((s,x),y) + graph ha (F - selected I F) ((s,x),y)) + c

theorem Evolves.residual (ha : a ≤ 0) {hn : n+1 ≤ m} (h : Evolves u (dx hn H))
    {ν : ℝ} (hσ : MapsTo σ J (Window a)) (ht : t ∈ J)
    (hd : HasDerivWithinAt σ ν J t) (hl : lam t ≠ 0)
    (hb : Bracket ha κ p I u H F ⟨σ t,hσ ht⟩ (lam t) ν β Ψ) :
    ResidualEquation J ε κ p lam (physical ha σ u) t ν β Ψ
      (error ha I F ν (lam t) ⟨σ t,hσ ht⟩) := by
  let s : Window a := ⟨σ t,hσ ht⟩
  intro x y hy
  obtain ⟨c,hc⟩ := hb y hy
  have hu := (h.time ha s x hy).comp (h := σ) t hd hσ
  let f := fun r => graph ha H ((s,r),y)
  let g := fun r => graph ha (F - selected I F) ((s,r),y)
  have hf : HasDerivAt f (graph ha (dx hn H) ((s,x),y) / W.ω s) x :=
    horizontal ha hn H s x hy
  have hg : HasDerivAt g (deriv g x) x :=
    (horizontal ha hn (F - selected I F) s x hy).differentiableAt.hasDerivAt
  have hB : HasDerivAt (bracket κ p (lam t) ν β (slice (graph ha u) s) Ψ y)
      (ν * (W.ω s / lam t * (graph ha (dx hn H) ((s,x),y) / W.ω s) + deriv g x)) x := by
    rw [hc]
    exact (((hf.const_mul _).add hg).const_mul _).add_const _
  change HasDerivWithinAt (fun r => graph ha u ((σ r,x),y))
    (lam t * deriv (bracket κ p (lam t) ν β (slice (graph ha u) s) Ψ y) x +
      -(ν * lam t) * deriv g x) J t
  rw [hB.deriv]
  have he : W.ω s ≠ 0 := (W.ω_pos s).ne'
  convert hu using 1
  · rfl
  · field_simp
    ring

theorem spatial_slice (ha : a ≤ 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    {L : ℝ≥0∞} {V : Weights (Window a)} {w : Space G L V (domain ε) m}
    (s : Window a) (hc : ∀ i, coeff u i s = coeff w i s) :
    Estimates.Bounded (Estimates.domain ε) m (2^m * V.w s * ‖w‖)
      (Estimates.rescale (graph ha u) s (V.ω s)) :=
  (graph_bound ha he he' w s).congr (fun _ _ => graph_congr ha hc _ _)

theorem Evolves.time_slice (ha : a < 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    {v : Space G K W (domain ε) n} (h : Evolves u v) {L : ℝ≥0∞} {V : Weights (Window a)}
    {w : Space G L V (domain ε) n} (s : Window a) (hc : ∀ i, coeff v i s = coeff w i s) :
    Estimates.Bounded (Estimates.domain ε) n (2^n * V.w s * ‖w‖)
      (Estimates.rescale (timeDerivative a (graph ha.le u)) s (V.ω s)) := by
  apply (spatial_slice ha.le he he' s hc).congr
  intro p hp
  exact (h.time ha.le s _ hp.2).derivWithin (uniqueDiffOn_Icc ha _ s.property)

/-- The first term can be estimated only after horizontal differentiation.
All remaining terms are measured in the potential one order higher. -/
theorem Evolves.time_split (ha : a < 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    {v : Space G K W (domain ε) n} (h : Evolves u v) {L : ℝ≥0∞} {V : Weights (Window a)}
    (P : Space G L V (domain ε) m) (D : Space G L V (domain ε) n) (hn : n+1 ≤ m)
    (s : Window a) (hc : ∀ i, coeff v i s = coeff D i s + coeff (dx hn P) i s) :
    Estimates.Bounded (Estimates.domain ε) n (2^n * V.w s * (‖D‖ + ‖P‖))
      (Estimates.rescale (timeDerivative a (graph ha.le u)) s (V.ω s)) := by
  have hc' (i : ℤ) : coeff v i s = coeff (D + dx hn P) i s := by
    rw [coeff_add,add_apply,hc i]
  exact (h.time_slice ha he he' s hc').enlarge (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add le_rfl (dx_norm hn P)))
    (mul_nonneg (by positivity) (V.w_pos _).le))

/-- A bound for one instant at a time. The background and its small
correction may be measured with different allowances on distinct
subintervals of the clock. -/
def SmallSlices (u : Space G K W (domain ε) m) : Prop :=
  ∀ s : Window a, ∃ (J : ℝ≥0∞) (V : Weights (Window a)) (w : Space G J V (domain ε) m),
    (∀ i, coeff u i s = coeff w i s) ∧ V.w s * ‖w‖ ≤ 1/32

theorem Evolves.admissible_slices (ha : a < 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hm : 0 < m) {v : Space G K W (domain ε) n} (h : Evolves u v)
    {φ : ℝ → ℝ} (hφ : Band.Bump ε φ) (hb : SmallSlices u) :
    Admissible ε (Window a) (signedDensity φ) (graph ha.le u) := by
  have hz := h.joint ha he he' hm
  apply admissible_of_bump hφ he he' hz
  rintro ⟨⟨r,x⟩,y⟩ hp
  let s : Window a := ⟨r,hp.1.1⟩
  obtain ⟨L,V,w,hc,hw⟩ := hb s
  have h₀ := (graph_value ha.le w s x y).trans hw
  rw [← graph_congr ha.le hc] at h₀
  have hr (t : Window a) (x y : ℝ) (_ : y ∈ domain ε) :
      graph ha.le u ((t,x),y) = (value 0
        (StarProduct.synth G.measure (Weights.coeff (plain G K W (domain ε) m u)) x t) y).re := by
    rw [synth_plain,graph_eq]
  have hd := vertical_derivative he he' hm hz hr s x y (bands_eq_domain ε ▸ hp.2)
  have hs : synth G K W (domain ε) m x s u = synth G L V (domain ε) m x s w := by
    rw [← (synth_hasSum u x s).tsum_eq,← (synth_hasSum w x s).tsum_eq]
    simp only [wave,hc]
  rw [synth_plain,hs] at hd
  have h₁ : ‖fderivWithin ℝ (graph ha.le u) (shape (Window a) (bands ε))
      ((s,x),y) ((0,0),1)‖ ≤ 1/32 := by
    rw [hd,Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((value_le _ _ _).trans
      ((norm_component_le _ _ _ _).trans ?_))
    rw [← (synth_hasSum _ _ _).tsum_eq]
    exact (wave_sum_bound w x s).trans hw
  exact (add_le_add h₀ h₁).trans (by norm_num)

theorem Evolves.physical_slices {b T : ℝ} {v : ℝ → ℝ}
    (hσ : Change b T v) (ha : a = TimeChange.clock T v b) (hb : b < T)
    (hv : ContinuousOn v (Icc b T)) (hneg : a < 0)
    (hm : 0 < m) {z : Space G K W (domain ε) n} (h : Evolves u z)
    (he : 0 < ε) (he' : ε ≤ 1/10) {φ : ℝ → ℝ} (hφ : Band.Bump ε φ)
    (hsmall : SmallSlices u) :
    Admissible ε (Icc b T) (signedDensity φ) (physical hneg.le (TimeChange.clock T v) u) := by
  subst a
  exact hσ.admissible_graph hb hv (h.admissible_slices hneg he he' hm hφ hsmall)

theorem Evolves.physical_admissible {b T : ℝ} {v : ℝ → ℝ}
    (hσ : Change b T v) (ha : a = TimeChange.clock T v b) (hb : b < T)
    (hv : ContinuousOn v (Icc b T)) (hneg : a < 0)
    {hn : n+1 ≤ m} (h : Evolves u (dx hn H))
    (he : 0 < ε) (he' : ε ≤ 1/10) {φ : ℝ → ℝ} (hφ : Band.Bump ε φ)
    (hsmall : ∀ s, W.w s * ‖u‖ ≤ 1/32) :
    Admissible ε (Icc b T) (signedDensity φ) (physical hneg.le (TimeChange.clock T v) u) := by
  subst a
  exact hσ.admissible_graph hb hv (h.admissible hneg he he' (by omega) hφ hsmall)

theorem Evolves.transport (ha : a ≤ 0) {hn : n+1 ≤ m} (h : Evolves u (dx hn H))
    {ν : ℝ} (hσ : MapsTo σ J (Window a)) (ht : t ∈ J)
    (hd : HasDerivWithinAt σ ν J t) (hl : lam t ≠ 0)
    (hb : Bracket ha κ p I u H F ⟨σ t,hσ ht⟩ (lam t) ν β Ψ)
    (A : Admissible ε J p (physical ha σ u)) (hi : UniqueDiffOn ℝ J)
    (hL : ContDiffOn ℝ 1 lam J) (hl' : HasDerivWithinAt lam (-2*χ*lam t) J t)
    (hp : Normalized ε p) (hκ : StripKernel κ)
    (z : Point) (dΨ : Point →L[ℝ] ℝ)
    (hΨ : 3/4 < |z.2| → |z.2| < 5/4 → HasFDerivAt Ψ dΨ z) :
    let s : Window a := ⟨σ t,hσ ht⟩
    let Z := physical ha σ u
    let w := GraphLevel.W p lam Z
    let b := drift κ (slice w t) ν χ β z dΨ
    let g := fderiv ℝ (slice w t) z
    (∀ y ∈ bands ε, z.2 = y + Z ((t,lam t*z.1),y) →
      HasDerivWithinAt (fun r => slice w r z)
        (-projectionError ha I F (ν * lam t) s (lam t*z.1) y * g (0,1) - g b) J t) ∧
    ((∀ y ∈ bands ε, z.2 ≠ y + Z ((t,lam t*z.1),y)) →
      HasDerivWithinAt (fun r => slice w r z) (-g b) J t) := by
  have hP : 2*π*(G.N:ℝ) ≠ 0 := by
    have hN := G.positive
    positivity
  obtain ⟨M,hM,hx⟩ := A.periodic_horizontal_bound hi ht hP
    (fun y _ => periodic ha u ⟨σ t,hσ ht⟩ y)
  exact A.transport_residual hi hL hp hκ ht hl hl' hM hx
    (h.residual ha hσ ht hd hl hb) z dΨ hΨ

end GsqgSingular.GraphLevel.Lattice
