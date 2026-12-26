/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphSolve

@[expose] public section

/-!
# Symmetry and continuous dependence of the selected differentiated graph
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set MeasureTheory Real Filter
open scoped ComplexConjugate Topology
namespace GsqgSingular.LateGraph.Motion.Solver
open Horizontal VerticalJet Propagator Hyperplane WeightedStep Capped
open Band (density Scales)
open FirstScale (growth duration)

variable {L E α ε R K C : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {w : StripProfile α ε φ} {σ : Scales (α-1) R ε} {m b c : ℕ}
  {A : Motion L E} {G : Grid}
  {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
  {F : Family ε m A.s} (p : A.Solver w σ m b c C U Y F)
  {N X : (A.clock α b c).Paths G K (domain ε) m}

theorem common_self {s : ℝ} (Z : Course ε m s) : common s Z = Z := by
  refine ContinuousMap.ext fun t => ?_
  rw [common_apply,max_eq_right t.property.1,extend_on _ t.property]

include p

theorem parity (hx : coeff X = projected G K F (coeff N))
    (hr : ∀ (j : ℤ) t (y : domain ε),
      value 0 (coeff N (-j) t) y = conj (value 0 (coeff N j t) y))
    (he : ∀ (j : ℤ) t (y : domain ε),
      value 0 (coeff N (-j) t) (-(y:ℝ)) = 1 * value 0 (coeff N j t) y) :
    (∀ (j : ℤ) t (y : domain ε),
      value 0 (coeff X (-j) t) y = conj (value 0 (coeff X j t) y)) ∧
    ∀ (j : ℤ) t (y : domain ε),
      value 0 (coeff X (-j) t) (-(y:ℝ)) = (-1) * value 0 (coeff X j t) y := by
  have hne (j : ℤ) : coeff N (-j) = barPath (coeff N j) := by
    refine ContinuousMap.ext fun t => w.embed_injective m ?_
    apply MeasureTheory.Lp.ext
    refine (w.embed_ae _).trans (EventuallyEq.trans ?_ (w.embed_ae _).symm)
    filter_upwards [w.ae_domain] with y hy
    rw [barPath_apply,value_bar]
    exact hr j t ⟨y,hy⟩
  have hev (j : ℤ) : EvenPotential (coeff N j) := by
    intro t y hy
    have h := he (-j) t ⟨y,hy⟩
    rw [neg_neg,one_mul,hr] at h
    exact h
  have hg := p.chosen.2.2.1
  constructor
  · intro j t y
    have h := lattice_real G K F (coeff N) hg hne A.s j
    rw [latticePath,latticePath,common_self,common_self] at h
    rw [hx,h]
    exact value_bar 0 (projected G K F (coeff N) j t) y
  · intro j t y
    have h := lattice_odd G K F (coeff N) A.negative.le hg p.odd hne hev A.s j t y y.property
    rw [latticePath,latticePath,common_self,common_self] at h
    rw [hx,neg_one_mul]
    exact h

theorem mode_limit {ι : Type*} {l : Filter ι} {u : ℝ}
    {A' : ι → Motion L E} {F' : ∀ i, Family ε m (A' i).s}
    {N' X' : ∀ i, ((A' i).clock α b c).Paths G K (domain ε) m}
    (p' : ∀ i, (A' i).Solver w σ m b c C U Y (F' i))
    (hx : coeff X = projected G K F (coeff N))
    (hx' : ∀ i, coeff (X' i) = projected G K (F' i) (coeff (N' i)))
    (hf : ∀ i, (A' i).f = A.f) (hc : ∀ i, (A' i).c₀ = A.c₀)
    (hs : u ≤ A.s) (hs' : ∀ i, u ≤ (A' i).s)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (A' i).s (A' i).lam)
      (extendLeft A.s A.lam) l (Icc u 0))
    (hB : TendstoUniformlyOn (fun i => extendLeft (A' i).s (A' i).B)
      (extendLeft A.s A.B) l (Icc u 0))
    (hu : Tendsto (fun i => (A' i).s) l (𝓝 A.s))
    (hg : ∀ j ∈ active G K, Tendsto (fun i => ∫ r in u..0,
      ‖extend (coeff N j) r - extend (coeff (N' i) j) r‖) l (𝓝 0)) :
    ∀ j, ModeLimit w u l (coeff X j) (fun i => coeff (X' i) j) := by
  have hp (i : ι) : SelectedAt w σ (A' i).schedule U Y L A.f (duration A.c₀ A.f L) (F' i) := by
    have h := (p' i).chosen
    rw [hf i,hc i] at h
    exact h
  have h := projected_convergence w σ G K F F' (coeff N) (fun i => coeff (N' i))
    (s' := fun i => (A' i).s) (δ' := fun _ => ((scaleQ L)^3)⁻¹)
    (S := A.schedule) (fun i => (A' i).schedule) (u := u) ⟨hs,A.negative.le⟩
    (fun i => ⟨hs' i,(A' i).negative.le⟩) hlam hB hu hg p.chosen hp
  intro j
  simp only [hx,hx']
  exact h j

end GsqgSingular.LateGraph.Motion.Solver
