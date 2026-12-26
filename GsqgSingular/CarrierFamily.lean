/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierResolvent
public import GsqgSingular.CarrierTruncated
public import GsqgSingular.BandSmooth

@[expose] public section

/-!
# The growing polynomial at every order and every sufficiently small μ

The threshold here is independent of the cutoff degree. The later
threshold for the convergent graph potential may depend on that degree.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Horizontal Horizontal.VerticalJet Hyperplane MeasureTheory
open scoped ComplexConjugate
open Band (Scales density)

variable {α ε ω μ R : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {m : ℕ}

theorem seed_bound (H : Region α ε ω φ) (hf : Band.SmoothWave ε φ (α-1) ω μ f)
    {M : ℝ} (hb : Band.JetBound ε f m M) (k : ℤ) : size ε m (seed ε f k) ≤ M := by
  have h := size_le_of_bound H.small H.upper hb
  have hr := Regular.of_cut H.small H.upper
    (fun n : ℕ => (show ContDiffOn ℝ n f (domain ε) from
      (hf.smooth.of_le (by simp)).contDiffOn))
  unfold seed
  split
  · rw [size_neg H.small H.upper hr]
    exact h
  split
  · change size ε m (-(fun y => conj (cut ε f y))) ≤ M
    rw [size_neg H.small H.upper (hr.conjugate H.small H.upper),
      size_conj H.small H.upper hr]
    exact h
  · rw [size_zero H.small H.upper]
    exact (hr.size_nonneg H.small H.upper).trans h

theorem family (s : Scales (α-1) R ε) (h : Band.Bump ε φ) :
    ∃ c μ₀ : ℝ, ∃ A C : ℕ → ℝ, 0 < c ∧ 0 < μ₀ ∧
      (∀ m, 0 ≤ A m ∧ 0 < C m) ∧
      ∀ μ ∈ Set.Ioo (0:ℝ) μ₀, ∃ (ω : ℝ) (f : ℝ → ℂ),
        Region α ε ω φ ∧ 0 < ω ∧ μ ≤ 1 ∧
        (letI := h.probability
         Tuned (density φ) (α-1) R μ ω ∧ Band.tauSq (density φ) (α-1) ω 0 = μ^2 ∧
           Band.sigma (density φ) (α-1) ω 0 = ω*μ) ∧
        Band.SmoothWave ε φ (α-1) ω μ f ∧ (∀ z ∈ Band.I ε, c ≤ (f z).re) ∧
        (∀ m k, size ε m (seed ε f k) ≤ A m) ∧
        Resolves α ε ω μ φ ∧ InverseBound α ε ω μ φ C ∧
        ∀ p : ℕ, 1 ≤ p → ∃! Z, Solution α ε ω μ φ f p Z := by
  have hprob := h.probability
  obtain ⟨C,hC,hI⟩ := harmonic_inverse s h
  obtain ⟨c,hc,A,hA⟩ := Band.smooth_high_wave s h
  obtain ⟨μ₀,hμ₀,hfirst⟩ := tuned_wave s h.profile
  refine ⟨c,μ₀,fun m => max (A m) 0,C,hc,hμ₀,fun m => ⟨le_max_right ..,hC m⟩,?_⟩
  intro μ hμ
  obtain ⟨ω,ht,hτ,hσ,x,y,hx,hm⟩ := hfirst μ hμ
  obtain ⟨hr,hb⟩ := hI ht hx hm
  have hω := ht.pos s h.profile
  have H := region_of_scales s h hω.le
  obtain ⟨f,hf,hpos,hseed⟩ := hA ω μ ht.lower hμ.1 hτ
  exact ⟨ω,f,H,hω,ht.small.2,⟨ht,hτ,hσ⟩,hf,hpos,
    fun m k => (seed_bound H hf (hseed m) k).trans (le_max_left _ _),hr,hb,
    fun _ hp => solution_of_resolves H hr hf hp⟩


/-- A physical strip and a polynomial for every exponent in the open
interval, with no spectral or regularity assumptions left to discharge. -/
theorem finite_approximation (ha : 1 < α) (hb : α < 2) :
    ∃ (ε : ℝ) (φ : ℝ → ℝ) (μ₀ : ℝ), 0 < ε ∧ ε ≤ 1/10 ∧
      Band.Bump ε φ ∧ 0 < μ₀ ∧ ∀ μ ∈ Set.Ioo (0:ℝ) μ₀,
      ∃ (ω : ℝ) (f : ℝ → ℂ), 0 < ω ∧ Band.SmoothWave ε φ (α-1) ω μ f ∧
        ∀ p : ℕ, 1 ≤ p → ∃ Z, Solution α ε ω μ φ f p Z ∧
          (∀ V, Solution α ε ω μ φ f p V → V = Z) ∧
          (∀ j k, Z j k ≠ 0 →
            1 ≤ j ∧ j ≤ p ∧ k ≠ 0 ∧ |k| ≤ (j : ℤ) ∧ k ≡ (j : ℤ) [ZMOD 2]) ∧
          (∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y) ∧
          (∀ r x y, displacement p Z r (-x,-y) = -displacement p Z r (x,y)) ∧
          (∀ x, ∀ y ∈ domain ε, synth Z 1 x y = (GraphKernel.firstWave f (x,y):ℂ)) ∧
          ∀ r x, ∀ y ∈ domain ε,
            ω*μ*r * deriv (fun t => displacement p Z t (x,y)) r =
              ω * deriv (fun t => displacement p (bundle α ε ω φ p Z) r (t,y)) x := by
  obtain ⟨R,ε,hε,h⟩ := Band.scales_exist (show α-1 ∈ Set.Ioo (0:ℝ) 1 from
    ⟨by linarith,by linarith⟩)
  obtain ⟨φ,hφ⟩ := Band.bump_exists hε
  have s := h ε hε le_rfl
  obtain ⟨_,μ₀,_,_,_,hμ₀,_,hw⟩ := family s hφ
  refine ⟨ε,φ,μ₀,hε,s.thin,hφ,hμ₀,?_⟩
  intro μ hμ
  obtain ⟨ω,f,H,hω,_,_,hf,_,_,hr,_,hp⟩ := hw μ hμ
  refine ⟨ω,f,hω,hf,?_⟩
  intro p h'
  obtain ⟨Z,hZ,hu⟩ := hp p h'
  exact ⟨Z,hZ,hu,fun _ _ => hZ.band H hr,hZ.real H hr hf,hZ.odd H hr hf,
    fun x _ => hZ.first_wave x,fun r x _ => hZ.truncated H r x⟩

end GsqgSingular.Carrier
