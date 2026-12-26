module

public import GsqgSingular.HyperplaneDoublePath
public import GsqgSingular.HyperplaneGraphSelection

@[expose] public section

/-!
# The selected solution for a general complex graph source

The constraint is imposed at the actual switching time in both
branches. A source N is differentiated in the horizontal direction
before applying the energy selection.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter GsqgSingular.Propagator
open Band (Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε a e t δ L μ l k η r₀ : ℝ}
variable {w : Schedule a t δ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}

namespace Window

variable (v : Window ν q R L μ l k η r₀ e w P Y)
variable (s : Scales q R ε) (p : Profile ε ν)
variable {N : ℝ → FullGraph ν} (hN : IntervalIntegrable N volume a t)

def fullPath (r : ℝ) : FullGraph ν :=
  graphEquiv s p (v.pathDouble s p
    (w.asEnergy_integrable s p (v.join.1.trans v.join.2) k hN) r)

theorem fullPath_solves :
    w.GraphSolution q k N a (v.fullPath s p hN a) (v.fullPath s p hN) := by
  let S := w.evolution s p v.freq.1.le
  have hF := w.asEnergy_integrable s p (v.join.1.trans v.join.2) k hN
  have h := v.pathDouble_solves s p hF
  rw [← show S.complexified.A = S.doubled from funext S.complexified_A] at h
  exact w.solve_to_graph s p v.freq.1.le h

theorem fullPath_terminal :
    graphBracket s p (graphMap s p Y) (v.fullPath s p hN v.ending) = 0 := by
  rw [fullPath,← graphEquiv_realCopy,graphBracket_pair,realCopy_trace]
  exact v.pathDouble_terminal s p _

theorem fullPath_minimum {g : ℝ → FullGraph ν} (hg : w.GraphSolution q k N a (g a) g)
    (ht : graphBracket s p (graphMap s p Y) (g v.ending) = 0) :
    ‖v.fullPath s p hN a‖ ≤ ‖g a‖ ∧
      (‖g a‖ ≤ ‖v.fullPath s p hN a‖ → EqOn g (v.fullPath s p hN) (Icc a t)) := by
  let S := w.evolution s p v.freq.1.le
  have hF := w.asEnergy_integrable s p (v.join.1.trans v.join.2) k hN
  have h := w.graph_to_solve s p v.freq.1.le hg
  rw [show S.complexified.A = S.doubled from funext S.complexified_A] at h
  rw [← graphEquiv_realCopy,graphBracket,ContinuousLinearEquiv.symm_apply_apply,
    realCopy_trace] at ht
  have hx := v.pathDouble_minimum s p hF h ht
  have hs : 0 < Real.sqrt 2 := by positivity
  have hnorm : ‖g a‖ = Real.sqrt 2 * ‖(graphEquiv s p).symm (g a)‖ := by
    rw [← graphEquiv_norm s p,ContinuousLinearEquiv.apply_symm_apply]
  rw [fullPath,graphEquiv_norm,hnorm]
  refine ⟨mul_le_mul_of_nonneg_left hx.1 hs.le,?_⟩
  intro hga r hr
  have he : (graphEquiv s p).symm (g r) = v.pathDouble s p hF r :=
    hx.2 (le_of_mul_le_mul_left hga hs) hr
  rw [fullPath,← he,ContinuousLinearEquiv.apply_symm_apply]

end Window

/-- One statement of the two energy windows with a full graph norm.
The constants do not depend on the number of periods. -/
structure FullBounds (a e t V D I J : ℝ) (ρ : ℝ → ℝ) (X : ℝ → FullGraph ν) : Prop where
  early : ∀ r ∈ Icc a e, ‖X r‖ ≤ D * (I + J * ρ e)
  late : ∀ r ∈ Icc e t, ‖X r‖ ≤ V * J * ρ r + D * (J * ρ e + I * ρ r / ρ e)

omit [IsProbabilityMeasure ν] in
theorem fullBounds_of_parts (s : Scales q R ε) (p : Profile ε ν)
    {V D I J : ℝ} {ρ : ℝ → ℝ} {X : ℝ → Pair (Graph ν)}
    (hx : TwoBounds a e t V D I J ρ (fun r => (X r).fst))
    (hy : TwoBounds a e t V D I J ρ (fun r => (X r).snd)) :
    FullBounds a e t (2 * Real.sqrt 2 * V) (2 * Real.sqrt 2 * D) I J ρ
      (fun r => graphEquiv s p (X r)) := by
  constructor
  · intro r hr
    rw [graphEquiv_norm]
    have h := (pair_le_sum (X r)).trans (add_le_add (hx.early r hr) (hy.early r hr))
    exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)).trans_eq (by ring)
  · intro r hr
    rw [graphEquiv_norm]
    have h := (pair_le_sum (X r)).trans (add_le_add (hx.late r hr) (hy.late r hr))
    exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)).trans_eq (by ring)

omit [IsProbabilityMeasure ν] in
theorem asEnergy_le (s : Scales q R ε) (p : Profile ε ν) (w : Schedule a t δ)
    (k : ℝ) (N : ℝ → FullGraph ν) (r : ℝ) :
    ‖w.asEnergy s p k N r‖ ≤ ‖(w.lam r*k) • N r‖ := by
  rw [Schedule.asEnergy,graphEquiv_symm_norm,w.graphForcing_norm,norm_smul,Real.norm_eq_abs]
  apply mul_le_of_le_one_left (by positivity)
  exact inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; norm_num)

theorem select_full (s : Scales q R ε) (p : Profile ε ν) (n : ℕ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      let Q := scaleQ L
      let μ := scaleMu L
      ∀ {a e t l k r₀ I J : ℝ}
        {w : Schedule a t ((Q ^ 3)⁻¹)} {P : Graph ν →L[ℝ] Graph ν}
        {Y : Graph ν} {N : ℝ → FullGraph ν}
        (v : Window ν q R L μ l k (Real.sqrt Q)⁻¹ r₀ e w P Y),
        t - a ≤ Q ^ 2 → (∀ r ∈ Icc a t, w.lam r + w.shear r ≤ Q ^ n) →
        ∀ hN : IntervalIntegrable N volume a t, 0 ≤ I → 0 ≤ J →
          (∀ᵐ r, r ∈ Icc a e → ‖(w.lam r*k) • N r‖ ≤ I) →
          (∀ᵐ r, r ∈ Icc e t →
            (2 + (l*k)⁻¹) * ‖(w.lam r*k) • N r‖ ≤ J * radius (l*μ) r₀ r) →
          FullBounds a e t (C * cost L μ k) (2 * Real.sqrt 2 * Q ^ (30*n+200))
            I J (radius (l*μ) r₀) (v.fullPath s p hN) := by
  obtain ⟨C,hC,hsel⟩ := select_large s p n
  refine ⟨2 * Real.sqrt 2 * C,by positivity,?_⟩
  filter_upwards [hsel] with L h
  intro Q μ a e t l k r₀ I J w P Y N v hlen hw hN hi hj hI hJ
  let F := w.asEnergy s p k N
  have hF : IntervalIntegrable F volume a t :=
    w.asEnergy_integrable s p (v.join.1.trans v.join.2) k hN
  let X := v.pathDouble s p hF
  have hk := mul_pos (v.tuned.pos s p) v.freq.1
  have hparts : ∀ U : Pair (Graph ν) →L[ℝ] Graph ν, (∀ x, ‖U x‖ ≤ ‖x‖) →
      (∀ r ∈ Icc a t, U (X r) = v.path s p (integrable_map_time U hF) r) →
      TwoBounds a e t (C * cost L μ k) (Q ^ (30*n+200)) I J
        (radius (l*μ) r₀) (fun r => U (X r)) := by
    intro U hU he
    have hb (r : ℝ) : ‖U (F r)‖ ≤ ‖(w.lam r*k) • N r‖ :=
      (hU _).trans (asEnergy_le s p w k N r)
    have h₁ : ∀ᵐ r, r ∈ Icc a e → ‖U (F r)‖ ≤ I := by
      filter_upwards [hI] with r hr hr'
      exact (hb _).trans (hr hr')
    have h₂ : StarSource (l*k) (radius (l*μ) r₀) e t J (fun r => U (F r)) := by
      refine ⟨(integrable_map_time U hF).mono_set
        (uIcc_subset_uIcc_right (Icc_subset_uIcc v.join)),?_⟩
      filter_upwards [hJ] with r hr hr'
      exact (star_le hk _).trans ((mul_le_mul_of_nonneg_left (hb _) (by positivity)).trans
        (hr hr'))
    have h₃ := h v hlen hw (integrable_map_time U hF) hi hj h₁ h₂
    constructor
    · intro r hr
      rw [he r (Icc_subset_Icc_right v.join.2 hr)]
      exact h₃.early r hr
    · intro r hr
      rw [he r (Icc_subset_Icc_left v.join.1 hr)]
      exact h₃.late r hr
  rw [mul_assoc (2 * Real.sqrt 2) C]
  exact fullBounds_of_parts s p (X := X)
    (hparts copy₁ (fun x => WithLp.norm_fst_le _ x)
      (fun _ hr => (v.pathDouble_parts s p hF hr).1))
    (hparts copy₂ (fun x => WithLp.norm_snd_le _ x)
      (fun _ hr => (v.pathDouble_parts s p hF hr).2))

end GsqgSingular.Hyperplane
