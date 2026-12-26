/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GalerkinDefs
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

/-!
# A global cutoff flow for the finite Fourier system

The auxiliary vector field is multiplied by a smooth scalar cutoff. In the
application its radius exceeds the square root of the initial energy. The
zeroth energy of the cutoff equation is itself constant, so the solution
never visits the region where the multiplier differs from one.
-/

noncomputable section
open Set Metric
open scoped NNReal ComplexConjugate
namespace GsqgSingular.Galerkin.FiniteFlow

variable {S R : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem const_on_slab (hS : 0 < S) {f : ℝ → E}
    (h : ∀ t ∈ Icc 0 S, HasDerivWithinAt f 0 (Icc 0 S) t)
    {t : ℝ} (ht : t ∈ Icc 0 S) : f t = f 0 := by
  refine (convex_Icc (0 : ℝ) S).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (fun t ht => (h t ht).differentiableWithinAt) ?_ ht (left_mem_Icc.mpr hS.le)
  intro r hr
  rw [(h r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hS r hr),
    ContinuousLinearMap.toSpanSingleton_zero]

/-- On an arbitrary prescribed interval a smooth cutoff of a finite-dimensional
vector field admits a classical solution. The scalar multiplier is identically
one on the closed ball of the indicated radius. -/
theorem cutoff_flow [FiniteDimensional ℝ E] [CompleteSpace E]
    (hS : 0 < S) (hR : 0 < R) {V : E → E} (hv : ContDiff ℝ 1 V) (x₀ : E) :
    ∃ (g : E → ℝ) (x : ℝ → E), (∀ y : E, ‖y‖ ≤ R → g y = 1) ∧ x 0 = x₀ ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt x (g (x t) • V (x t)) (Icc 0 S) t := by
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  let W : E → E := fun x => χ x • V x
  have hw : ContDiff ℝ 1 W := (χ.contDiff (n := 1)).smul hv
  have hcompact : HasCompactSupport W := χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcompact hw one_ne_zero
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuous hw.continuous
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let t₀ : Icc (0 : ℝ) S := ⟨0, left_mem_Icc.mpr hS.le⟩
  let L : ℝ≥0 := ⟨B, hB₀⟩
  let a : ℝ≥0 := ⟨B * S, mul_nonneg hB₀ hS.le⟩
  have hpl : IsPicardLindelof (fun _ => W) t₀ x₀ a 0 L K := by
    apply IsPicardLindelof.of_time_independent (fun y _ => hB y) hK.lipschitzOnWith
    simp [L, t₀, a, hS.le]
    exact le_rfl
  obtain ⟨x, hx, hd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨χ, x, fun y hy => χ.one_of_mem_closedBall ?_, hx, hd⟩
  simpa only [mem_closedBall_iff_norm, sub_zero] using hy

abbrev State (N : ℕ) := ↥(box N) → ℂ

variable {N : ℕ}

/-- Extension by zero to all angular frequencies. -/
def extend (x : State N) : Coeff :=
  fun k => if hk : k ∈ box N then x ⟨k, hk⟩ else 0

theorem extend_supported (x : State N) : Supported N (extend x) := by
  intro k hk
  simp [extend, hk]

theorem extend_mem (x : State N) (k : ↥(box N)) : extend x k = x k := by
  simp [extend, k.property]

theorem extend_smooth (k : Mode) : ContDiff ℝ 1 (fun x : State N => extend x k) := by
  by_cases hk : k ∈ box N
  · simp only [extend, dite_eq_left hk]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥(box N) => ℂ)
      ⟨k, hk⟩).contDiff
  · simp only [extend, dite_eq_right hk]
    exact contDiff_const

theorem extend_deriv {x : ℝ → State N} {v : State N} {t : ℝ}
    (h : HasDerivWithinAt x v (Icc 0 S) t) (k : Mode) :
    HasDerivWithinAt (fun r => extend (x r) k) (extend v k) (Icc 0 S) t := by
  by_cases hk : k ∈ box N
  · simp only [extend, dite_eq_left hk]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥(box N) => ℂ)
      ⟨k, hk⟩).hasFDerivAt.comp_hasDerivWithinAt t h
  · simp only [extend, dite_eq_right hk]
    exact (hasDerivAt_const t (0 : ℂ)).hasDerivWithinAt

theorem rhs_finite (α : ℝ) (x : State N) (k : Mode) :
    rhs α (extend x) (extend x) k =
      ∑ p ∈ box N, rhsTerm α (extend x) (extend x) p (k - p) := by
  apply tsum_eq_sum
  intro p hp
  simp only [rhsTerm, extend_supported x p hp, mul_zero, zero_mul]

theorem rhs_smooth (α : ℝ) (k : Mode) :
    ContDiff ℝ 1 (fun x : State N => rhs α (extend x) (extend x) k) := by
  simp_rw [rhs_finite]
  refine ContDiff.sum fun p _ => ?_
  exact (contDiff_const.mul (extend_smooth p)).mul (extend_smooth (k - p))

/-- The real projection is used only to define the ambient vector field away
from the invariant subspace of Fourier coefficients of real fields. -/
def reality (a : Coeff) : Coeff := fun k => (a k + conj (a (-k))) / 2

theorem reality_symm (a : Coeff) : Synthesis.Symmetric (reality a) := by
  intro k
  simp [reality, add_comm, map_ofNat]

theorem reality_fixed {a : Coeff} (h : Synthesis.Symmetric a) : reality a = a := by
  funext k
  simp only [reality, h (-k), neg_neg]
  ring

theorem rhs_symm (α : ℝ) {a : Coeff} (hs : Synthesis.Symmetric a) :
    Synthesis.Symmetric (rhs α a a) := by
  intro k
  rw [rhs, rhs, Complex.conj_tsum, ← (Equiv.neg Mode).tsum_eq
    (fun p => rhsTerm α a a p (-k - p))]
  apply tsum_congr
  intro p
  have he : -k - -p = -(k - p) := by abel
  have hw : wedge (-p) (-(k - p)) = wedge p (k - p) := by
    simp [wedge]
    ring
  simp only [Equiv.neg_apply, he, rhsTerm, map_mul, Complex.conj_ofReal,
    hs p, hs (k - p), Constant.symbol_neg, hw]

def ambient (α : ℝ) (x : State N) : State N :=
  fun k => reality (rhs α (extend x) (extend x)) k

theorem ambient_smooth (α : ℝ) : ContDiff ℝ 1 (ambient (N := N) α) := by
  apply contDiff_pi.mpr
  intro k
  exact ((rhs_smooth α k).add (Complex.conjCLE.contDiff.comp
    (rhs_smooth α (-k.val)))).div_const 2

theorem neg_mem (N : ℕ) (k : Mode) : -k ∈ box N ↔ k ∈ box N := by
  let B := Finset.Icc (-(N : ℤ)) (N : ℤ)
  change -k ∈ B ×ˢ B ↔ k ∈ B ×ˢ B
  simp only [B, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg, Prod.snd_neg]
  omega

theorem project_symm (N : ℕ) {a : Coeff} (h : Synthesis.Symmetric a) :
    Synthesis.Symmetric (project N a) := by
  intro k
  simp only [project, neg_mem N k]
  split
  · exact h k
  · exact map_zero _

/-- Conjugate symmetry follows from the zero derivative of the defect in
each coordinate. This uses no separate uniqueness principle for the flow. -/
theorem symm_of_deriv (hS : 0 < S) {a b : Orbit}
    (hi : Synthesis.Symmetric (a 0))
    (hs : ∀ t ∈ Icc 0 S, Synthesis.Symmetric (b t))
    (hd : ∀ t ∈ Icc 0 S, ∀ k : Mode,
      HasDerivWithinAt (fun r => a r k) (b t k) (Icc 0 S) t)
    {t : ℝ} (ht : t ∈ Icc 0 S) : Synthesis.Symmetric (a t) := by
  intro k
  have hz : ∀ r ∈ Icc 0 S, HasDerivWithinAt
      (fun u => conj (a u k) - a u (-k)) 0 (Icc 0 S) r := by
    intro r hr
    refine ((hd r hr k).star.sub (hd r hr (-k))).congr_deriv ?_
    rw [Complex.star_def, hs r hr k, sub_self]
  have hc := const_on_slab hS hz ht
  rw [hi k, sub_self] at hc
  exact sub_eq_zero.mp hc

/-- Solve the projected equation with a single scalar cutoff on all modes. -/
theorem scaled_exists (hS : 0 < S) (hR : 0 < R) (α : ℝ) (N : ℕ)
    (a₀ : Coeff) (hs : Synthesis.Symmetric a₀) :
    ∃ (x : ℝ → State N) (g : State N → ℝ),
      (∀ y : State N, ‖y‖ ≤ R → g y = 1) ∧ extend (x 0) = project N a₀ ∧
      (∀ t ∈ Icc 0 S, Synthesis.Symmetric (extend (x t))) ∧
      ∀ t ∈ Icc 0 S, ∀ k : Mode, HasDerivWithinAt (fun r => extend (x r) k)
        ((g (x t) : ℂ) * project N (rhs α (extend (x t)) (extend (x t))) k)
        (Icc 0 S) t := by
  let x₀ : State N := fun i => a₀ i
  obtain ⟨g, x, hg, hx, hdx⟩ := cutoff_flow hS hR (ambient_smooth α) x₀
  have hi : extend (x 0) = project N a₀ := by
    rw [hx]
    funext k
    by_cases hk : k ∈ box N <;> simp [extend, project, x₀, hk]
  let a : Orbit := fun t => extend (x t)
  let b : Orbit := fun t k =>
    (g (x t) : ℂ) * project N (reality (rhs α (a t) (a t))) k
  have hb (t : ℝ) (_ht : t ∈ Icc 0 S) : Synthesis.Symmetric (b t) := by
    intro k
    simp only [b, map_mul, Complex.conj_ofReal, project_symm N (reality_symm _) k]
  have hd (t) (ht : t ∈ Icc 0 S) (k) :
      HasDerivWithinAt (fun r => a r k) (b t k) (Icc 0 S) t := by
    refine (extend_deriv (hdx t ht) k).congr_deriv ?_
    by_cases hk : k ∈ box N
    · simp only [extend, dite_eq_left hk, Pi.smul_apply, Complex.real_smul, ambient,
        b, project, ite_eq_left hk, a]
    · simp only [extend, dite_eq_right hk, b, project, ite_eq_right hk, mul_zero]
  have ha (t) (ht : t ∈ Icc 0 S) : Synthesis.Symmetric (a t) :=
    symm_of_deriv hS (by rw [show a 0 = project N a₀ from hi]; exact project_symm N hs)
      hb hd ht
  refine ⟨x, g, hg, hi, ha, fun t ht k => ?_⟩
  have hd' := hd t ht k
  dsimp only [b] at hd'
  rw [reality_fixed (rhs_symm α (ha t ht))] at hd'
  exact hd'

end GsqgSingular.Galerkin.FiniteFlow
