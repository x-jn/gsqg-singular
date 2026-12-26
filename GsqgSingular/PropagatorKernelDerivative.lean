module

public import GsqgSingular.PropagatorKernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

/-! # Moving derivatives onto the compactly supported density

Translation of the input absorbs the full vertical derivative. The
dominating function is the integrable singular kernel itself. The
estimate for the exterior piece therefore applies at the top order
without requiring an extra derivative of the density.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter
open Band (G d)

variable {q k R H B : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E}

private def shift (q k R : ℝ) (σ : ℝ → ℝ) (f : ℝ → E) (y : ℝ) :=
  ∫ v in Ioc (0:ℝ) R, G q k v • f (y + σ v)

private theorem shift_integrable (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hR : 0 ≤ R)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hf : Continuous f) (y : ℝ) :
    Integrable (fun v => G q k v • f (y + σ v)) (volume.restrict (Ioc 0 R)) :=
  (green_smul_integrable hq k hR
    (f := fun v => f (y + σ v)) (hf.comp (continuous_const.add hσ)).continuousOn).1

private theorem shift_continuous (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hR : 0 ≤ R)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hf : Continuous f) (hh : ∀ z, ‖f z‖ ≤ H) :
    Continuous (shift q k R σ f) := by
  refine continuous_of_dominated
    (F := fun y v => G q k v • f (y + σ v))
    (fun y => (shift_integrable hq k hR hσ hf y).1)
    (fun y => Eventually.of_forall fun v => ?_)
    ((green_integrable hq k hR).1.norm.mul_const H)
    (Eventually.of_forall fun v => ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hh _) (norm_nonneg _)
  · exact continuous_const.smul (hf.comp (continuous_id.add continuous_const))

private theorem shift_deriv (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hR : 0 ≤ R)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hf : Continuous f) (hh : ∀ z, ‖f z‖ ≤ H)
    (hg : ∀ z, HasDerivAt g (f z) z) (y : ℝ) :
    HasDerivAt (shift q k R σ g) (shift q k R σ f y) y := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr (fun z => (hg z).continuousAt)
  have hi := shift_integrable hq k hR hσ hc
  have hi' := shift_integrable hq k hR hσ hf y
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x v => G q k v • g (x + σ v)) (F' := fun x v => G q k v • f (x + σ v))
    (s := univ) (x₀ := y) univ_mem (Eventually.of_forall fun x => (hi x).1)
    (hi y) hi'.1 (Eventually.of_forall fun v x _ => ?_)
    ((green_integrable hq k hR).1.norm.mul_const H) (Eventually.of_forall fun v x _ => ?_)).2
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hh _) (norm_nonneg _)
  · have hd := (hg (x + σ v)).scomp x ((hasDerivAt_id' x).add_const (σ v))
    simp only [Function.comp_def,one_smul] at hd
    exact hd.const_smul (G q k v)

private theorem green_eq_shift (q k : ℝ) (hR : 0 ≤ R) (f : ℝ → E) :
    green q k R f = fun y => shift q k R (fun v => -v) f y + shift q k R id f y := by
  funext y
  simp only [green,shift,intervalIntegral.integral_of_le hR,id_eq,sub_eq_add_neg]

theorem green_continuous (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hR : 0 ≤ R)
    (hf : Continuous f) (hh : ∀ z, ‖f z‖ ≤ H) : Continuous (green q k R f) := by
  rw [green_eq_shift q k hR]
  exact (shift_continuous hq k hR continuous_neg hf hh).add
    (shift_continuous hq k hR continuous_id hf hh)

theorem green_deriv (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hR : 0 ≤ R)
    (hf : Continuous f) (hh : ∀ z, ‖f z‖ ≤ H)
    (hg : ∀ z, HasDerivAt g (f z) z) (y : ℝ) :
    HasDerivAt (green q k R g) (green q k R f y) y := by
  rw [green_eq_shift q k hR,green_eq_shift q k hR]
  exact (shift_deriv hq k hR continuous_neg hf hh hg y).add
    (shift_deriv hq k hR continuous_id hf hh hg y)

variable {M j : ℕ} {A : ℕ → ℝ} {δ : ℝ}

/-- Transferring all derivatives to a bounded smooth density gives
regularity as well as an identity at every order, up to and including M. -/
theorem green_regular (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hR : 0 ≤ R)
    (hf : ContDiff ℝ M f) (hb : ∀ i ≤ M, ∀ z, ‖iteratedDeriv i f z‖ ≤ A i) :
    ContDiff ℝ M (green q k R f) ∧
      ∀ i ≤ M, iteratedDeriv i (green q k R f) = green q k R (iteratedDeriv i f) := by
  have hc (i : ℕ) (hi : i ≤ M) := hf.continuous_iteratedDeriv i (Nat.cast_le.mpr hi)
  have hd (i : ℕ) (hi : i < M) (y : ℝ) :
      HasDerivAt (green q k R (iteratedDeriv i f))
        (green q k R (iteratedDeriv (i+1) f) y) y := by
    refine green_deriv hq k hR (hc _ hi) (hb _ hi) ?_ y
    intro z
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv i (Nat.cast_lt.mpr hi) z).hasDerivAt
  have he (i : ℕ) (hi : i ≤ M) :
      iteratedDeriv i (green q k R f) = green q k R (iteratedDeriv i f) := by
    induction i with
    | zero => rw [iteratedDeriv_zero,iteratedDeriv_zero]
    | succ i ih =>
      rw [iteratedDeriv_succ,ih (Nat.le_of_succ_le hi)]
      exact funext fun y => (hd i hi y).deriv
  refine ⟨contDiff_nat_iff_iteratedDeriv.mpr ⟨?_,?_⟩,he⟩
  · intro i hi
    rw [he i hi]
    exact green_continuous hq k hR (hc i hi) (hb i hi)
  · intro i hi
    rw [he i hi.le]
    exact fun y => (hd i hi y).differentiableAt

/-- The cutoff inequality at derivative j. The j = 0 far term uses
the L¹ mass. At j > 0 it uses only the previous derivative. -/
theorem green_jet_cut [CompleteSpace E] {α : ℝ} (ha : 1 < α) (ha' : α < 2) (k y : ℝ)
    (hδ : δ ∈ Ioc 0 R) (hf : ContDiff ℝ M f)
    (hb : ∀ i ≤ M, ∀ z, ‖iteratedDeriv i f z‖ ≤ A i)
    (hi : Integrable f volume) (hB : (∫ z, ‖f z‖) ≤ B) (hj : j ≤ M) :
    let β := 2-α
    ‖iteratedDeriv j (green (α-1) k R f) y‖ ≤
      2 * d (α-1) / β * δ^β * A j +
      2 * d (α-1) * δ^(β-1) * (if j = 0 then B else 2 * A (j-1)) := by
  intro β
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ha,by linarith only [ha']⟩
  rw [(green_regular hq k (hδ.1.le.trans hδ.2) hf hb).2 j hj]
  cases j with
  | zero =>
    have he := hb 0 hj
    rw [iteratedDeriv_zero] at he ⊢
    rw [ite_eq_left rfl]
    refine (green_cut_zero hq k y hδ hf.continuous he hi hB).trans_eq ?_
    rw [show 1-(α-1) = β by unfold β; ring,show -(α-1) = β-1 by unfold β; ring]
    ring
  | succ j =>
    have hd (z : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f z) z := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv j (Nat.cast_lt.mpr hj) z).hasDerivAt
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact (ev_cut_derivative ha ha' k y hδ
      (hf.continuous_iteratedDeriv _ (Nat.cast_le.mpr hj)) (hb _ hj) hd
      (hb _ (Nat.le_of_succ_le hj))).trans_eq (by ring)

end GsqgSingular.Propagator
