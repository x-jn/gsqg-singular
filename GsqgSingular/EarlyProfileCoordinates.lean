/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileConcrete

@[expose] public section

/-!
# First and second derivatives at the profile interface

The strip data use ordered coordinate derivatives. The characteristic
construction uses operator norms for its spatial Lipschitz estimates.
-/

noncomputable section
open Set
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile
open GlobalEnergy (axis jet step SupBound)
open PV.Convolution (component)

variable {A S : ℝ} {f : Field} {m : ℕ} {V : Velocity}

theorem linear_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Point →L[ℝ] E) (hA : 0 ≤ A) (h : ∀ i, ‖L (axis i)‖ ≤ A) :
    ‖L‖ ≤ 2*A := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  have he : x = x.1 • axis false + x.2 • axis true := by
    ext <;> simp [axis]
  rw [show L x = x.1 • L (axis false) + x.2 • L (axis true) from
    (congrArg L he).trans (by rw [map_add,map_smul,map_smul])]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add
    (mul_le_mul (norm_fst_le x) (h false) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le x) (h true) (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem first_bound (hA : 0 ≤ A) (hf : SupBound 1 (m+1) f A) (x : Point) :
    ‖fderiv ℝ f x‖ ≤ 2*A := by
  apply linear_bound _ hA
  intro i
  simpa only [jet,step,one_smul,Real.norm_eq_abs] using hf [i] (by simp) x

theorem second_bound (hA : 0 ≤ A) (hf : SupBound 1 (m+1+1) f A)
    (hc : ContDiff ℝ (m+1+1 : ℕ) f) (x : Point) :
    ‖iteratedFDeriv ℝ 2 f x‖ ≤ 4*A := by
  have hs : ContDiff ℝ 2 f := hc.of_le (by exact_mod_cast (show 2 ≤ m+1+1 by omega))
  have hd := (hs.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have he (b : Bool) (v : Point) :
      fderiv ℝ (step 1 b f) x v = fderiv ℝ (fderiv ℝ f) x v (axis b) := by
    unfold step
    rw [fderiv_clm_apply hd (differentiableAt_const (c := (1:ℝ) • axis b))]
    simp
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,show 4*A = 2*(2*A) by ring]
  apply linear_bound _ (by positivity)
  intro i
  apply linear_bound _ hA
  intro j
  rw [Real.norm_eq_abs,← he]
  have hh : |fderiv ℝ (step 1 j f) x ((1:ℝ) • axis i)| ≤ A :=
    hf [i,j] (by simp) x
  rwa [one_smul] at hh

theorem vector_bound {u : Point → Point} (hA : 0 ≤ A)
    (hf : ∀ i, SupBound 1 (m+1) (fun x => component i (u x)) A)
    (hc : ContDiff ℝ (m+1 : ℕ) u) (x : Point) :
    ‖fderiv ℝ u x‖ ≤ 2*A := by
  have hd := (hc.differentiable (by simp) x).hasFDerivAt
  let j₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let j₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h₁ : ‖fderiv ℝ (j₁ ∘ u) x‖ ≤ 2*A := first_bound hA (hf false) x
  have h₂ : ‖fderiv ℝ (j₂ ∘ u) x‖ ≤ 2*A := first_bound hA (hf true) x
  rw [(j₁.hasFDerivAt.comp x hd).fderiv] at h₁
  rw [(j₂.hasFDerivAt.comp x hd).fderiv] at h₂
  apply (fderiv ℝ u x).opNorm_le_bound (by positivity)
  intro y
  rw [Prod.norm_def]
  exact max_le
    (((j₁.comp _).le_opNorm y).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))
    (((j₂.comp _).le_opNorm y).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))

theorem Spatial.of_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Point → E} {n : ℕ} (h : Spatial S m f) (hn : n ≤ m) :
    Spatial S n f := ⟨fun t ht => (h.1 t ht).of_le (by exact_mod_cast hn),
      fun j hj => h.2 j (hj.trans hn)⟩

theorem vector_slope {K : ℝ≥0} (hV : Spatial S (m+1) V)
    (hb : ∀ t ∈ Icc 0 S, ∀ i, SupBound 1 1 (fun x => component i (V t x)) K) :
    slopeBound S V (2*K) := by
  intro t ht x
  rw [NNReal.coe_mul,NNReal.coe_ofNat]
  exact vector_bound (m := 0) (NNReal.coe_nonneg K) (hb _ ht)
    ((hV.of_le (show 1 ≤ m+1 by omega)).1 _ ht) x

end GsqgSingular.EarlyProfile
