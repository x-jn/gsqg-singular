module

public import GsqgSingular.PropagatorCappedSource

@[expose] public section

/-! # Algebra of the least-cost source controls -/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory Horizontal Horizontal.VerticalJet
open WeightedStep (extend price)

variable {s : ℝ} {E : Type*} [NormedAddCommGroup E]

theorem extend_plus (X Y : C(Icc s 0,E)) : extend (X+Y) = extend X + extend Y := by
  funext t
  by_cases ht : t ∈ Icc s 0
  · rw [WeightedStep.extend_on _ ht,Pi.add_apply,WeightedStep.extend_on _ ht,
      WeightedStep.extend_on _ ht]
    rfl
  simp [WeightedStep.extend,ht]

theorem extend_scale [NormedSpace ℂ E] (z : ℂ) (X : C(Icc s 0,E)) :
    extend (z • X) = z • extend X := by
  funext t
  by_cases ht : t ∈ Icc s 0
  · rw [WeightedStep.extend_on _ ht,Pi.smul_apply,WeightedStep.extend_on _ ht]
    rfl
  simp [WeightedStep.extend,ht]

private theorem scaled_bound {p q a b : ℝ} (z : ℂ) (h : p*a ≤ q*b) :
    p*(‖z‖*a) ≤ q*(‖z‖*b) := by
  rw [mul_left_comm p,mul_left_comm q]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

private theorem added_bound {p q a b a' b' x : ℝ}
    (h : p*a ≤ q*b) (h' : p*a' ≤ q*b') (hp : 0 ≤ p) (hx : x ≤ a+a') :
    p*x ≤ q*(b+b') := by
  refine (mul_le_mul_of_nonneg_left hx hp).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add h h'

variable {ε α L K P Q S f h g i k D g' i' : ℝ} {φ : ℝ → ℝ} {b c M : ℕ}
    {J J' : ℕ → ℝ} {w : StripProfile α ε φ}
    {N N' : C(Icc s 0,Jet (domain ε) M)}

theorem CappedSource.smul (hN : CappedSource w K L P f Q S h b c k g i J N) (z : ℂ) :
    CappedSource w K L P f Q S h b c k (‖z‖*g) (‖z‖*i) (fun j => ‖z‖*J j) (z • N) := by
  obtain ⟨⟨hg,hi,hj⟩,hI,hG,hJ⟩ := hN
  refine ⟨⟨mul_nonneg (norm_nonneg _) hg,mul_nonneg (norm_nonneg _) hi,
    fun _ hm => mul_nonneg (norm_nonneg _) (hj _ hm)⟩,?_,?_,?_⟩
  · filter_upwards [hI] with r hr
    rw [← total_jet_eq,extend_scale,Pi.smul_apply,A_smul]
    rw [← total_jet_eq] at hr
    exact scaled_bound z hr
  · filter_upwards [hG] with r hr
    rw [extend_scale,Pi.smul_apply,map_smul,norm_smul]
    exact scaled_bound z hr
  · intro j hm
    filter_upwards [hJ j hm] with r hr
    rw [jetNorm,extend_scale,Pi.smul_apply,map_smul,norm_smul]
    exact scaled_bound z hr

theorem CappedSource.add (hN : CappedSource w K L P f Q S h b c k g i J N)
    (hN' : CappedSource w K L P f Q S h b c k g' i' J' N') :
    CappedSource w K L P f Q S h b c k (g+g') (i+i') (J+J') (N+N') := by
  obtain ⟨⟨hg,hi,hj⟩,hI,hG,hJ⟩ := hN
  obtain ⟨⟨hg',hi',hj'⟩,hI',hG',hJ'⟩ := hN'
  refine ⟨⟨add_nonneg hg hg',add_nonneg hi hi',
    fun _ hm => add_nonneg (hj _ hm) (hj' _ hm)⟩,?_,?_,?_⟩
  · filter_upwards [hI,hI'] with r hr hr'
    rw [← total_jet_eq,extend_plus,Pi.add_apply]
    rw [← total_jet_eq] at hr hr'
    exact added_bound hr hr' (Real.exp_pos _).le (A_add zero_le_one _ _ _)
  · filter_upwards [hG,hG'] with r hr hr'
    rw [extend_plus,Pi.add_apply,map_add]
    exact added_bound hr hr' (by positivity) (norm_add_le _ _)
  · intro j hm
    filter_upwards [hJ j hm,hJ' j hm] with r hr hr'
    rw [jetNorm,extend_plus,Pi.add_apply,map_add,Pi.add_apply]
    exact added_bound hr hr' (by unfold horizontal; positivity) (norm_add_le _ _)

theorem price_smul (M : ℕ) (L P D k g i : ℝ) (J : ℕ → ℝ) (z : ℂ) :
    price M L P D k (‖z‖*g) (‖z‖*i) (fun j => ‖z‖*J j) =
      ‖z‖ * price M L P D k g i J := by
  unfold price
  rw [← Finset.mul_sum]
  ring

theorem price_add (M : ℕ) (L P D k g i g' i' : ℝ) (J J' : ℕ → ℝ) :
    price M L P D k (g+g') (i+i') (J+J') =
      price M L P D k g i J + price M L P D k g' i' J' := by
  simp only [price,Pi.add_apply,Finset.sum_add_distrib]
  ring

end GsqgSingular.Propagator
