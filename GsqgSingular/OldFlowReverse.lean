/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowComparison
public import GsqgSingular.FrameExistence
public import GsqgSingular.Propagator

@[expose] public section

/-!
# Two-sided Euclidean norm estimates in dimension two

The native norm on Point is the maximum norm. The Euclidean operator
norm below is the least nonnegative bound for action on Euclidean lengths.
Conservation of the wedge proves equality for inverse maps.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter MovingFrame FlowJacobian

variable {a b u v K : ℝ} {A : ℝ → Mat} {g : ℝ → ℝ} {X Y : ℝ → Point} {P Q : Mat}

theorem LinearPath.wedge_eq (hx : LinearPath A a b X) (hy : LinearPath A a b Y)
    (ht : ∀ᵐ r, r ∈ Icc a b → traceless (A r))
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) : FlowJacobian.wedge (X v) (Y v) = FlowJacobian.wedge (X u) (Y u) := by
  have hc : AbsolutelyContinuousOnInterval (fun r => FlowJacobian.wedge (X r) (Y r)) a b :=
    ((ac_fst hx.ac).fun_mul (ac_snd hy.ac)).sub ((ac_fst hy.ac).fun_mul (ac_snd hx.ac))
  have hd : ∀ᵐ r, r ∈ uIcc a b → HasDerivAt (fun s => FlowJacobian.wedge (X s) (Y s)) 0 r := by
    rw [uIcc_of_le (hu.1.trans hu.2)]
    filter_upwards [hx.law,hy.law,ht] with r h₁ h₂ h₃ h
    exact (wedge_derivative (h₁ h) (h₂ h)).congr_deriv
      (FrameExistence.wedge_trace (h₃ h) _ _)
  obtain ⟨c,hc'⟩ := hc.const_of_ae_hasDerivAt_zero hd
  exact (hc' v (Icc_subset_uIcc hv)).trans (hc' u (Icc_subset_uIcc hu)).symm

theorem wedge_bound (x y : Point) : FlowJacobian.wedge x y ≤ normE x * normE y := by
  apply le_of_sq_le_sq _ (mul_nonneg (normE_nonneg _) (normE_nonneg _))
  rw [mul_pow,normE_sq,normE_sq,FlowJacobian.wedge]
  linarith only [sq_nonneg (x.1*y.1+x.2*y.2)]

theorem wedge_self (x : Point) : FlowJacobian.wedge x (J x) = normE x ^ 2 := by
  rw [FlowJacobian.wedge,J_apply,normE_sq]
  ring

theorem normE_J (x : Point) : normE (J x) = normE x := by
  simp [J_apply,normE,Stretch.length,add_comm]

def Bound (P : Mat) (K : ℝ) : Prop := 0 ≤ K ∧ ∀ x, normE (P x) ≤ K * normE x

def opE (P : Mat) : ℝ := sInf {K | Bound P K}

theorem Bound.op_le (h : Bound P K) : opE P ≤ K :=
  csInf_le (show BddBelow {r | Bound P r} from ⟨0,fun _ hr => hr.1⟩) h

theorem op_bound (P : Mat) : Bound P (opE P) := by
  have hs : {r | Bound P r}.Nonempty := by
    refine ⟨2*‖P‖,by positivity,?_⟩
    intro x
    rw [mul_assoc]
    exact (normE_le_norm (P x)).trans (mul_le_mul_of_nonneg_left
      ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_normE _) (norm_nonneg _)))
      (by norm_num))
  have hc : IsClosed {r | Bound P r} := by
    change IsClosed {r | 0 ≤ r ∧ ∀ x, normE (P x) ≤ r * normE x}
    simp_rw [ofPred_and,ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_le continuous_const
      (continuous_id.mul continuous_const))
  exact hc.csInf_mem hs ⟨0,fun _ hr => hr.1⟩

theorem Bound.reverse (h : Bound P K) (hP : ∀ x y, FlowJacobian.wedge (P x) (P y) = FlowJacobian.wedge x y)
    (hQ : ∀ x, P (Q x) = x) : Bound Q K := by
  refine ⟨h.1,fun x => ?_⟩
  rcases (normE_nonneg (Q x)).eq_or_lt with he | he
  · rw [← he]
    exact mul_nonneg h.1 (normE_nonneg _)
  apply (mul_le_mul_iff_left₀ he).mp
  have hd := wedge_bound (P (Q x)) (P (J (Q x)))
  rw [hP,wedge_self,hQ] at hd
  have hs := h.2 (J (Q x))
  rw [normE_J] at hs
  linarith only [hd,mul_le_mul_of_nonneg_left hs (normE_nonneg x)]

theorem op_inverse (hP : ∀ x y, FlowJacobian.wedge (P x) (P y) = FlowJacobian.wedge x y)
    (hQ : ∀ x, P (Q x) = x) (hR : ∀ x, Q (P x) = x) :
    opE P = opE Q := by
  have hT (x y : Point) : FlowJacobian.wedge (Q x) (Q y) = FlowJacobian.wedge x y := by
    rw [← hP (Q x) (Q y),hQ,hQ]
  exact le_antisymm ((op_bound Q).reverse hT hR).op_le ((op_bound P).reverse hP hQ).op_le

/-- Application to any fundamental matrix, without a continuity
assumption on the coefficient. The columns need only be AC. -/
theorem Growth.propagator (h : Growth A g a b K)
    (ht : ∀ᵐ r, r ∈ Icc a b → traceless (A r))
    (hu : u ∈ Icc a b) (hv : v ∈ Icc u b) (hg : 0 < g u)
    (hg' : 0 ≤ g v) (hk : 0 ≤ K)
    {Φ : ℝ → Mat} (hΦ : ∀ x, LinearPath A u v (fun t => Φ t x))
    (h₀ : ∀ x, Φ u x = x) (hQ : ∀ x, Φ v (Q x) = x) (hR : ∀ x, Q (Φ v x) = x) :
    opE (Φ v) = opE Q ∧ opE (Φ v) ≤ K * (g v / g u) := by
  have hW (x y : Point) : FlowJacobian.wedge (Φ v x) (Φ v y) = FlowJacobian.wedge x y := by
    have h' := (hΦ x).wedge_eq (hΦ y)
      (ht.mono fun _ h' hr => h' (Icc_subset_Icc hu.1 hv.2 hr))
      (left_mem_Icc.mpr hv.1) (right_mem_Icc.mpr hv.1)
    simpa only [h₀] using h'
  refine ⟨op_inverse hW hQ hR,Bound.op_le ⟨mul_nonneg hk (div_nonneg hg' hg.le),?_⟩⟩
  intro x
  have he := h hu.1 hv.1 hv.2 (hΦ x)
  rw [h₀] at he
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hg]
  exact he

theorem Growth.flow (h : Growth A g a b K)
    (ht : ∀ᵐ r, r ∈ Icc a b → traceless (A r))
    (hu : u ∈ Icc a b) (hv : v ∈ Icc u b) (hg : 0 < g u)
    (hg' : 0 ≤ g v) (hk : 0 ≤ K) (hA : ContinuousOn A (Icc a b)) :
    opE (Propagator.flow hA u v) = opE (Propagator.flow hA v u) ∧
      opE (Propagator.flow hA u v) ≤ K * (g v / g u) := by
  have h' : v ∈ Icc a b := ⟨hu.1.trans hv.1,hv.2⟩
  refine h.propagator ht hu hv hg hg' hk (Φ := Propagator.flow hA u) ?_
    (Propagator.flow_self hA hu) ?_ ?_
  · intro x
    exact (LinearPath.of_classical (hu.1.trans hu.2) hA
      (Propagator.flow_deriv hA hu x)).restrict hu h'
  · exact Propagator.flow_cancel hA h' hu
  · exact Propagator.flow_cancel hA hu h'

end GsqgSingular.OldFlow
end
