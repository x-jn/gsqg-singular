module

public import GsqgSingular.PropagatorDuhamel

@[expose] public section

/-! # A right inverse with split endpoint conditions, ev:frozen

For a projection P commuting with the generator, the complement is
integrated forward and the range backward. The integral formula and
differential equation hold even without commutation, which is needed
only to deduce the two endpoint conditions and uniqueness.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {a b t : ℝ} {F G X : ℝ → E}
    (hA : ContinuousOn A (Icc a b)) (P : E →L[ℝ] E)
    (hF : IntervalIntegrable F volume a b)

theorem map_integrable (hF : IntervalIntegrable F volume a b) :
    IntervalIntegrable (fun r => P (F r)) volume a b :=
  ⟨P.integrable_comp hF.1,P.integrable_comp hF.2⟩

variable [CompleteSpace E]

/-- The split evolution in ev:frozen. For the frozen generator A use
a constant operator field. For the purely forward branch take P = 0. -/
def frozen (t : ℝ) : E :=
  solveInt hA (hF.sub (map_integrable P hF)) a 0 t +
    solveInt hA (map_integrable P hF) b 0 t

theorem frozen_eq (ht : t ∈ Icc a b) :
    frozen hA P hF t = (∫ r in a..t, flow hA r t (F r - P (F r))) -
      ∫ r in t..b, flow hA r t (P (F r)) := by
  have hab := ht.1.trans ht.2
  rw [frozen,solveInt_duhamel hA _ (left_mem_Icc.mpr hab) _ ht,
    solveInt_duhamel hA _ (right_mem_Icc.mpr hab) _ ht,
    intervalIntegral.integral_symm b t]
  simp only [map_zero,zero_add,sub_eq_add_neg,neg_neg]

theorem frozen_solves (hab : a ≤ b) :
    Solves A F a b a (frozen hA P hF a) (frozen hA P hF) := by
  have hu := solveInt_solves hA (hF.sub (map_integrable P hF)) (left_mem_Icc.mpr hab) 0
  have hv := solveInt_solves hA (map_integrable P hF) (right_mem_Icc.mpr hab) 0
  refine ⟨hu.1.add hv.1,rfl,?_⟩
  filter_upwards [hu.2.2,hv.2.2] with r h₁ h₂ hr
  refine ((h₁ hr).add (h₂ hr)).congr_deriv ?_
  simp only [frozen,map_add]
  abel

theorem frozen_continuousOn (hab : a ≤ b) : ContinuousOn (frozen hA P hF) (Icc a b) :=
  ((solves_iff_mild hA hF (left_mem_Icc.mpr hab)).mp (frozen_solves hA P hF hab)).1

theorem frozen_terminal (hab : a ≤ b) (hP : ∀ x, P (P x) = P x)
    (hcomm : ∀ t ∈ Icc a b, ∀ x, P (A t x) = A t (P x)) :
    P (frozen hA P hF b) = 0 := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hi := hF.sub (map_integrable P hF)
  have hp := intertwine P hcomm (solveInt_solves hA hi ha 0)
  have hp' : Solves A (fun _ => 0) a b a 0 (fun t => P (solveInt hA hi a 0 t)) := by
    simpa only [map_zero,map_sub,hP,sub_self] using hp
  have he := solves_unique hA intervalIntegrable_const ha hp' (flow_solves hA ha 0) hb
  rw [frozen,solveInt_self hA _ hb,add_zero]
  exact he.trans (map_zero _)

theorem frozen_initial (hab : a ≤ b) (hP : ∀ x, P (P x) = P x)
    (hcomm : ∀ t ∈ Icc a b, ∀ x, P (A t x) = A t (P x)) :
    P (frozen hA P hF a) = frozen hA P hF a := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hi := map_integrable P hF
  have hu := solveInt_solves hA hi hb 0
  have hp := intertwine P hcomm hu
  have hp' : Solves A (fun r => P (F r)) a b b 0 (fun t => P (solveInt hA hi b 0 t)) := by
    simpa only [map_zero,hP] using hp
  rw [frozen,solveInt_self hA _ ha,zero_add]
  exact solves_unique hA hi hb hp' hu ha

theorem frozen_unique (hab : a ≤ b) (hP : ∀ x, P (P x) = P x)
    (hcomm : ∀ t ∈ Icc a b, ∀ x, P (A t x) = A t (P x))
    (hX : Solves A F a b a (X a) X) (h₀ : P (X a) = X a) (h₁ : P (X b) = 0) :
    EqOn X (frozen hA P hF) (Icc a b) := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hY := frozen_solves hA P hF hab
  have hu := intertwine P hcomm hX
  have hv := intertwine P hcomm hY
  have hu' : Solves A (fun r => P (F r)) a b b 0 (fun t => P (X t)) :=
    ⟨hu.1,h₁,hu.2.2⟩
  have hv' : Solves A (fun r => P (F r)) a b b 0 (fun t => P (frozen hA P hF t)) :=
    ⟨hv.1,frozen_terminal hA P hF hab hP hcomm,hv.2.2⟩
  have he := solves_unique hA (map_integrable P hF) hb hu' hv' ha
  have hx := h₀.symm.trans (he.trans (frozen_initial hA P hF hab hP hcomm))
  exact solves_unique hA hF ha ⟨hX.1,hx,hX.2.2⟩ hY

end GsqgSingular.Propagator
