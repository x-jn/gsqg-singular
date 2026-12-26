/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphPrimitive
public import GsqgSingular.LateGraphMask

@[expose] public section

/-!
# Passing a Fourier time derivative through a spatial cutoff

The increment formula is closed in the product of two path spaces.
This permits infinite convolution on the complete late interval, including
its two endpoints and the zero mode.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.PreparedYoung
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open WeightedStep (extend extend_on extend_continuousOn)
open LateGraph (Moving CutBound etaCoeff)

variable {P : Moving} {G : Grid} {E : Set ℝ} [CompactSpace E]
  {m : ℕ} {K Δ B c : ℝ}

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

def integralAt (P : Moving) (t : P.Time) : C(P.Time,V) →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := fun v => P.timeInt v t
      map_add' := by
        intro u v
        have e : extend (u+v) = fun s => extend u s + extend v s := by
          funext s
          by_cases h : s ∈ Icc P.a 0
          · rw [extend_on _ h,extend_on _ h,extend_on _ h]
            rfl
          simp [WeightedStep.extend,h]
        have hs : Icc P.a t.val ⊆ Icc P.a 0 := Icc_subset_Icc_right t.property.2
        rw [Moving.timeInt,e]
        exact intervalIntegral.integral_add
          (((extend_continuousOn u).mono hs).intervalIntegrable_of_Icc t.property.1)
          (((extend_continuousOn v).mono hs).intervalIntegrable_of_Icc t.property.1)
      map_smul' := by
        intro z u
        have e : extend (z • u) = fun s => z • extend u s := by
          funext s
          by_cases h : s ∈ Icc P.a 0
          · exact P.extend_smul _ _ h
          simp [WeightedStep.extend,h]
        rw [Moving.timeInt,e]
        exact intervalIntegral.integral_smul z (extend u) }
    |t.val-P.a| (fun v => by
      change ‖∫ s in P.a..t.val, extend v s‖ ≤ _
      rw [mul_comm]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      rw [uIoc_of_le t.property.1] at hs
      rw [extend_on _ (show s ∈ Icc P.a 0 from ⟨hs.1.le,hs.2.trans t.property.2⟩)]
      exact v.norm_coe_le_norm _)

theorem time_iff (u v : C(P.Time,V)) :
    P.TimeDeriv u v ↔ ∀ t : P.Time, integralAt P t v = u t - u P.left := by
  refine ⟨fun h t => P.increment h t,fun h t ht => ?_⟩
  have hd := (P.timeInt_deriv v ht).add_const (u P.left)
  refine hd.congr_of_mem (fun s hs => ?_) ht
  rw [extend_on _ hs]
  change u ⟨s,hs⟩ = integralAt P ⟨s,hs⟩ v + u P.left
  rw [h,sub_add_cancel]

theorem time_add {u v f g : C(P.Time,V)} (h : P.TimeDeriv u v) (h' : P.TimeDeriv f g) :
    P.TimeDeriv (u+f) (v+g) := by
  rw [time_iff] at *
  intro t
  rw [map_add,h,h',add_apply,add_apply]
  abel


theorem time_smul {u v : C(P.Time,V)} (h : P.TimeDeriv u v) (z : ℂ) :
    P.TimeDeriv (z • u) (z • v) := by
  rw [time_iff] at *
  intro t
  rw [map_smul,h,smul_sub]
  rfl

theorem time_sum {ι : Type*} {u v : C(P.Time,V)} {f g : ι → C(P.Time,V)}
    (hf : HasSum f u) (hg : HasSum g v) (hd : ∀ i, P.TimeDeriv (f i) (g i)) :
    P.TimeDeriv u v := by
  rw [time_iff]
  intro t
  refine ((integralAt P t).hasSum hg).unique
    (((hasSum_apply hf t).sub (hasSum_apply hf P.left)).congr_fun ?_)
  intro i
  exact (time_iff _ _).mp (hd i) t

end

theorem time_mask {U D : P.Paths G K E m} {C : ℤ → ℂ}
    (hK : 0 ≤ K) (hs : Summable (PacketBudget.windowCost G m K P.base C))
    (hd : ∀ j, P.TimeDeriv (coeff U j) (coeff D j)) (j : ℤ) :
    P.TimeDeriv (coeff ((P.admissible hK).mask G E m C U) j)
      (coeff ((P.admissible hK).mask G E m C D) j) :=
  time_sum ((P.admissible hK).mask_coeff hs U j) ((P.admissible hK).mask_coeff hs D j)
    (fun n => time_smul (hd (j-n)) (C n))


theorem time_window {U D : P.Paths G K E m} {i : ℕ}
    (hK : 0 ≤ K) (hb : CutBound G Δ i m K P.base B c)
    (hd : ∀ j, P.TimeDeriv (coeff U j) (coeff D j)) (j : ℤ) :
    P.TimeDeriv (coeff ((P.admissible hK).mask G E m (etaCoeff G Δ i) U) j)
      (coeff ((P.admissible hK).mask G E m (etaCoeff G Δ i) D) j) :=
  time_mask hK hb.summable hd j

end GsqgSingular.PreparedYoung
