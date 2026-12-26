/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphSelected
public import GsqgSingular.WeightedStepSource

@[expose] public section

/-!
# Primitive on the selected modes

At zero the equation integrates the velocity starting at the left
endpoint. At every other frequency it divides the selected graph by
the horizontal derivative. The velocity is retained independently,
so time integration does not incur any inverse mesh size.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 500000
open Set MeasureTheory Real
open scoped ENNReal ComplexConjugate
namespace GsqgSingular.LateGraph
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open WeightedStep (extend extend_on extend_continuousOn curve curve_apply)

def symbol (k : ℝ) : ℂ := Complex.I * k

@[simp] theorem symbol_zero : symbol 0 = 0 := by simp [symbol]
@[simp] theorem norm_symbol (k : ℝ) : ‖symbol k‖ = |k| := by
  simp [symbol]
@[simp] theorem symbol_neg (k : ℝ) : symbol (-k) = conj (symbol k) := by
  simp [symbol]

theorem symbol_ne {k : ℝ} (hk : k ≠ 0) : symbol k ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_symbol]; exact abs_pos.mpr hk)

theorem freq_ne {j : ℤ} (G : Grid) (hj : j ≠ 0) : G.freq j ≠ 0 := by
  have hp : 0 < (G.N:ℝ) := by exact_mod_cast G.positive
  exact div_ne_zero (Int.cast_ne_zero.mpr hj) hp.ne'

namespace Moving
variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {K k : ℝ} {G : Grid} (P : Moving)

def left : P.Time := ⟨P.a,left_mem_Icc.mpr P.interval⟩

def TimeDeriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (u v : C(P.Time,X)) :=
  ∀ t ∈ Icc P.a 0, HasDerivWithinAt (extend u) (extend v t) (Icc P.a 0) t

def timeInt (v : C(P.Time,V)) (t : ℝ) := ∫ s in P.a..t, extend v s

theorem timeInt_deriv (v : C(P.Time,V)) {t : ℝ} (ht : t ∈ Icc P.a 0) :
    HasDerivWithinAt (P.timeInt v) (extend v t) (Icc P.a 0) t := by
  have : Fact (t ∈ Icc P.a 0) := ⟨ht⟩
  have hc := extend_continuousOn v
  have hi := (hc.mono (uIcc_subset_Icc P.left.property ht)).intervalIntegrable (μ := volume)
  exact intervalIntegral.integral_hasDerivWithinAt_right hi
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)

def integralPath (v : C(P.Time,V)) : C(P.Time,V) :=
  curve (show ContinuousOn (P.timeInt v) (Icc P.a 0) from
    fun _ ht => (P.timeInt_deriv v ht).continuousWithinAt)

@[simp] theorem integralPath_apply (v : C(P.Time,V)) (t : P.Time) :
    P.integralPath v t = P.timeInt v t := rfl

theorem integralPath_deriv (v : C(P.Time,V)) : P.TimeDeriv (P.integralPath v) v :=
  fun _ ht => (P.timeInt_deriv v ht).congr_of_mem (fun _ hs => extend_on _ hs) ht

@[simp] theorem integralPath_left (v : C(P.Time,V)) : P.integralPath v P.left = 0 := by
  change (∫ s in P.a..P.a, extend v s) = 0
  exact intervalIntegral.integral_same

/-- Exact identity on every subinterval starting at the initial time. -/
theorem increment {u v : C(P.Time,V)} (h : P.TimeDeriv u v) (t : P.Time) :
    P.timeInt v t = u t - u P.left := by
  have hs : Icc P.a t.val ⊆ Icc P.a 0 := Icc_subset_Icc_right t.property.2
  have hi := ((extend_continuousOn v).mono hs).intervalIntegrable_of_Icc (μ := volume) t.property.1
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    ((extend_continuousOn u).mono hs) (fun r hr =>
      (h r (hs (Ioo_subset_Icc_self hr))).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le t.property.2))) hi
  rw [extend_on _ t.property,extend_on _ (left_mem_Icc.mpr P.interval)] at hh
  exact hh

theorem extend_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (z : ℂ) (u : C(P.Time,X)) {s : ℝ} (hs : s ∈ Icc P.a 0) :
    extend (z • u) s = z • extend u s := by
  rw [extend_on _ hs,extend_on _ hs]
  rfl

def primitive (k : ℝ) (X D : C(P.Time,Jet E m)) :=
  if k = 0 then P.integralPath D else (symbol k)⁻¹ • X

theorem primitive_dx (X D : C(P.Time,Jet E m)) (h : k = 0 → X = 0) :
    symbol k • P.primitive k X D = X := by
  by_cases hk : k = 0
  · rw [hk,symbol_zero,zero_smul,h hk]
  rw [primitive,ite_eq_right hk,smul_inv_smul₀ (symbol_ne hk)]

theorem primitive_deriv {X D : C(P.Time,Jet E m)}
    (h : k ≠ 0 → P.TimeDeriv X (symbol k • D)) :
    P.TimeDeriv (P.primitive k X D) D := by
  rw [primitive]
  split
  · exact P.integralPath_deriv _
  rename_i hk
  intro t ht
  have hh := (h hk t ht).const_smul ((symbol k)⁻¹)
  rw [P.extend_smul _ _ ht,inv_smul_smul₀ (symbol_ne hk)] at hh
  exact hh.congr_of_mem (fun _ hs => P.extend_smul _ _ hs) ht

theorem primitive_left (k : ℝ) (X D : C(P.Time,Jet E m)) :
    P.primitive k X D P.left = (symbol k)⁻¹ • X P.left := by
  rw [primitive]
  split
  · rename_i h
    rw [h,symbol_zero,inv_zero,zero_smul,P.integralPath_left]
  rfl

theorem primitive_left_norm (k : ℝ) (X D : C(P.Time,Jet E m)) :
    ‖P.primitive k X D P.left‖ = ‖X P.left‖ / |k| := by
  rw [P.primitive_left,norm_smul,norm_inv,norm_symbol,inv_mul_eq_div]

theorem primitive_of_off {X D : C(P.Time,Jet E m)} (hk : k ≠ 0) (h : X = 0) :
    P.primitive k X D = 0 := by
  rw [primitive,ite_eq_right hk,h]
  apply ContinuousMap.ext
  intro t
  change (symbol k)⁻¹ • (0 : Jet E m) = 0
  exact smul_zero _

end Moving
end GsqgSingular.LateGraph
