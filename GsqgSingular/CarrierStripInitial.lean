/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripGrid
public import GsqgSingular.GraphLevelResponseInitial

@[expose] public section

/-!
# All-order initial traces from the same carrier

The auxiliary norm uses order 2m with unit horizontal scale. This
controls a full vertical m-jet at every horizontal frequency with
m additional powers of horizontal frequency.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open GraphLevel.ErrorMode
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {S ε : ℝ} {W : Weights (Time.J S)} {m M N : ℕ} {hN : 0 < N}
    {Z : Coeff}

/-- Lower the vertical jet without altering its value or representative. -/
def startTrace (h : 0 ≤ S) (m : ℕ)
    (v : Strip (Time.startWeights S zero_lt_one) (Mixed.first N hN) ε (m+m))
    (i : ℤ) : Jet (domain ε) m :=
  derivativeCLM (domain ε) (m+m) (by omega : 0+m ≤ m+m)
    (coeff v ((i:ℝ)/N) ⟨0, left_mem_Icc.mpr h⟩)

theorem startTrace_value (h : 0 ≤ S)
    (v : Strip (Time.startWeights S zero_lt_one) (Mixed.first N hN) ε (m+m))
    (i : ℤ) (y : domain ε) :
    value 0 (startTrace h m v i) y =
      value 0 (coeff v ((i:ℝ)/N) ⟨0, left_mem_Icc.mpr h⟩) y := by
  rw [startTrace, value_inside _ y.property, value_inside _ y.property, coord_derivativeCLM]
  rfl

theorem startTrace_bound (h : 0 ≤ S) (m : ℕ)
    (v : Strip (Time.startWeights S zero_lt_one) (Mixed.first N hN) ε (m+m)) :
    Summable (Time.startWeight N m (startTrace h m v)) ∧
      ∑' i, Time.startWeight N m (startTrace h m v) i ≤ ‖v‖ := by
  let V := Time.startWeights S zero_lt_one
  let t : Time.J S := ⟨0,left_mem_Icc.mpr h⟩
  have hb (i : ℤ) : Time.startWeight N m (startTrace h m v) i ≤
      V.envelope ((i:ℝ)/N) (coeff v ((i:ℝ)/N)) := by
    let k := (i:ℝ)/N
    let u := coeff v k t
    let z := startTrace h m v i
    have hd : P 1 k ^ m * A 1 k z ≤ A 1 k u :=
      derivative_le_A zero_le_one k u (by omega : 0+m ≤ m+m) (by omega : 0+m+m ≤ m+m)
    refine le_trans ?_ (V.le_envelope k (coeff v k) t)
    change (1+|k|)^m * ‖z‖ ≤ Real.exp (0*|k|) / 1 * A 1 k u
    rw [zero_mul, Real.exp_zero, div_one, one_mul]
    rw [show 1 + |k| = P 1 k by simp [P]]
    exact (mul_le_mul_of_nonneg_left (norm_le_A zero_le_one k z)
      (pow_nonneg (P_nonneg zero_le_one _) _)).trans hd
  have hs : Summable (Time.startWeight N m (startTrace h m v)) :=
    Summable.of_nonneg_of_le (fun _ => by unfold Time.startWeight; positivity) hb
      (first_mass v).summable
  exact ⟨hs, hasSum_le hb hs.hasSum (first_mass v)⟩

theorem initial_jet (h : 0 ≤ S) (hN : 0 < N) (V : Weights (Time.J S)) (M m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(Time.J S, ℝ)) (p : ℕ) :
    let v := wave (Time.startWeights S zero_lt_one) (first N hN) (m+m) hZ r p
    let g := startTrace h m v
    Time.InitialJet h (wave V (first N hN) M hZ r p) m g ∧
      Summable (Time.startWeight N m g) ∧
      ∑' i, Time.startWeight N m g i ≤ ‖v‖ := by
  intro v g
  refine ⟨?_, startTrace_bound h m v⟩
  intro i y
  have hu := first_ae.mp (coeff_wave V (first N hN) M hZ r p) i
  have hv := first_ae.mp
    (coeff_wave (Time.startWeights S zero_lt_one) (first N hN) (m+m) hZ r p) i
  unfold g v
  rw [startTrace_value, hu, hv]

theorem initial_jet_le (h : 0 ≤ S) (hN : 0 < N) (V : Weights (Time.J S)) (M m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(Time.J S, ℝ)) (p : ℕ) {B : ℝ}
    (hb : ‖wave (Time.startWeights S zero_lt_one) (first N hN) (m+m) hZ r p‖ ≤ B) :
    ∃ g, Time.InitialJet h (wave V (first N hN) M hZ r p) m g ∧
      Summable (Time.startWeight N m g) ∧ ∑' i, Time.startWeight N m g i ≤ B := by
  obtain ⟨hi,hs,hu⟩ := initial_jet h hN V M m hZ r p
  exact ⟨_,hi,hs,hu.trans hb⟩

end GsqgSingular.Carrier.Lift
