/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileCoordinates
public import GsqgSingular.EarlyProfileClockData

@[expose] public section

/-!
# The genuine moving frame as input to the regularized transport

The coefficient bounds follow from the matrix path and the physical
frequency at the joining time. All other spatial estimates use exactly
the ordered derivatives in the strip hypotheses.
-/

noncomputable section
open Set
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile
open MovingFrame (Mat Frame)
open TimeChange (longitudinal transverse speed freq)
open FirstStretch (Box)
open StripTimes (exponent)
open GlobalEnergy (SupBound)
open PV.Convolution (component)
open EarlyKernel (kc εc)

variable {T P c C τ l L Q α f d M R S t : ℝ} {N : ℝ → Mat} {F : Frame T N}
  {b : ℝ → ℝ} {Wb : Path} {O Y : Velocity} {m : ℕ} {g : Field}
  {K J A G : ℝ≥0}

theorem shear_continuous (F : Frame T N) (hS : S ≤ T) (hN : ContinuousOn N (Icc 0 T)) :
    ContinuousOn (transverse F) (Icc 0 S) := by
  have he : ContinuousOn F.e (Icc 0 T) := HasDerivWithinAt.continuousOn F.de
  have hj := MovingFrame.J.continuous.comp_continuousOn he
  have hv := hN.clm_apply hj
  have hu := hN.clm_apply he
  exact (((he.fst.mul hv.fst).add (he.snd.mul hv.snd)).add
    ((hj.fst.mul hu.fst).add (hj.snd.mul hu.snd))).mono (Icc_subset_Icc_right hS)

def coefficientCap (Q : ℝ) : ℝ≥0 := (Q^3).toNNReal

theorem frame_controls (ha : 1 < α) (hb : α < 2)
    (hD : TimeChange.Data T P c C τ l L Q F b)
    (hf : 0 < f) (hQ : 1 ≤ Q) (hcost : f*l^2 ≤ Q) (hS : S ∈ Icc 0 T)
    (hjoin : TimeChange.freq f T F.g S = Q ^ StripTimes.exponent α) (hC : 4*C ≤ Q)
    (hN : ContinuousOn N (Icc 0 T)) (hB : ∀ r ∈ Icc 0 T, Box (N r) (C*P)) :
    ContinuousOn (longitudinal F) (Icc 0 S) ∧ ContinuousOn (transverse F) (Icc 0 S) ∧
    (∀ r ∈ Icc 0 S, ‖longitudinal F r‖ ≤ (coefficientCap Q : ℝ)) ∧
    (∀ r ∈ Icc 0 S, ‖transverse F r‖ ≤ (coefficientCap Q : ℝ)) ∧
    ContinuousOn (speed α (Q*P) T F.g) (Icc 0 S) ∧
    (∀ r ∈ Icc 0 S, ‖speed α (Q*P) T F.g r‖ ≤ ((1:ℝ≥0) : ℝ)) := by
  have ha' := zero_lt_one.trans ha
  have hq := zero_lt_one.trans_le hQ
  have hp := zero_lt_one.trans_le hD.scale
  have he : (coefficientCap Q : ℝ) = Q^3 := Real.coe_toNNReal _ (by positivity)
  have hsub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hS.2
  have hT := F.positive T (right_mem_Icc.mpr (hS.1.trans hS.2))
  refine ⟨strain_continuous F hS.2 hN,shear_continuous F hS.2 hN,?_,?_,?_,?_⟩
  · intro r hr
    rw [he,Real.norm_eq_abs]
    exact strain_bound hD hC (hB r (hsub hr)) (hsub hr)
  · intro r hr
    rw [he,Real.norm_eq_abs]
    have hm := hB r (hsub hr)
    have hh : |transverse F r| ≤ 4*(C*P) :=
      Stretch.shear_bound (N r) (F.unit _ (hsub hr)) hm.a hm.b hm.c hm.d
    linarith only [hh,mul_le_mul_of_nonneg_right hC hp.le,hD.height]
  · have hg : ContinuousOn F.g (Icc 0 S) :=
      (HasDerivWithinAt.continuousOn F.dg).mono hsub
    exact continuousOn_const.mul ((hg.div_const _).rpow_const fun _ _ => Or.inr ha'.le)
  intro r hr
  have hν := TimeChange.speed_pos α (mul_pos hq hp) hT (F.positive _ (hsub hr))
  rw [Real.norm_of_nonneg hν.le,NNReal.coe_one]
  exact (TimeChange.early_speed_of_le ha' hb hQ (StripTimes.exponent_mul ha').ge
    hf hD.height hcost hT (F.positive _ (hsub hr)) (F.positive _ hS)
    (hD.growth _ (hsub hr) _ ⟨hr.2,hS.2⟩) hjoin).trans
    ((Real.rpow_le_rpow_of_exponent_le hQ (show (-1001:ℝ) ≤ 0 by norm_num)).trans_eq
      (Real.rpow_zero _))

/-- Uniform numerical bounds only through first order in the exterior fields and
trace, and through second order in the background, regardless of the requested
regularity order m. -/
theorem frame_transport (ha : 1 < α) (hb : α < 2)
    (hD : TimeChange.Data T P c C τ l L Q F b)
    (hf : 0 < f) (hQ : 1 ≤ Q) (hcost : f*l^2 ≤ Q) (hS : S ∈ Icc 0 T)
    (hjoin : TimeChange.freq f T F.g S = Q ^ StripTimes.exponent α) (hC : 4*C ≤ Q)
    (hN : ContinuousOn N (Icc 0 T)) (hB : ∀ r ∈ Icc 0 T, Box (N r) (C*P))
    (hR : 1 ≤ R) (hd : 0 < d) (M : ℝ)
    (ho : Spatial S (m+1) O)
    (hK : ∀ r ∈ Icc 0 S, ∀ i, SupBound 1 1 (fun x => component i (O r x)) K)
    (hy : Spatial S (m+1) Y)
    (hJ : ∀ r ∈ Icc 0 S, ∀ i, SupBound 1 1 (fun x => component i (Y r x)) J)
    (ho' : ∀ r ∈ Icc 0 S, ∀ x, O r (-x) = -O r x)
    (hy' : ∀ r ∈ Icc 0 S, ∀ x, Y r (-x) = -Y r x)
    (hY : ∀ r ∈ Icc 0 S, ∀ x, 2*R < |x.1| → Y r x = 0)
    (hw : Spatial S (m+1+1) Wb)
    (hwT : Transport S (affine (longitudinal F) (transverse F) +
      background α d (speed α (Q*P) T F.g) Wb O) Wb)
    (hA : ∀ r ∈ Icc 0 S, SupBound 1 2 (Wb r) A)
    (hw₀ : ∀ x, Wb 0 x ∈ Icc 0 1)
    (hw₁ : ∀ r ∈ Icc 0 S, ∀ x, Wb r (-x) = Wb r x)
    (hw₂ : ∀ r ∈ Icc 0 S, ∀ x, 114/100 ≤ |x.2| → Wb r x = 0)
    (hg : ContDiff ℝ (m+1 : ℕ) g) (hG : SupBound 1 1 g G)
    (hg₀ : ∀ x, g x ∈ Icc 0 1) (hg₁ : ∀ x, g (-x) = g x)
    (hg₂ : ∀ x, 114/100 ≤ |x.2| → g x = 0)
    (hgS : ∀ x, 2*R < |x.1| → g x = Wb S x) :
    let χ := longitudinal F
    let β := transverse F
    let ν := speed α (Q*P) T F.g
    let κ := 2*coefficientCap Q + coefficientCap Q +
      (1 * responseConstant ha (4*A) + 2*K + 2*J)
    Bounds S κ 1 cutoffConstant (2*G) (cutoff R) (kc α d (εc α M))
      (earlyInput α d χ β ν Wb O Y g) ∧
    ∃ W : Path,
      let v := movingDrift α d M R (Q*P) F Wb O Y W
      let u := W-Wb
      let V := forcing Y ν (cutoff R) (kc α d (εc α M)) u
      Admissible S W ∧ W S = g ∧ (∀ r ∈ Icc 0 S, ∀ x, W r (-x) = W r x) ∧
      (∃ k, Drift S k v) ∧ Spatial S (m+1) v ∧ Spatial S (m+1) W ∧ Transport S v W ∧
      Spatial S m (rightHandSide v W) ∧ Difference S v V Wb u ∧ Spatial S (m+1) u ∧
      Spatial S m (source v V Wb u) ∧ CompactSlab S u := by
  obtain ⟨hχ,hβ,hH,hP,hν,hν'⟩ := frame_controls ha hb hD hf hQ hcost hS hjoin hC hN hB
  have h₁ : ∀ r ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (Wb r) x‖ ≤ ((4*A:ℝ≥0) : ℝ) := by
    intro r hr x
    rw [NNReal.coe_mul,NNReal.coe_ofNat]
    exact (first_bound (m := 1) (NNReal.coe_nonneg A) (hA _ hr) x).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (NNReal.coe_nonneg A))
  have h₂ : ∀ r ∈ Icc 0 S, ∀ x,
      ‖iteratedFDeriv ℝ 2 (Wb r) x‖ ≤ ((4*A:ℝ≥0) : ℝ) := by
    intro r hr x
    rw [NNReal.coe_mul,NNReal.coe_ofNat]
    exact second_bound (m := 0) (NNReal.coe_nonneg A) (hA _ hr)
      ((hw.of_le (show 2 ≤ m+1+1 by omega)).1 _ hr) x
  have hG' : ∀ x, ‖fderiv ℝ g x‖ ≤ ((2*G:ℝ≥0) : ℝ) := by
    intro x
    rw [NNReal.coe_mul,NNReal.coe_ofNat]
    exact first_bound (m := 0) (NNReal.coe_nonneg G) hG x
  have hk := vector_slope ho hK
  have hj := vector_slope hy hJ
  exact ⟨early_bounds ha hb hd hS.1 hR hχ hβ hH hP hν hν' ho hk hy hj hw hwT
      h₁ h₂ hw₀ hg hG' hg₀,
    early_transport ha hb hS.1 hR hd M hχ hβ hH hP hν hν' ho hk hy hj ho' hy' hY
      hw hwT h₁ h₂ hw₀ hw₁ hw₂ hg hG' hg₀ hg₁ hg₂ hgS⟩

end GsqgSingular.EarlyProfile
