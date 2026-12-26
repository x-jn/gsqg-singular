/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileSpeed
public import GsqgSingular.EarlyProfileRadii
public import GsqgSingular.TimeChange
public import GsqgSingular.FirstStretch

@[expose] public section

/-!
# Displacement in the actual moving frame

The time is the original physical time on a terminal subinterval of
the early stage. The prescribed rate and frequency come from one and
the same stretching frame. The C¹ hypotheses on the perturbation consist
only of the two first derivatives on this subinterval.
-/

noncomputable section
open Set Filter
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile

open EarlyKernel (kc εc cost cost_pos)
open GlobalEnergy (step)
open MovingFrame (Mat Frame)
open TimeChange (transverse longitudinal freq speed)
open FirstStretch (Box)
open StripTimes (exponent nextScale q)
open PacketBudget (mass radius)

variable {T P c C τ l L Q α f d U M R A G S t : ℝ} {N : ℝ → Mat} {F : Frame T N}
  {b : ℝ → ℝ} {W Wb : Path} {O Y : Velocity} {n : ℕ} {K : ℝ≥0}

def speedConstant (α A G : ℝ) := cost α * (2*A) + G + G + cost α * 2

theorem small_speed {ν o y : ℝ}
    (ha : 1 < α) (hQ : 1 ≤ Q) (hA : 1 ≤ A)
    (hlarge : 100*speedConstant α A G ≤ Q)
    (hν : 0 ≤ ν) (hν' : ν ≤ Q ^ (-1001:ℝ))
    (ho : o ≤ G * Q ^ (-2:ℝ)) (hy : y ≤ G * Q ^ (-2:ℝ)) :
    speedCost α ν A 1 o y ≤ 1/(100*Q) := by
  have hp := zero_lt_one.trans_le hQ
  have hA' := zero_lt_one.trans_le hA
  have hc := cost_pos ha
  have hn : ν ≤ Q ^ (-2:ℝ) :=
    hν'.trans (Real.rpow_le_rpow_of_exponent_le hQ (by norm_num))
  rw [speedCost, Real.norm_of_nonneg hν]
  have hs := mul_le_mul_of_nonneg_right hn (show 0 ≤ cost α * (2*A) by positivity)
  have hs' := mul_le_mul_of_nonneg_right hn (show 0 ≤ cost α * 2 by positivity)
  refine le_trans (b := speedConstant α A G * Q ^ (-2:ℝ)) ?_ ?_
  · unfold speedConstant
    linarith only [hs,hs',ho,hy]
  · rw [Real.rpow_neg hp.le, Real.rpow_two]
    field_simp; linarith only [hlarge]

theorem frame_shear (hD : TimeChange.Data T P c C τ l L Q F b) (hQ : 4 ≤ Q)
    (hC : 4*C ≤ Q) (hB : ∀ r ∈ Icc 0 T, Box (N r) (C*P)) (ht : t ∈ Icc 0 T) :
    1/(100*Q) + |transverse F t| * (115/100) ≤ Q^4 := by
  have hp := zero_lt_one.trans_le hD.scale
  have hq : 0 < Q := by linarith
  have hm := hB t ht
  have hb : |transverse F t| ≤ 4*(C*P) :=
    Stretch.shear_bound (N t) (F.unit _ ht) hm.a hm.b hm.c hm.d
  have h₁ : |transverse F t| ≤ Q^3 := by
    linarith only [hb,mul_le_mul_of_nonneg_right hC hp.le,hD.height]
  have h₂ : 1/(100*Q) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h₃ : 1 ≤ Q^3 := one_le_pow₀ (by linarith)
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hQ
    (show 0 ≤ Q^3 by positivity)]

theorem frame_departure (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hD : TimeChange.Data T P c C τ l L Q F b)
    (hf : 0 < f) (hQ : 1 ≤ Q) (hcost : f*l^2 ≤ Q) (hS : S ∈ Icc 0 T)
    (hjoin : TimeChange.freq f T F.g S = Q ^ StripTimes.exponent α)
    (hA : 1 ≤ A) (hlarge : 100*speedConstant α A G ≤ Q)
    (ht : t ∈ Icc 0 S)
    (hw : Admissible S Wb) (hw' : Spatial S (n+1) Wb)
    (hu : Admissible S W) (hu' : Spatial S (n+1) (W-Wb))
    (hw₁ : ∀ i y, |step 1 i (Wb t) y| ≤ A)
    (hu₁ : ∀ i y, |step 1 i ((W-Wb) t) y| ≤ 1)
    (ho : ∀ x, ‖O t x‖ ≤ G * Q ^ (-2:ℝ))
    (hy : ∀ x, ‖Y t x‖ ≤ G * Q ^ (-2:ℝ))
    (M R : ℝ) (x : Point) :
    ‖driftEarly α d M R (longitudinal F) (transverse F) (speed α (Q*P) T F.g)
        Wb O Y W t x - affine (longitudinal F) (transverse F) t x‖ ≤ 1/(100*Q) := by
  have ha' := zero_lt_one.trans ha
  have hp := zero_lt_one.trans_le hD.scale
  have hq := zero_lt_one.trans_le hQ
  have ht' := (Icc_subset_Icc_right hS.2) ht
  have hT := F.positive T (right_mem_Icc.mpr (hS.1.trans hS.2))
  have hν := TimeChange.speed_pos α (mul_pos hq hp) hT (F.positive _ ht')
  have hν' := TimeChange.early_speed_of_le ha' hb hQ
    (StripTimes.exponent_mul ha').ge hf hD.height hcost hT
    (F.positive _ ht') (F.positive _ hS) (hD.growth t ht' S ⟨ht.2,hS.2⟩) hjoin
  refine le_trans ?_ (small_speed ha hQ hA hlarge hν.le hν' (ho x) (hy x))
  refine departure ha hb hd (zero_le_one.trans hA) zero_le_one _ _ _ _ _ M R x
    ((hw'.1 t ht).of_le (by simp)) ((hu'.1 t ht).of_le (by simp)) ?_
    (fun i y _ => hw₁ i y) ?_ (fun i y _ => hu₁ i y)
  · intro y _
    rw [abs_of_nonneg (hw.range t ht y).1]
    exact (hw.range t ht y).2.trans hA
  · intro y _
    rw [← Real.norm_eq_abs]
    exact hu.diff_le hw ht y

theorem frame_frequency (hD : TimeChange.Data T P c C τ l L Q F b)
    (hf : 0 < f) (hS : S ∈ Icc 0 T) :
    (∀ s ∈ Icc 0 S, 0 < TimeChange.freq f T F.g s) ∧
    (∀ s ∈ Icc 0 S, HasDerivWithinAt (TimeChange.freq f T F.g)
      (-(2*longitudinal F s) * TimeChange.freq f T F.g s) (Icc 0 S) s) ∧
    (∀ s ∈ Icc 0 S, ∀ r ∈ Icc s S, TimeChange.freq f T F.g r ≤ TimeChange.freq f T F.g s * l^2) := by
  have hsub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hS.2
  have hT := F.positive T (right_mem_Icc.mpr (hS.1.trans hS.2))
  refine ⟨fun s hs => TimeChange.freq_pos hf hT (F.positive _ (hsub hs)), ?_, ?_⟩
  · intro s hs
    rw [← neg_mul]
    exact (TimeChange.freq_derivative (χ := longitudinal F) f T
      (F.positive _ (hsub hs)) (F.dg s (hsub hs))).mono hsub
  intro s hs r hr
  rw [mul_comm]
  have hr' : r ∈ Icc s T := (Icc_subset_Icc_right hS.2) hr
  exact TimeChange.freq_compare hf hT (F.positive _ (hsub hs))
    (F.positive r ⟨hs.1.trans hr.1,hr'.2⟩) (hD.growth s (hsub hs) r hr')

def movingDrift (α d M R H : ℝ) (F : Frame T N) (Wb : Path) (O Y : Velocity)
    (W : Path) : Velocity :=
  driftEarly α d M R (longitudinal F) (transverse F) (speed α H T F.g) Wb O Y W

/-- This is the estimate needed at each interior time of the backward
energy bootstrap. It uses the C¹ bound only at later times. -/
theorem frame_slab (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hD : TimeChange.Data T P c C τ l L Q F b)
    (hf : 0 < f) (hQ : 4 ≤ Q) (hcost : f*l^2 ≤ Q) (hS : S ∈ Icc 0 T)
    (hjoin : TimeChange.freq f T F.g S = Q ^ StripTimes.exponent α) (htime : S ≤ Q)
    (hA : 1 ≤ A) (hlarge : 100*speedConstant α A G ≤ Q)
    (hC : 4*C ≤ Q) (hB : ∀ r ∈ Icc 0 T, Box (N r) (C*P))
    (ht : t ∈ Icc 0 S)
    (hw : Admissible S Wb) (hw' : Spatial S (n+1) Wb)
    (hW : Admissible S W) (hW' : Spatial S (n+1) W)
    (hw₁ : ∀ s ∈ Icc t S, ∀ i y, |step 1 i (Wb s) y| ≤ A)
    (hu₁ : ∀ s ∈ Icc t S, ∀ i y, |step 1 i ((W-Wb) s) y| ≤ 1)
    (ho : ∀ s ∈ Icc t S, ∀ x, ‖O s x‖ ≤ G * Q ^ (-2:ℝ))
    (hy : ∀ s ∈ Icc t S, ∀ x, ‖Y s x‖ ≤ G * Q ^ (-2:ℝ))
    (hg1 : ∀ x, |x.2| ≤ 86/100 → W S x = 1)
    (hg0 : ∀ x, 114/100 ≤ |x.2| → W S x = 0)
    (hm : ∀ s ∈ Icc t S, Margins (Wb s))
    (hv : Drift S K (movingDrift α d M R (Q*P) F Wb O Y W))
    (h : Transport S (movingDrift α d M R (Q*P) F Wb O Y W) W) :
    ∀ s ∈ Icc t S, Margins (W s) ∧
      ∀ x ∈ tsupport ((W-Wb) s),
        |(movingDrift α d M R (Q*P) F Wb O Y W s x).1 - 2*longitudinal F s*x.1| ≤ Q^4 := by
  have hq : 1 ≤ Q := by linarith
  have hq' := zero_lt_one.trans_le hq
  have he : 1/(100*Q)*S ≤ 1/100 := by field_simp; linarith
  refine h.slab_speed hW' hv ht (by positivity) he hg1 hg0 hm (b := transverse F) ?_ ?_
  · intro s hs
    exact frame_departure ha hb hd hD hf hq hcost hS hjoin hA hlarge
      (Icc_subset_Icc_left ht.1 hs) hw hw' hW (hW'.sub hw')
      (hw₁ s hs) (hu₁ s hs) (ho s hs) (hy s hs) M R
  intro s hs
  exact frame_shear hD hQ hC hB ⟨ht.1.trans hs.1,hs.2.trans hS.2⟩

end GsqgSingular.EarlyProfile
