module

public import GsqgSingular.PropagatorKernel

@[expose] public section

/-! # Operator modulus from the Fourier loss

The difference of two kernels has no singular diagonal part. The
monotonicity estimate for L in the spectral analysis gives the
uniform modulus | |k|^q − |l|^q | even at frequency zero.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter
open Band (G d L)

variable {q k l v H : ℝ} {f g : ℝ → ℂ}

private theorem G_diff_le (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ k) (hl : 0 ≤ l) (hv : 0 < v) :
    G q k v - G q l v ≤ |k^q-l^q| * L q 1 0 := by
  rw [G,G,ite_eq_right hv.ne',ite_eq_right hv.ne',sub_sub_sub_cancel_left]
  rcases le_total k l with hkl|hkl
  · exact (Band.L_diff_upper hq hk hkl hv.le).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (abs_sub_comm _ _))
        (Band.L_nonneg hq _ _))
  · exact (sub_nonpos.mpr (Band.L_mono hq hl hkl v)).trans
      (mul_nonneg (abs_nonneg _) (Band.L_nonneg hq _ _))

def greenModulus (q k l : ℝ) := |(|k|^q-|l|^q)| * L q 1 0

theorem greenModulus_nonneg (hq : q ∈ Ioo (0:ℝ) 1) (k l : ℝ) : 0 ≤ greenModulus q k l :=
  mul_nonneg (abs_nonneg _) (Band.L_nonneg hq _ _)

theorem greenModulus_tendsto (hq : q ∈ Ioo (0:ℝ) 1) (l : ℝ) :
    Tendsto (fun k => greenModulus q k l) (nhds l) (nhds 0) := by
  have hc : Continuous (fun k => greenModulus q k l) :=
    (((continuous_abs.rpow_const (fun _ => Or.inr hq.1.le)).sub continuous_const).abs).mul continuous_const
  simpa only [greenModulus,sub_self,abs_zero,zero_mul] using hc.tendsto l

theorem green_diff (hq : q ∈ Ioo (0:ℝ) 1) (k l : ℝ) (hv : 0 < v) :
    ‖G q |k| v - G q |l| v‖ ≤ greenModulus q k l := by
  rw [Real.norm_eq_abs,abs_sub_le_iff,greenModulus]
  refine ⟨G_diff_le hq (abs_nonneg k) (abs_nonneg l) hv,?_⟩
  rw [abs_sub_comm (|k|^q)]
  exact G_diff_le hq (abs_nonneg l) (abs_nonneg k) hv

private theorem side_diff (hq : q ∈ Ioo (0:ℝ) 1) (k l : ℝ)
    (hf : Continuous f) (hb : ∀ z, ‖f z‖ ≤ H) :
    ‖(∫ v in (0:ℝ)..3, G q |k| v • f v) - (∫ v in (0:ℝ)..3, G q |l| v • f v)‖ ≤
      greenModulus q k l * H * 3 := by
  have hi (z : ℝ) := green_smul_integrable hq |z| (by norm_num : (0:ℝ) ≤ 3) hf.continuousOn
  rw [← intervalIntegral.integral_sub (hi k) (hi l)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := greenModulus q k l * H) ?_).trans_eq (by norm_num)
  rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 3)]
  intro v hv
  rw [← sub_smul,norm_smul]
  exact mul_le_mul (green_diff hq _ _ hv.1) (hb _) (norm_nonneg _) (greenModulus_nonneg hq _ _)

theorem green_diff_bound (hq : q ∈ Ioo (0:ℝ) 1) (k l y : ℝ)
    (hf : Continuous f) (hb : ∀ z, ‖f z‖ ≤ H) :
    ‖green q |k| 3 f y - green q |l| 3 f y‖ ≤ 6 * greenModulus q k l * H := by
  rw [green,green,add_sub_add_comm]
  exact ((_root_.norm_add_le _ _).trans (add_le_add
    (side_diff hq k l (f := fun v => f (y-v)) (hf.comp (continuous_const.sub continuous_id))
      (fun _ => hb _))
    (side_diff hq k l (f := fun v => f (y+v)) (hf.comp (continuous_const.add continuous_id))
      (fun _ => hb _)))).trans_eq (by ring)

def greenMass (q : ℝ) := 2 * (d q / (1-q) * 3^(1-q))

theorem greenMass_nonneg (hq : q ∈ Ioo (0:ℝ) 1) : 0 ≤ greenMass q := by
  have hd := Band.d_pos hq
  have hb := sub_pos.mpr hq.2
  unfold greenMass
  positivity

theorem green_bound (hq : q ∈ Ioo (0:ℝ) 1) (k y : ℝ)
    (hf : Continuous f) (hb : ∀ z, ‖f z‖ ≤ H) : ‖green q k 3 f y‖ ≤ greenMass q * H := by
  rw [green,greenMass,mul_assoc,two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (green_near hq k (by norm_num : (0:ℝ) < 3) (f := fun v => f (y-v))
      (hf.comp (continuous_const.sub continuous_id)).continuousOn (fun _ _ => hb _)).2
    (green_near hq k (by norm_num : (0:ℝ) < 3) (f := fun v => f (y+v))
      (hf.comp (continuous_const.add continuous_id)).continuousOn (fun _ _ => hb _)).2)

end GsqgSingular.Propagator
