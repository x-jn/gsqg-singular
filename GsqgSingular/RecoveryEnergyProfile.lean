/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyMotion

@[expose] public section

/-!
# The vertical drift of the packet from a scalar departure bound

The horizontal shear cancels by the square potential identity. In the
inner slab, the remaining translated scalar differences are supported
away from the singularity. No derivative of their difference is used.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

namespace Geometry
open PV PV.Convolution

variable {α b c C c' C' first S a A d : ℝ} {i n : ℕ} {x : Point}
  {f g K : Field} {Ω : ℕ → Window} {z : Trials Ω α b first c C}
  {y : ℕ → Stage b} {W : Path}

theorem kernelMass_nonneg (hα : 1 < α) : 0 ≤ kernelMass α := by
  have h := (Classical.choose_spec PV.Convolution.square_deriv).1
  unfold kernelMass GlobalEnergy.Cut.shape
  have := zero_lt_one.trans hα
  have := sub_pos.mpr hα
  positivity

theorem flat_component (hd : 0 < d) (hK : Bound K 1 C)
    (h₀ : ∀ z, 2*d < radius z → K z = 0)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hflat : ∀ p : Point, |p.2| ≤ 17/20 → f p = g p)
    (hA : 0 ≤ A) (h : ∀ p, |a| * |f p - g p| ≤ A)
    (hx : |x.2| < 13/20) :
    |a| * |action K f x - action K g x| ≤ 5*C*A := by
  have hi {q : Field} (hq : ContDiff ℝ 1 q) :=
    compact_action_integrable zero_lt_one hK (by positivity : 0 < 2*d) h₀ hq x
  have hbound (v : Point) : |a| * |f (x-v) - g (x-v)| ≤ 5*A * modulus 1 v := by
    by_cases hv : radius v ≤ 1/5
    · have hp : |(x-v).2| ≤ 17/20 := by
        refine (abs_sub x.2 v.2).trans ?_
        have h' : |v.2| ≤ 1/5 := by
          rw [← Real.norm_eq_abs]
          exact (norm_snd_le v).trans ((norm_le_radius v).trans hv)
        linarith
      rw [hflat _ hp,sub_self,abs_zero,mul_zero]
      exact mul_nonneg (by positivity)
        (le_min (div_nonneg (radius_nonneg _) zero_le_one) zero_le_one)
    · have hm : (1:ℝ)/5 ≤ modulus 1 v := by
        rw [modulus,div_one]
        exact le_min (le_of_not_ge hv) (by norm_num)
      exact (h _).trans ((show A = 5*A * (1/5) by ring).le.trans
        (mul_le_mul_of_nonneg_left hm (by positivity)))
  rw [action,action,← integral_sub (hi hf) (hi hg),← abs_mul,← integral_const_mul,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hK.integrable.const_mul (5*A))
    (Eventually.of_forall fun v => ?_)).trans ?_
  · rw [hflat x (by linarith),← mul_sub,sub_sub_sub_cancel_right,Real.norm_eq_abs,
      abs_mul,abs_mul]
    unfold PV.Convolution.envelope
    convert mul_le_mul_of_nonneg_left (hbound v) (abs_nonneg (K v)) using 1 <;> ring
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hK.mass (by positivity : 0 ≤ 5*A)).trans_eq (by ring)

theorem flat_speed (hα : 1 < α) (hu : α < 2) (hf : ContDiff ℝ 1 f)
    (hval : ∀ p, f p ∈ Icc 0 1)
    (hflat : ∀ p : Point, |p.2| ≤ 17/20 → f p = 1) (hx : |x.2| < 13/20) :
    ‖packetVelocity α b i f x‖ ≤ 5 * kernelMass α := by
  have h := localCut_pos α b i
  have item (k : Bool) := square_bound hα hu h
    (O := ContinuousLinearMap.id ℝ Point) (fun _ => rfl) k
  have hh (k : Bool) := flat_component (a := 1) (A := 1) h (item k).1 (item k).2 hf
    (g := fun _ => 1) contDiff_const hflat zero_le_one (by
      intro p
      rw [abs_one,one_mul,abs_le]
      constructor <;> linarith [(hval p).1,(hval p).2]) hx
  have hg (k : Bool) : action (scaled α 1 (mask (localCut α b i)
      (ContinuousLinearMap.id ℝ Point)) k) (fun _ => 1) x = 0 := by simp [action]
  simp only [hg, sub_zero, abs_one, one_mul, mul_one] at hh
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  exact ⟨hh false,hh true⟩

theorem vertical_speed (hα : 1 < α) (hu : α < 2)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hbase : ∀ p, fderiv ℝ g p (1,0) = 0)
    (hflat : ∀ p : Point, |p.2| ≤ 17/20 → f p = g p)
    (hA : 0 ≤ A) (h : ∀ p, |a| * |f p - g p| ≤ A)
    (hx : |x.2| < 13/20) :
    |a| * |(packetVelocity α b i f x).2| ≤ 5 * kernelMass α * A := by
  have hd := localCut_pos α b i
  let O := ContinuousLinearMap.id ℝ Point
  have ho : ∀ z, radius (O z) = radius z := fun _ => rfl
  have h₀ := square_integral hα hu zero_lt_one hd ho hg true x
  simp only [Bool.not_true,GlobalEnergy.axis,hbase,mul_zero,integral_zero] at h₀
  have hk := square_bound hα hu hd ho true
  have hh := flat_component hd hk.1 hk.2 hf hg hflat hA h hx
  rw [h₀,sub_zero] at hh
  exact hh


theorem motion_of_departure (hα : 1 < α) (hu : α < 2) (hb : 1 ≤ b)
    (hK : 20*kernelMass α ≤ b) (hS : S ≤ T b)
    (hf : 0 < first) (hg : Growth b c' C' n (lengths y)) (ha : Matched n z y)
    (hi : i+1 ≤ n)
    (hinit : ∀ x : Point, |x.1| < localZone α b i → |x.2| < 14/25 →
      (Schauder.profile z (i+1)).val (w b i • x) = 1)
    (hr : ∀ t ∈ Icc 0 S, ContDiff ℝ (4:ℕ) (W t))
    (hb₀ : ContDiff ℝ 1 g) (hb₁ : ∀ p, fderiv ℝ g p (1,0) = 0)
    (hb₂ : ∀ p : Point, |p.2| ≤ 17/20 → g p = 1)
    {v : ℝ → ℝ} (hv : OldFlow.Budget v 0 S)
    (hvv : 5 * kernelMass α * (∫ s in (0:ℝ)..S, v s) ≤ 1/200)
    (h : ∀ᵐ t, t ∈ Ioo 0 S →
      (∀ p, W t p ∈ Icc 0 1) ∧ (∀ p : Point, |p.2| ≤ 17/20 → W t p = 1) ∧
      (∀ p, |localRate α y i t (Schauder.amplitude z (i+1))| * |W t p - g p| ≤ v t)) :
    Motion z y i W S := by
  have h₀ := kernelMass_nonneg hα
  have h₁ : 0 ≤ 5 * kernelMass α := by positivity
  refine ⟨hinit,hr,fun t => 5 * kernelMass α * v t,
    ⟨hv.integrable.const_mul _,fun t ht => mul_nonneg h₁ (hv.nonneg t ht)⟩,?_,?_⟩
  · rw [intervalIntegral.integral_const_mul]
    exact hvv
  · filter_upwards [h] with t ht ht' x _ hx
    obtain ⟨hw,hflat,hdiff⟩ := ht ht'
    have htime := Ioo_subset_Icc_self ht'
    have htime' := Icc_subset_Icc_right hS htime
    have h₃ : ContDiff ℝ 1 (W t) := (hr _ htime).of_le (by norm_num)
    have hrate : |localRate α y i t (Schauder.amplitude z (i+1))| ≤ 4 * H b (i+1) := by
      have hpos := (y i).F.δ_pos (w_pos b i) htime'
      rw [localRate,GlobalEnergy.factor,abs_of_pos (mul_pos (amplitude_pos hf z (i+1))
        (Real.rpow_pos_of_pos hpos _))]
      exact factor_bound hα hu hf hg ha hi htime'
    rw [packetDrift,Pi.smul_apply,norm_smul,Real.norm_eq_abs,Prod.smul_snd,smul_eq_mul,abs_mul]
    refine ⟨?_,vertical_speed hα hu h₃ hb₀ hb₁
      (fun p hp => (hflat p hp).trans (hb₂ p hp).symm) (hv.nonneg t htime) hdiff hx⟩
    refine (mul_le_mul hrate (flat_speed hα hu h₃ hw hflat hx)
      (norm_nonneg _) (mul_nonneg (by norm_num) (H_pos _ _).le)).trans ?_
    exact le_trans (by exact le_of_eq (by ring)) (shear_cost hb hK i)

end Geometry
end GsqgSingular.RecoveryEnergy

