/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungConvolution
public import GsqgSingular.EarlyKernel
public import GsqgSingular.GraphLevelPrincipal

@[expose] public section

/-!
# Exact physical recovery on the two exterior bands

Subtract two exterior potentials to get a compact smooth extension.
The inner mask and all its derivatives vanish at the differences
between the band and the younger source. This gives an ordinary
convolution and the exact compensated velocity with its normalization.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology

namespace GsqgSingular.PreparedYoung
open PV (radius norm_le_radius)
open PV.Convolution (component direction correction green exteriorPotential)
open EarlyKernel (outer kdComp Kd)
open Synthesis (rotatedGradient)

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

variable {α d x y R : ℝ} {z q : Point} {f : Field}

def core : ℝ := 1/8

theorem core_pos : 0 < core := by norm_num [core]

def collar (α d : ℝ) : Field :=
  exteriorPotential α core (.id ℝ Point) - exteriorPotential α d (.id ℝ Point)

def probe (α d : ℝ) (i : Bool) : Field :=
  correction α 1 core (.id ℝ Point) i - correction α 1 d (.id ℝ Point) i

theorem collar_smooth (α : ℝ) (hd : 0 < d) : ContDiff ℝ ∞ (collar α d) :=
  (PV.Convolution.exteriorPotential_smooth α core_pos (O:=.id ℝ Point) (fun _ => rfl)).sub
    (PV.Convolution.exteriorPotential_smooth α hd (fun _ => rfl))

theorem probe_smooth (α : ℝ) (hd : 0 < d) (i : Bool) : ContDiff ℝ ∞ (probe α d i) :=
  (PV.Convolution.correction_smooth α 1 core_pos (O:=.id ℝ Point) (fun _ => rfl) i).sub
    (PV.Convolution.correction_smooth α 1 hd (fun _ => rfl) i)

theorem collar_eq (α d : ℝ) :
    collar α d = outer d * green α - outer core * green α := by
  unfold collar exteriorPotential outer
  abel

theorem collar_zero (α : ℝ) (hd : 1 ≤ d) (hz : d ≤ ‖z‖) : collar α d z = 0 := by
  have hh : core ≤ ‖z‖ := (show core ≤ 1 by norm_num [core]).trans (hd.trans hz)
  rw [collar_eq,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,
    EarlyKernel.outer_zero (zero_lt_one.trans_le hd) hz,EarlyKernel.outer_zero core_pos hh]
  ring

theorem collar_compact (α : ℝ) (hd : 1 ≤ d) : HasCompactSupport (collar α d) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 d)
    (fun _ hz => mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hz (collar_zero α hd h.le)))

theorem probe_gradient (ha : 1 < α) (hd : 0 < d) (i : Bool) :
    probe α d i = fun z => fderiv ℝ (collar α d) z (direction i) := by
  have he (a : ℝ) (hp : 0 < a) :=
    (PV.Convolution.exteriorPotential_smooth α hp (O:=.id ℝ Point)
      (fun _ => rfl)).differentiable (by simp)
  funext z
  rw [probe,Pi.sub_apply,PV.Convolution.correction_gradient ha core_pos (fun _ => rfl),
    PV.Convolution.correction_gradient ha hd (fun _ => rfl),collar,
    fderiv_sub (he core core_pos z) (he d hd z)]
  rfl

theorem probe_compact (ha : 1 < α) (hd : 1 ≤ d) (i : Bool) :
    HasCompactSupport (probe α d i) := by
  rw [probe_gradient ha (zero_lt_one.trans_le hd)]
  exact (collar_compact α hd).fderiv_apply _ _

theorem separated_delta (hz : 1/2 ≤ |z.2|) (hq : |q.2| ≤ 1/32) :
    2*core < radius (z-q) ∧ core ≤ ‖z-q‖ := by
  have h : 2 * core < |z.2-q.2| := by
    unfold core
    linarith only [hz,hq,abs_sub_abs_le_abs_sub z.2 q.2]
  have hu : 2 * core < ‖z-q‖ := h.trans_le
    (by simpa only [Real.norm_eq_abs,Prod.snd_sub] using norm_snd_le (z-q))
  exact ⟨hu.trans_le (norm_le_radius _),by linarith only [hu,core_pos]⟩

theorem collar_far (α d : ℝ) (hz : 1/2 ≤ |z.2|) (hq : |q.2| ≤ 1/32) :
    collar α d (z-q) = (outer d * green α) (z-q) := by
  rw [collar_eq,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,
    EarlyKernel.outer_zero core_pos (separated_delta hz hq).2,zero_mul,sub_zero]

theorem probe_far (α d : ℝ) (i : Bool) (hz : 1/2 ≤ |z.2|) (hq : |q.2| ≤ 1/32) :
    probe α d i (z-q) = kdComp α d i (z-q) := by
  have he := PV.Convolution.correction_eq_physical α core_pos
    (O:=.id ℝ Point) (fun _ => rfl) i (separated_delta hz hq).1
  rw [probe,Pi.sub_apply,he.eq_of_nhds,correction,Pi.sub_apply,
    PV.Convolution.physicalKernel,sub_sub_cancel]
  rfl

def potential (α d : ℝ) (f : Field) : Field := blend f (collar α d)

def velocity (α d : ℝ) (f : Field) := rotatedGradient (potential α d f)

theorem potential_smooth (α : ℝ) (hd : 1 ≤ d) (hi : Integrable f) :
    ContDiff ℝ ∞ (potential α d f) :=
  blend_smooth hi (collar_compact α hd) (collar_smooth α (zero_lt_one.trans_le hd))

theorem velocity_component (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) (i : Bool) :
    (fun z => component i (velocity α d f z)) = blend f (probe α d i) := by
  have hs := collar_compact α hd
  have hk := collar_smooth α (zero_lt_one.trans_le hd)
  funext z
  have ht : component i (velocity α d f z) =
      fderiv ℝ (potential α d f) z (direction i) := by
    cases i
    · rw [show direction false = -((0,1) : Point) by simp [direction], map_neg]
      rfl
    · rfl
  have hj := blend_input hi (hs.fderiv ℝ) (hk.continuous_fderiv (by simp)) z
  rw [ht,potential,(blend_deriv hi hs (hk.of_le (by simp)) z).fderiv,blend_def,
    ContinuousLinearMap.integral_apply hj,probe_gradient ha (zero_lt_one.trans_le hd),blend_def]
  rfl

theorem velocity_smooth (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) :
    ContDiff ℝ ∞ (velocity α d f) := by
  have hs (i : Bool) : ContDiff ℝ ∞ (fun z => component i (velocity α d f z)) := by
    rw [velocity_component ha hd hi i]
    exact blend_smooth hi (probe_compact ha hd i)
      (probe_smooth α (zero_lt_one.trans_le hd) i)
  exact (hs false).prodMk (hs true)

theorem potential_exact (α : ℝ) (hd : 1 ≤ d) (hi : Integrable f)
    (hf : narrow f) (hz : 1/2 ≤ |z.2|) :
    Integrable (fun q => f q * (outer d * green α) (z-q)) ∧
    potential α d f z = ∫ q, f q * (outer d * green α) (z-q) := by
  have he : (fun q => f q • collar α d (z-q)) =
      (fun q => f q * (outer d * green α) (z-q)) := by
    funext q
    by_cases hq : f q = 0
    · simp [hq]
    rw [collar_far α d hz (hf q hq),smul_eq_mul]
  rw [← he]
  exact ⟨blend_input hi (collar_compact α hd)
    (collar_smooth α (zero_lt_one.trans_le hd)).continuous z,rfl⟩

theorem density_exact (α d : ℝ) (hf : narrow f) (hz : 1/2 ≤ |z.2|) (i : Bool)
    (w : Point) :
    kdComp α d i w * (f (z-w) - f z) = f (z-w) • probe α d i w := by
  have hz' : f z = 0 := by
    by_contra h
    linarith only [hf z h,hz]
  rw [hz',sub_zero,smul_eq_mul]
  by_cases hq : f (z-w) = 0
  · simp [hq]
  have he := probe_far α d i hz (hf (z-w) hq)
  rw [sub_sub_cancel] at he
  rw [he,mul_comm]

theorem velocity_exact (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f)
    (hf : narrow f) (hz : 1/2 ≤ |z.2|) :
    (∀ i, Integrable (fun w => kdComp α d i w * (f (z-w) - f z))) ∧
    velocity α d f z = Kd α d f z := by
  have he (i : Bool) : component i (velocity α d f z) = component i (Kd α d f z) := by
    rw [EarlyKernel.Kd_component,congrFun (velocity_component ha hd hi i) z,
      blend_swap,PV.Convolution.action]
    exact (integral_congr_ae (Eventually.of_forall (density_exact α d hf hz i))).symm
  refine ⟨fun i => ?_,Prod.ext (he false) (he true)⟩
  have h := blend_input hi (probe_compact ha hd i)
    (probe_smooth α (zero_lt_one.trans_le hd) i).continuous z
  have hw := ((volume : Measure Point).measurePreserving_sub_left z).integrable_comp_of_integrable h
  refine hw.congr (Eventually.of_forall fun w => ?_)
  change f (z-w) • probe α d i (z-(z-w)) = _
  rw [sub_sub_cancel]
  exact (density_exact α d hf hz i w).symm

theorem potential_zero (α : ℝ) (hd : 1 ≤ d) (hf : confined R f) (hz : d + R ≤ |z.1|) :
    potential α d f z = 0 := by
  rw [potential,blend_def]
  apply integral_eq_zero_of_ae
  filter_upwards with q
  by_cases hq : f q = 0
  · simp [hq]
  have hh : d ≤ |z.1-q.1| := by linarith only [hz,hf q hq,abs_sub_abs_le_abs_sub z.1 q.1]
  have hu : d ≤ ‖z-q‖ := hh.trans
    (by simpa only [Real.norm_eq_abs,Prod.fst_sub] using norm_fst_le (z-q))
  rw [collar_zero α hd hu,smul_zero,Pi.zero_apply]

theorem velocity_zero (α : ℝ) (hd : 1 ≤ d) (hf : confined R f) (hz : d + R < |z.1|) :
    velocity α d f z = 0 := by
  have he : potential α d f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_fst.abs.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    exact potential_zero α hd hf hw.le
  rw [velocity,rotatedGradient,he.fderiv_eq]
  simp

theorem collar_real (ha : 1 < α) (hb : α < 2) (hd : 8 ≤ d)
    (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) (hq : |q.2| ≤ 1/32) (x : ℝ) :
    shot α d y x q = (collar α d ((x,y)-q) : ℂ) := by
  have hv : |y - q.2| ≤ 4 := by linarith only [hy',hq,abs_sub y q.2]
  have ht : PV.Convolution.taper (d⁻¹*(y-q.2)) = 1 := by
    apply PV.Convolution.taper_one
    have hp : 0 < d := by linarith
    rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos hp,inv_mul_le_iff₀ hp]
    linarith
  rw [shot,pin_eq hq,← Complex.ofReal_sub,line,Pi.mul_apply,row_real,cut,
    collar_far α d (z:=(x,y)) hy hq,Pi.mul_apply,
    GraphLevel.Principal.green_eq_potential ha hb]
  change _ = (↑(PV.Convolution.taper (d⁻¹*(x-q.1)) *
    PV.Convolution.taper (d⁻¹*(y-q.2)) *
    GraphKernel.potential α (GraphKernel.greenConstant α) (x-q.1) (y-q.2)) : ℂ)
  rw [ht,mul_one,Complex.ofReal_mul]

theorem stream_real (ha : 1 < α) (hb : α < 2) (hd : 8 ≤ d)
    (hf : narrow f) (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) (x : ℝ) :
    stream α d f y x = (potential α d f (x,y) : ℂ) := by
  rw [stream,potential,blend_def,← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  by_cases hq : f q = 0
  · simp [hq]
  dsimp only
  rw [collar_real ha hb hd hy hy' (hf q hq),smul_eq_mul,Complex.ofReal_mul]

theorem collar_even (α d : ℝ) (z : Point) : collar α d (-z) = collar α d z := by
  rw [collar_eq]
  simp only [Pi.sub_apply,Pi.mul_apply,EarlyKernel.outer_even,PV.Convolution.green_eq,
    PV.radius_neg]

theorem potential_even (α d : ℝ) (hf : ∀ q, f (-q) = f q) (z : Point) :
    potential α d f (-z) = potential α d f z := by
  rw [potential,blend_def,blend_def,← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [show -z - -q = -(z-q) by abel,hf,collar_even]

end GsqgSingular.PreparedYoung
