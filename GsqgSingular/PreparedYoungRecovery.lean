/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungMode
public import GsqgSingular.PreparedYoungPhysical
public import GsqgSingular.PreparedOldInversion

@[expose] public section

/-!
# Periodization and exact single-copy recovery

Sampling uses the mesh h in physical coordinates. On a central slab
separated from all other translates, the Fourier sum is the original
physical potential, with the same positive J rotation as the equation.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped ContDiff ComplexConjugate

namespace GsqgSingular.PreparedYoung
open PreparedOld (sample phase)
open PeriodicYoung (domain)

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

variable {α d h R D y : ℝ} {f : Field}

theorem stream_smooth_real (ha : 1 < α) (hb : α < 2) (hd : 8 ≤ d)
    (hi : Integrable f) (hf : narrow f) (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) :
    ContDiff ℝ ∞ (stream α d f y) := by
  have he := funext (stream_real ha hb hd hf hy hy')
  rw [he]
  have hc : ContDiff ℝ ∞ (fun x : ℝ => potential α d f (x,y)) :=
    (potential_smooth α (by linarith : 1 ≤ d) hi).comp (contDiff_id.prodMk contDiff_const)
  exact Complex.ofRealCLM.contDiff.comp hc

theorem stream_support (α : ℝ) (hd : 0 < d) (hf : confined R f)
    (Y : ℂ) (hr : d+R ≤ 2*D) :
    Function.support (stream α d f Y) ⊆ Icc (-(2*D)) (2*D) := by
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (stream_zero α hd hf Y (hr.trans h.le)))

theorem mode_conj (ha : 1 < α) (hb : α < 2) (hd : 8 ≤ d)
    (hf : narrow f) (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) (h : ℝ) (n : ℤ) :
    conj (mode α d h f n y) = mode α d h f (-n) y := by
  have he : (fun x => conj (stream α d f y x)) = stream α d f y := by
    funext x
    rw [stream_real ha hb hd hf hy hy',Complex.conj_ofReal]
  rw [mode,PreparedOld.sample_conj,he]
  rfl

theorem stream_even (α d : ℝ) (hf : narrow f) (he : ∀ q, f (-q) = f q)
    (Y : ℂ) (x : ℝ) : stream α d f (-Y) x = stream α d f Y (-x) := by
  rw [stream,stream,← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [he]
  by_cases hq : f q = 0
  · simp [hq]
  have hs := hf q hq
  have hs' : |(-q).2| ≤ 1/32 := by simpa using hs
  rw [shot,shot,pin_eq hs',pin_eq hs,Prod.snd_neg,Prod.fst_neg,
    Complex.ofReal_neg,show -Y - -(q.2:ℂ) = -(Y - q.2) by abel,
    show -x - q.1 = -(x - -q.1) by abel]
  simp only [line,Pi.mul_apply,cut,mul_neg,PV.Convolution.taper_even,row,plane,
    Complex.ofReal_neg,neg_sq]

theorem mode_even (α d h : ℝ) (hf : narrow f) (he : ∀ q, f (-q) = f q)
    (Y : ℂ) (n : ℤ) : mode α d h f n (-Y) = mode α d h f (-n) Y := by
  rw [mode,mode,funext (stream_even α d hf he Y),PreparedOld.sample_flip]

theorem mode_periodization (ha : 1 < α) (hb : α < 2) (hd : 8 ≤ d)
    (hi : Integrable f) (hf : narrow f) (hs : confined R f)
    (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) (hh : 0 < h) (x : ℝ) :
    HasSum (fun n : ℤ => mode α d h f n y * phase h n x)
      (∑' n : ℤ, (potential α d f (x+n*(2*π/h), y) : ℂ)) := by
  have hc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (stream_support α (by linarith : 0 < d) hs y (D:=(d+R)/2) (by linarith))
  have hg := PreparedOld.sample_periodization hh (stream_smooth_real ha hb hd hi hf hy hy') hc x
  simp_rw [stream_real ha hb hd hf hy hy'] at hg
  exact hg

theorem mode_inversion (ha : 1 < α) (hb : α < 2) (hd : 8 ≤ d)
    (hi : Integrable f) (hf : narrow f) (hs : confined R f)
    (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) (hh : 0 < h)
    (hr : d+R ≤ 2*D) (hp : 4*D < 2*π/h) {x : ℝ} (hx : |x| ≤ 2*D) :
    HasSum (fun n : ℤ => mode α d h f n y * phase h n x)
      (potential α d f (x,y) : ℂ) := by
  rw [← stream_real ha hb hd hf hy hy']
  exact PreparedOld.sample_inversion hh (stream_smooth_real ha hb hd hi hf hy hy')
    (stream_support α (by linarith) hs _ hr) hp hx

end GsqgSingular.PreparedYoung
