/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceClock
public import GsqgSingular.LateAnalyticClock

@[expose] public section

/-!
# The transverse shear on the clock of the selected graph
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.TrialChoice.timed

open Scales FrameChain
open StripTimes (nextScale q epsilon)
open TimeChange (clock physical transverse)
open ClockContinuity (Coefficients ratio pull oldTime first)
open Propagator (extendLeft)
open LateIteration (clamp)

variable {α c₀ b f C : ℝ} {i : ℕ} {X : Type*} [TopologicalSpace X]
    {Y : X → Stage b} {a : X → ℝ}
    (h : timed α c₀ f C i Y a) (hL : 1 ≤ nextScale (L b i))
    (hr : c₀ ∈ Ioc (0:ℝ) 1) (hf : 0 < f)
    (hc : Coefficients α (q (L b i)*H b i) f (q (L b i))
      (fun x => (Y x).F) (fun x => (Y x).ref) a)

def physicalHat (α : ℝ) (i : ℕ) (Y : X → Stage b) (a : X → ℝ) (x : X) (s : ℝ) :=
  let t := physical (a x) (T b) ((Y x).speed α i) s
  transverse (Y x).F t / (Y x).speed α i t

omit [TopologicalSpace X] in
theorem extend_hat (x : X) :
    extendLeft (h.graph hL hr hf x).s (physicalHat α i Y a x) =
      ratio α (q (L b i)*H b i) (fun x => (Y x).F) a (fun x => transverse (Y x).F) x := by
  funext s
  unfold ratio pull oldTime ClockContinuity.inverse ClockContinuity.extend first
  rw [coeff_speed,max_comm]
  rfl

def shearHat (x : X) : C(Icc (h.graph hL hr hf x).s 0,ℝ) :=
  ⟨fun s => physicalHat α i Y a x s, by
    have he (s : Icc (h.graph hL hr hf x).s (0:ℝ)) :
        s.val ∈ Icc (-(q (L b i)^2)) (0:ℝ) :=
      ⟨(h.graph hL hr hf x).start.trans s.property.1,s.property.2⟩
    have hp := hc.Bhat.comp
      ((continuous_const (y := x)).prodMk (continuous_subtypeVal.subtype_mk he))
    refine hp.congr fun s => ?_
    change ratio α (q (L b i)*H b i) (fun y => (Y y).F) a
      (fun y => transverse (Y y).F) x s.val = _
    rw [← h.extend_hat hL hr hf x,extendLeft,max_eq_right s.property.1]
  ⟩

theorem hat_apply (x : X) (s : Icc (h.graph hL hr hf x).s (0:ℝ)) :
    h.shearHat hL hr hf hc x s = physicalHat α i Y a x s := rfl


theorem hat_tracked (p r : ℕ) :
    LateAnalytic.RealTracked (P' := fun x => (h.graph hL hr hf x).clock α p r)
      (Icc (-(q (L b i)^2)) 0) (h.shearHat hL hr hf hc) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine hc.Bhat.congr fun z => ?_
  change ratio α (q (L b i)*H b i) (fun y => (Y y).F) a
    (fun y => transverse (Y y).F) z.1 z.2.val =
      h.shearHat hL hr hf hc z.1
        (clamp (Icc (-(q (L b i)^2)) 0) ((h.graph hL hr hf z.1).clock α p r) z.2)
  rw [← h.extend_hat hL hr hf z.1,extendLeft]
  exact congrArg (physicalHat α i Y a z.1)
    (congrArg (max (h.graph hL hr hf z.1).s) (min_eq_right z.2.property.2).symm)

theorem hat_difference (x : X) :
    ‖(h.graph hL hr hf x).shearPath - h.shearHat hL hr hf hc x‖ ≤ epsilon (L b i) ^ 2 := by
  refine (ContinuousMap.norm_le _ (sq_nonneg _)).mpr fun s => ?_
  rw [sub_apply,Real.norm_eq_abs,abs_sub_comm]
  exact ((h x).control s s.property).1


theorem hat_exact (x : X) {t : ℝ} (ht : t ∈ Icc (a x) (T b)) :
    h.shearHat hL hr hf hc x
      ⟨clock (T b) ((Y x).speed α i) t,(h.at_physical hL hr hf x ht).1⟩ =
      transverse (Y x).F t / (Y x).speed α i t := by
  rw [hat_apply]
  change transverse (Y x).F (physical (a x) (T b) ((Y x).speed α i)
    (clock (T b) ((Y x).speed α i) t)) /
    (Y x).speed α i (physical (a x) (T b) ((Y x).speed α i)
      (clock (T b) ((Y x).speed α i) t)) = _
  rw [(h x).rescale.left ht]

theorem hat_scaled (x : X) {t : ℝ} (ht : t ∈ Icc (a x) (T b)) :
    transverse (Y x).F t = (Y x).speed α i t * h.shearHat hL hr hf hc x
      ⟨clock (T b) ((Y x).speed α i) t,(h.at_physical hL hr hf x ht).1⟩ := by
  rw [h.hat_exact hL hr hf hc x ht,mul_div_cancel₀ _ ((h x).rescale.pos _ ht).ne']

end GsqgSingular.TrialChoice.timed
