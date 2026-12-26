/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticFramed
public import GsqgSingular.YoungStripLateMoving

@[expose] public section

/-!
# Physical evaluation of both pulled exterior coefficients on the same frame
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.TrialChoice.admissibleTimes
open Scales FrameChain
open StripTimes (q)
open TimeChange (clock)
open MovingProfile (RowFamily Timed)
open EarlyEnergy (Parameters)
open PreparedYoung (spanBox rate lapse)
open YoungStrip.Late (embed)
open ClockContinuity (oldTime)

variable {a : Parameters} {b c C₀ τ : ℝ} {m i : ℕ}
    {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
    {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
    {F : RowFamily a b i X}
    (hb : admissibleTimes a c τ b)
    (hy : ∀ x, (Y x).admissible c a.H τ i) (hf : F.f ∈ Icc a.lo a.hi)
    (h : Timed a C₀ c τ b m i Y θ P F) (hr : a.c ≤ 1)
    (p r : ℕ) (x : X)

abbrev atTime {t : Icc 0 (T b)} (ht : t.val ∈ Icc (F.S x) (T b)) :
    ((hb.motion hy hf h hr x).clock a.α p r).Time :=
  ⟨clock (T b) ((Y x).speed a.α i) t.val,(hb.exact hy hf h hr x ht).1⟩

abbrev times :=
  embed ((hb.motion hy hf h hr x).clock a.α p r) (l := L b i) rfl


variable {t : Icc 0 (T b)} (ht : t.val ∈ Icc (F.S x) (T b))

theorem old_at :
    oldTime a.α (q (L b i)*H b i) (fun z => (Y z).F) F.S x
      (hb.times hy hf h hr p r x (hb.atTime hy hf h hr p r x ht)) = t.val := by
  have H₀ := (hb i).2 hy hf h
  have hx := (hb.exact hy hf h hr x ht).1
  exact (H₀.physical_on (hb i).1 ⟨a.decay,hr⟩ (a.positive.trans_le hf.1) x hx).trans
    ((H₀ x).rescale.left ht)

theorem sample_at {σ : X → spanBox (L b i) → Icc 0 (T b)}
    (hs : ∀ z s, (σ z s : ℝ) =
      oldTime a.α (q (L b i)*H b i) (fun z => (Y z).F) F.S z s) :
    σ x (hb.times hy hf h hr p r x (hb.atTime hy hf h hr p r x ht)) = t :=
  Subtype.ext ((hs x _).trans (hb.old_at hy hf h hr p r x ht))

theorem rate_at :
    rate a.α (q (L b i)*H b i) F.f (L b i) (fun z => (Y z).F) F.S x
      (hb.times hy hf h hr p r x (hb.atTime hy hf h hr p r x ht)) =
      TimeChange.freq F.f (T b) (Y x).F.g t := by
  rw [rate,ClockContinuity.pull,hb.old_at hy hf h hr p r x ht]
  rfl


theorem rate_pos_at :
    0 < rate a.α (q (L b i)*H b i) F.f (L b i) (fun z => (Y z).F) F.S x
      (hb.times hy hf h hr p r x (hb.atTime hy hf h hr p r x ht)) := by
  have hx := hb.exact hy hf h hr x ht
  rw [hb.rate_at hy hf h hr p r x ht,← hx.2.1]
  exact ((hb.motion hy hf h hr x).law.pos _ hx.1).1

theorem lapse_at :
    lapse a.α (q (L b i)*H b i) (L b i) (fun z => (Y z).F) F.S x
      (hb.times hy hf h hr p r x (hb.atTime hy hf h hr p r x ht)) =
      ((Y x).speed a.α i t)⁻¹ := by
  rw [lapse,ClockContinuity.pull,hb.old_at hy hf h hr p r x ht,coeff_speed]

theorem lapse_scaled :
    (Y x).speed a.α i t * lapse a.α (q (L b i)*H b i) (L b i) (fun z => (Y z).F) F.S x
      (hb.times hy hf h hr p r x (hb.atTime hy hf h hr p r x ht)) = 1 := by
  rw [hb.lapse_at hy hf h hr p r x ht,mul_inv_cancel₀ (((hb i).2 hy hf h x).rescale.pos _ ht).ne']

end GsqgSingular.TrialChoice.admissibleTimes
