/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileStage
public import GsqgSingular.PreparedOldStage
public import GsqgSingular.LateGraphMotion

@[expose] public section

/-! # One family of clocks for the physical stage and the selected graph -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open Scales FrameChain
open StripTimes (nextScale q exponent)
open TimeChange (Late clock physical transverse)
open FirstScale (duration)
open Propagator (extendLeft)
open LateGraph (Motion)
open ClockContinuity (Coefficients pull ratio lam vel first oldTime)
open OldFlow (Crossing)

variable {α c₀ b f C : ℝ} {i : ℕ} {X : Type*} [TopologicalSpace X]
  {Y : X → Stage b} {a : X → ℝ}

def clockPower (α : ℝ) := 2 * exponent α + 3

def timed (α c₀ f C : ℝ) (i : ℕ) (Y : X → Stage b) (a : X → ℝ) : Prop :=
  ∀ x, Late (a x) (T b) α C (L b i) (q (L b i)) (duration c₀ f (nextScale (L b i)))
    f (Y x).F.g (Y x).ref (transverse (Y x).F) ((Y x).speed α i)

omit [TopologicalSpace X] in
theorem coeff_speed (α : ℝ) (i : ℕ) (Y : X → Stage b) :
    vel α (q (L b i)*H b i) (fun x => (Y x).F) = fun x => (Y x).speed α i := by
  rw [PacketBudget.q_scales,← H_succ]
  rfl

variable (h : timed α c₀ f C i Y a) (hL : 1 ≤ nextScale (L b i))
  (hr : c₀ ∈ Ioc (0:ℝ) 1) (hf : 0 < f)

def timed.graph (x : X) : Motion (nextScale (L b i)) (clockPower α) where
  s := clock (T b) ((Y x).speed α i) (a x)
  c₀ := c₀
  f := f
  lam := TimeChange.freq f (T b) (Y x).F.g ∘ physical (a x) (T b) ((Y x).speed α i)
  B := (fun t => (Y x).ref t / (Y x).speed α i t) ∘ physical (a x) (T b) ((Y x).speed α i)
  large := hL
  rate := hr
  freq := hf
  law := (h x).coefficients

omit [TopologicalSpace X] in
theorem timed.scale (x : X) :
    extendLeft (h.graph hL hr hf x).s (h.graph hL hr hf x).lam =
      pull α (q (L b i)*H b i) (fun x => (Y x).F) a
        (lam f (fun x => (Y x).F)) x := by
  funext t
  unfold pull oldTime ClockContinuity.inverse ClockContinuity.extend first
  rw [coeff_speed,max_comm]
  rfl

omit [TopologicalSpace X] in
theorem timed.shear (x : X) :
    extendLeft (h.graph hL hr hf x).s (h.graph hL hr hf x).B =
      ratio α (q (L b i)*H b i) (fun x => (Y x).F) a (fun x => (Y x).ref) x := by
  funext t
  unfold ratio pull oldTime ClockContinuity.inverse ClockContinuity.extend first
  rw [coeff_speed,max_comm]
  rfl

omit [TopologicalSpace X] in
theorem timed.physical_on (x : X) {s : ℝ} (hs : s ∈ Icc (h.graph hL hr hf x).s 0) :
    oldTime α (q (L b i)*H b i) (fun x => (Y x).F) a x s =
    physical (a x) (T b) ((Y x).speed α i) s := by
  unfold oldTime ClockContinuity.inverse ClockContinuity.extend first
  rw [coeff_speed,max_eq_left (show clock (T b) ((Y x).speed α i) (a x) ≤ s from hs.1)]

omit [TopologicalSpace X] in
theorem timed.at_physical (x : X) {t : ℝ} (ht : t ∈ Icc (a x) (T b)) :
    let D := h.graph hL hr hf x
    let s := clock (T b) ((Y x).speed α i) t
    s ∈ Icc D.s 0 ∧ D.lam s = TimeChange.freq f (T b) (Y x).F.g t ∧
      D.B s = (Y x).ref t / (Y x).speed α i t := by
  intro D s
  have hh := (h x).rescale
  refine ⟨?_,?_,?_⟩
  · change clock (T b) ((Y x).speed α i) t ∈ TimeChange.span (a x) (T b) ((Y x).speed α i)
    rw [← hh.onto]
    exact mem_image_of_mem _ ht
  · change TimeChange.freq f (T b) (Y x).F.g (physical (a x) (T b) ((Y x).speed α i) s) = _
    rw [show s = clock (T b) ((Y x).speed α i) t by rfl,hh.left ht]
  · change (fun t => (Y x).ref t / (Y x).speed α i t)
      (physical (a x) (T b) ((Y x).speed α i) s) = _
    rw [show s = clock (T b) ((Y x).speed α i) t by rfl,hh.left ht]

variable {c τ : ℝ} {d : WaveBounds}

omit [TopologicalSpace X] in
theorem eventually_timed (hd : d.good) (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (ht : 0 < τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) :
    ∀ᶠ b : ℝ in atTop, ∀ i, 1 ≤ nextScale (L b i) ∧
      ∀ (Y : X → Stage b), (∀ x, (Y x).admissible c C τ i) →
      ∀ f ∈ Icc d.lo d.hi, ∀ a : X → ℝ, (∀ x, Crossing α τ f i (Y x) (a x)) →
        timed α c₀ f C i Y a := by
  filter_upwards [MovingProfile.stage_late hd ha hu hc hC ht ht' h₀,
    eventually_all_L (PacketBudget.tendsto_next.eventually_ge_atTop 1)] with b hs hl
  exact fun i => ⟨hl i,fun Y hy f hf a h x => (hs i _ (hy x) f hf _ (h x)).2.2⟩

end GsqgSingular.TrialChoice
