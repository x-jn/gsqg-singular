/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceParametric
public import GsqgSingular.MovingProfileFrames

@[expose] public section

/-! # The physical clock and its two continuous coefficients for all trial points -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open Scales FrameChain
open StripTimes (nextScale q exponent)
open TimeChange (Late clock physical transverse)
open FirstScale (duration)
open LateGraph (Motion)
open MovingProfile (RowFamily Timed)
open EarlyEnergy (Parameters)

variable {a : Parameters} {b c C₀ τ : ℝ} {m i : ℕ}
  {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
  {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
  {F : RowFamily a b i X}

def admissibleTimes (a : Parameters) (c τ b : ℝ) : Prop :=
  ∀ (i : ℕ), 1 ≤ nextScale (L b i) ∧
    ∀ {X : Type} [TopologicalSpace X] {Y : X → Stage b}
      {θ : X → Path} {C₀ : ℝ} {m : ℕ}
      {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
      {F : RowFamily a b i X},
      (∀ x, (Y x).admissible c a.H τ i) →
      F.f ∈ Icc a.lo a.hi → Timed a C₀ c τ b m i Y θ P F →
        timed a.α a.c F.f a.H i Y F.S

theorem admissible_times (a : Parameters) (hc : 0 < c) (ht : 0 < τ) (ht' : τ ≤ 1) :
    ∀ᶠ b : ℝ in atTop, admissibleTimes a c τ b := by
  let d : WaveBounds := ⟨1,1,a.lo,a.hi,0⟩
  have hd : d.good := ⟨zero_lt_one,zero_lt_one,a.positive,a.window,le_rfl⟩
  filter_upwards [MovingProfile.stage_late hd a.lower a.upper hc a.strain ht ht' a.decay,
    eventually_all_L (PacketBudget.tendsto_next.eventually_ge_atTop 1)] with b hs hl
  intro i
  refine ⟨hl i,?_⟩
  intro X _ Y θ C₀ m P F hy hf h x
  exact (hs i _ (hy x) _ hf _ (h.1 x).2.2).2.2

variable (hb : admissibleTimes a c τ b)
  (hy : ∀ x, (Y x).admissible c a.H τ i) (hf : F.f ∈ Icc a.lo a.hi)
  (h : Timed a C₀ c τ b m i Y θ P F) (hr : a.c ≤ 1)

def admissibleTimes.motion : X → Motion (nextScale (L b i)) (clockPower a.α) :=
  ((hb i).2 hy hf h).graph (hb i).1 ⟨a.decay,hr⟩ (a.positive.trans_le hf.1)

theorem admissibleTimes.continuous :
    Continuous F.S ∧ Continuous (fun x => (hb.motion hy hf h hr x).s) ∧
    Motion.Parametric (hb.motion hy hf h hr) (-(q (L b i)^2)) :=
  ((hb i).2 hy hf h).parametric (hb i).1 ⟨a.decay,hr⟩ (a.positive.trans_le hf.1) h.2.2.1

theorem admissibleTimes.exact (x : X) {t : ℝ} (ht : t ∈ Icc (F.S x) (T b)) :
    let D := hb.motion hy hf h hr x
    let s := clock (T b) ((Y x).speed a.α i) t
    s ∈ Icc D.s 0 ∧ D.lam s = TimeChange.freq F.f (T b) (Y x).F.g t ∧
      D.B s = (Y x).ref t / (Y x).speed a.α i t :=
  ((hb i).2 hy hf h).at_physical (hb i).1 ⟨a.decay,hr⟩ (a.positive.trans_le hf.1) x ht

end GsqgSingular.TrialChoice
