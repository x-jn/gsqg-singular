/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldLatePrice
public import GsqgSingular.PreparedOldLateTracker

@[expose] public section

/-!
# A family of old forcing operators for any continuous set of clocks

The trial parameter need not lie in a metrizable or compact space.
Only the time interval is compact. The old data are sampled
before restricting the time interval for each moving problem.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

open Real Set Filter
open scoped ENNReal Topology ContDiff
namespace GsqgSingular.PreparedOld.Late
open Horizontal Horizontal.VerticalJet
open StripTimes (q q_pos epsilon nextScale)
open PacketBudget (boxSize cap)
open PeriodicYoung (target)
open YoungStrip.Late (Family price)

variable {α C₀ C H ε l lo A : ℝ} {m : ℕ}
open LateGraph (Moving)
open PreparedYoung (spanBox)
open LateIteration (clamp)
open YoungStrip.Late (plain embed)
open scoped GsqgSingular.LateGraph.Moving

variable {X : Type*} [TopologicalSpace X] {Q : X → Moving}

def restrict {Y : Type*} (hQ : ∀ x, (Q x).Q = q l)
    (F : X → spanBox l → Y) (x : X) (s : (Q x).Time) :=
  F x (embed (Q x) (hQ x) s)

theorem restrict_time {Y : Type*} [TopologicalSpace Y] {F : X → spanBox l → Y}
    (hQ : ∀ x, (Q x).Q = q l) (hF : Continuous (Function.uncurry F)) (x : X) :
    Continuous (restrict hQ F x) :=
  (hF.comp (.prodMk_right x)).comp (embed (Q x) (hQ x)).continuous

theorem restrict_joint {Y : Type*} [TopologicalSpace Y] {F : X → spanBox l → Y}
    (ha : Continuous fun x => (Q x).a) (hQ : ∀ x, (Q x).Q = q l)
    (hF : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry (pull (spanBox l) Q (restrict hQ F))) := by
  let p := fun z : X × spanBox l => embed (Q z.1) (hQ z.1) (clamp (spanBox l) (Q z.1) z.2)
  have hp : Continuous p := by
    have hc : Continuous fun z : X × spanBox l =>
        max (Q z.1).a (min 0 (z.2:ℝ)) :=
      (ha.comp continuous_fst).max (continuous_const.min
        (continuous_subtypeVal.comp continuous_snd))
    exact hc.subtype_mk (fun z => (p z).property)
  exact hF.comp (continuous_fst.prodMk hp)

def Represents (P : Moving) (ε C H l : ℝ) (m : ℕ) (R : P.Time → Input α C₀ l)
    (L U : P.Time → ℝ) (g : Graph P ε C H l m → Graph P ε C H l m) : Prop :=
  ∀ u, ‖plain P.W ε C H l m u‖ ≤ 1/32 → Capped.Hermitian u →
    ∀ (t : P.Time) (x : ℝ) (y : domain ε),
      Form.atPoint P ε C H l m x t y (g u) =
        ((U t * (stream C H (L t) (R t) (x/L t,y.val + Capped.field u t (x,y)) -
          stream C H (L t) (R t) (x/L t,0)):ℝ):ℂ)

theorem Represents.difference {P : Moving} {R : P.Time → Input α C₀ l} {L U : P.Time → ℝ}
    {g : Graph P ε C H l m → Graph P ε C H l m}
    (h : Represents P ε C H l m R L U g)
    {u v : Graph P ε C H l m}
    (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32) (hv : ‖plain P.W ε C H l m v‖ ≤ 1/32)
    (hr : Capped.Hermitian u) (hs : Capped.Hermitian v)
    (t : P.Time) (x : ℝ) (y : domain ε) :
    Form.atPoint P ε C H l m x t y (g u - g v) =
      ((U t * (stream C H (L t) (R t) (x/L t,y.val + Capped.field u t (x,y)) -
        stream C H (L t) (R t) (x/L t,y.val + Capped.field v t (x,y))):ℝ):ℂ) := by
  rw [map_sub,h u hu hr t x y,h v hv hs t x y,
    ← Complex.ofReal_sub,← mul_sub,sub_sub_sub_cancel_right]

def Prepared (Q : X → Moving) (ε C H l : ℝ) (m : ℕ)
    (R : ∀ x, (Q x).Time → Input α C₀ l) (L U : ∀ x, (Q x).Time → ℝ)
    (g : ∀ x, Graph (Q x) ε C H l m → Graph (Q x) ε C H l m) : Prop :=
  ContinuousFamily (spanBox l) Q ε C H l m g ∧
    ∀ x, Control (Q x) ε C H l m (g x) ∧
      Represents (Q x) ε C H l m (R x) (L x) (U x) (g x) ∧
      ∀ u, ‖plain (Q x).W ε C H l m u‖ ≤ 1/32 →
        AnalyticAt ℂ (g x) u ∧ (Capped.Hermitian u → Capped.Hermitian (g x u))

theorem Platform.family (p : Platform α C C₀ H lo l)
    (m : ℕ) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    {R : X → spanBox l → Input α C₀ l} {L U : X → spanBox l → ℝ}
    (ha : Continuous fun x => (Q x).a) (hQ : ∀ x, (Q x).Q = q l)
    (hR : Continuous (Function.uncurry R)) (hL : Continuous (Function.uncurry L))
    (hU : Continuous (Function.uncurry U)) (h₁ : ∀ x t, lo ≤ L x t)
    (h₂ : ∀ x t, L x t ≤ exp ((2*H+1)*l))
    (h₃ : ∀ x t, U x t ∈ Icc 0 (q l ^ A)) (h₄ : ∀ x t, (Q x).base ≤ L x t)
    (hw : ∀ x, Affordable (Q x) α C lo A l m) :
    ∃ g, Prepared Q ε C H l m (restrict hQ R) (restrict hQ L) (restrict hQ U) g := by
  let _ : Nonempty (spanBox l) := ⟨⟨0,neg_nonpos.mpr (sq_nonneg _),le_rfl⟩⟩
  have h₁' : ∀ x t, lo ≤ restrict hQ L x t := fun x _ => h₁ x _
  have h₂' : ∀ x t, restrict hQ L x t ≤ exp ((2*H+1)*l) := fun x _ => h₂ x _
  have h₃' : ∀ x t, restrict hQ U x t ∈ Icc 0 (q l ^ A) := fun x _ => h₃ x _
  have h₄' : ∀ x t, (Q x).base ≤ restrict hQ L x t := fun x _ => h₄ x _
  have h := fun x => p.form (h₁' x) (h₂' x) m hε hε' (restrict_time hQ hR x)
    (restrict_time hQ hL x) (restrict_time hQ hU x) (h₃' x) (h₄' x)
  have he (x : X) (t : (Q x).Time) := p.2.2.1.trans_le (h₁' x t)
  have hΞ := p.2.2.2.2.1
  exact ⟨fun x => (h x).send,
    p.tracked h (restrict_joint ha hQ hR) (restrict_joint ha hQ hL)
      (restrict_joint ha hQ hU) h₁' h₂' h₃',
    fun x => ⟨p.controlled (h₁' x) (h₂' x) (h x) (hw x),
      fun _ hu hr t x' y => (h x).physical hu hΞ t (he x t) x' y hr,
      fun _ hu => ⟨(h x).analytic hu,(h x).real hu hΞ (he x)⟩⟩⟩

end GsqgSingular.PreparedOld.Late
