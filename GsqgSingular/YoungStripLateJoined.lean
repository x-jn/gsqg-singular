/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateTransition
public import GsqgSingular.YoungStripLateReal

@[expose] public section

/-!
# Real evaluation and removal of the extended clock on every true strip
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped
open MovingFrame (Mat Frame)
open PreparedYoung (rate lapse packetGrid spanBox)
open ClockContinuity (vel lam oldTime)
open LateGraph (Moving)
open StripTimes (q nextScale)
open PacketBudget (cap radius)
open FirstScale (duration)
open scoped ComplexConjugate Real

namespace Late

universe u v

variable {X : Type u} [TopologicalSpace X] {ε α C H T l f r G D E : ℝ} {m A : ℕ}
    {a : X → Path} {P : Moving}
    {τ : X → P.Time → Icc 0 T} {L U : X → P.Time → ℝ}
    {g : X → Graph P.W ε C H l m → Graph P.W ε C H l m}

namespace MovingEstimates

variable (h : MovingEstimates P ε α C H l D m a τ L U g) (z : X)
    {u : Graph P.W ε C H l m} (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32) (hr : Hermitian u)

include h hu hr
theorem real : Hermitian (g z u) :=
  (hermitian_iff _).mpr fun t y =>
    (h.2.2.2.2.2 z u hu t y ((hermitian_iff _).mp hr t y)).1

theorem field_physical (t : P.Time) (x : ℝ) (y : domain ε)
    (hx : |x| ≤ π*(packetGrid H l).N) :
    field (g z u) t (x,y) = U z t * PreparedYoung.potential α (radius α 20 l)
      (a z (τ z t)) (x/L z t,y.val+field u t (x,y)) := by
  have he := (h.2.2.2.2.2 z u hu t y ((hermitian_iff _).mp hr t y)).2 x hx
  dsimp only at he
  rw [eval_field hr,Complex.ofReal_re,eval_field (h.real z hu hr)] at he
  exact Complex.ofReal_injective he

end MovingEstimates

variable {M : X → ℝ → Mat} {F : ∀ z, Frame T (M z)} {t : X → ℝ}
    {σ : X → spanBox l → Icc 0 T} {b : ℝ → ℝ} {Γ J K : ℝ}

/-- On the actual joining interval both the coordinates and the clock
factor can be written without an extension. The potential is evaluated
on the given graph, at the inverse image of the solver time. -/
theorem Windows.field_joined
    (h : Windows.{u,v} ε α C H l r f E A m a σ (rate α G f l F t) (lapse α G l F t))
    (z : X) (hσ : ∀ s, (σ z s : ℝ) = oldTime α G F t z s)
    (ht : TimeChange.Late (t z) T α H l (q l) (duration r f (nextScale l))
      f (F z).g b (TimeChange.transverse (F z)) (vel α G F z))
    (hf : 0 < f) (hl : 1 ≤ nextScale l) (hr : 0 < r)
    (hΓ : 1 ≤ Γ) (hJ : 1 ≤ J) (hK : 1 ≤ K) (hJ' : J ≤ q l ^ A) (hK' : K ≤ q l ^ A) :
    let P := window ht hf hl hr hΓ hJ hK
    let ι := embed P (l:=l) rfl
    ∃ g, MovingEstimates P ε α C H l (Real.exp (-(7*r*nextScale l))) m a
      (restrict ι σ) (restrict ι (rate α G f l F t)) (restrict ι (lapse α G l F t)) g ∧
      OnBall.{u,v} P ε α C H l E m g ∧
      ∀ u, ‖plain P.W ε C H l m u‖ ≤ 1/32 → Hermitian u → Hermitian (g z u) ∧
      ∀ s : P.Time, let τ := TimeChange.physical (t z) T (vel α G F z) s
        TimeChange.clock T (vel α G F z) τ = s ∧
        0 < vel α G F z τ ∧ 0 < lam f F z τ ∧
        ∀ (x : ℝ) (y : domain ε), |x| ≤ π*(packetGrid H l).N →
          field (g z u) s (x,y) = (vel α G F z τ)⁻¹ *
            PreparedYoung.potential α (radius α 20 l) (a z τ)
              (x / lam f F z τ,y.val + field u s (x,y)) := by
  intro P ι
  obtain ⟨g,hg,hb⟩ := h.joined ht hf hl hr hΓ hJ hK hJ' hK'
  refine ⟨g,hg,hb,?_⟩
  intro u hu hu'
  refine ⟨hg.real z hu hu',?_⟩
  intro s τ
  have hs : (s:ℝ) ∈ TimeChange.span (t z) T (vel α G F z) := s.property
  have heq : oldTime α G F t z (ι s) = τ :=
    (physical (u:=vel α G F) (t:=t) z ht hf hl hr hΓ hJ hK s).1
  refine ⟨ht.rescale.right hs, ht.rescale.pos _ (ht.rescale.back hs),
    (ht.coefficients.pos _ hs).1,?_⟩
  intro x y hx
  have h₁ := hg.field_physical z hu hu' s x y hx
  change field (g z u) s (x,y) = (vel α G F z (oldTime α G F t z (ι s)))⁻¹ *
    PreparedYoung.potential α (radius α 20 l) (a z (σ z (ι s)))
      (x / lam f F z (oldTime α G F t z (ι s)),y.val + field u s (x,y)) at h₁
  rwa [hσ,heq] at h₁

end Late
end GsqgSingular.YoungStrip

