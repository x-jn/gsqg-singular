/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungControl
public import GsqgSingular.PreparedYoungMasks
public import GsqgSingular.YoungStripLateJoined

@[expose] public section

/-!
# The prepared young potential in the source norm

In the moving coordinates the inner field is supported where every
iteration cutoff equals one. This is a statement in the full lattice
space and survives taking differences. Both estimates below use the
same observation map as the linear selection step.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set Real Filter
open scoped ENNReal Topology GsqgSingular.LateGraph.Moving
namespace GsqgSingular.PreparedYoung
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving Observation CutBound etaCoeff dxCoeff)
open PacketBudget (cap radius ballPower)
open StripTimes (epsilon nextScale q)
open YoungStrip (eval)
open YoungStrip.Late (Graph MovingEstimates OnBall Clocks)
namespace LateField
open YoungStrip

universe uX uF
variable {X : Type uX} [TopologicalSpace X]
    {P : Moving} {ε α C H T c l D δ A lo ρ : ℝ} {m : ℕ}
    {a : X → Path} {τ : X → P.Time → Icc 0 T} {L U : X → P.Time → ℝ}
    {g : X → Graph P.W ε C H l m → Graph P.W ε C H l m}
    {z : X} {x u v : Graph P.W ε C H l m}
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {O : Observation (domain ε) m F}

omit [TopologicalSpace X] in
theorem control (hδ : Absorb α l δ m) (hb : OnBall.{uX,uF} P ε α C H l 1 m g)
    (O : Observation (domain ε) m F) (z : X)
    (hx : ‖Late.plain P.W ε C H l m x‖ ≤ 1/64) :
    Controlled P α l m δ O (g z) x := by
  apply hδ.controlled
  intro u hu
  simpa only [Real.rpow_one] using hb O z x hx u hu


theorem supported (hz : Source c l T a) (hroom : CompactRoom α A l)
    (hε : 0 < ε) (hε' : ε ≤ 1/10) (hlo : 0 < lo)
    (hc : Clocks lo ρ A l τ L U) (hg : MovingEstimates P ε α C H l D m a τ L U g)
    (z : X) (hu : ‖Late.plain P.W ε C H l m u‖ ≤ 1/32) (hr : Hermitian u) :
    Inside (radius α 30 l) (g z u) := by
  apply inside_eval hε hε'
  intro t x hx hgap y
  have hs := hc.bounds z t
  have h₁ := hz.compact_x hroom z (τ z t).property (hlo.trans_le hs.1) hs.2.2.1 hgap
  rw [Late.eval_field (hg.real z hu hr),hg.field_physical z hu hr t x y hx,
    h₁,mul_zero,Complex.ofReal_zero]

theorem inside_ball (hz : Source c l T a) (hroom : CompactRoom α A l)
    (hε : 0 < ε) (hε' : ε ≤ 1/10) (hlo : 0 < lo)
    (hc : Clocks lo ρ A l τ L U) (hg : MovingEstimates P ε α C H l D m a τ L U g)
    (z : X) (hx : ‖Late.plain P.W ε C H l m x‖ ≤ 1/64)
    (hp : Late.ordinaryPrice P m * nextScale l ^ (-ballPower α m) ≤ 1/64)
    (hu : (P.Z O).mass u ≤ nextScale l ^ (-ballPower α m))
    (hr : Hermitian (x+u)) :
    Inside (radius α 30 l) (g z (x+u)) :=
  supported hz hroom hε hε' hlo hc hg z (Late.in_radius P O hu (by linarith only [hx,hp])) hr

open PacketBudget (radius_pos)


def Preserved (P : Moving) (α C H l : ℝ) (m : ℕ)
    (y : Graph P.W ε C H l m) : Prop :=
  ∀ (i : ℕ) {B c : ℝ} (hK : 0 ≤ cap C l),
    CutBound (packetGrid H l) (radius α 30 l) i m (cap C l) P.base B c →
      let a := P.admissible hK
      let w := etaCoeff (packetGrid H l) (radius α 30 l) i
      a.mask (packetGrid H l) (domain ε) m w y = y ∧
        a.mask (packetGrid H l) (domain ε) m (dxCoeff (packetGrid H l) w) y = 0

theorem preserve {y : Graph P.W ε C H l m}
    (h : Inside (radius α 30 l) y) : Preserved P α C H l m y := by
  intro i B c hK hb
  exact h.mask (radius_pos ..) (P.admissible hK) hb

theorem masked (hz : Source c l T a) (hroom : CompactRoom α A l)
    (hε : 0 < ε) (hε' : ε ≤ 1/10) (hlo : 0 < lo)
    (hc : Clocks lo ρ A l τ L U) (hg : MovingEstimates P ε α C H l D m a τ L U g)
    (z : X) (hx : ‖Late.plain P.W ε C H l m x‖ ≤ 1/64)
    (hp : Late.ordinaryPrice P m * nextScale l ^ (-ballPower α m) ≤ 1/64)
    (hu : (P.Z O).mass u ≤ nextScale l ^ (-ballPower α m))
    (hv : (P.Z O).mass v ≤ nextScale l ^ (-ballPower α m))
    (hr : Hermitian (x+u)) (hr' : Hermitian (x+v)) :
    Preserved P α C H l m (g z (x+u)) ∧ Preserved P α C H l m (g z (x+u) - g z (x+v)) := by
  have h := inside_ball hz hroom hε hε' hlo hc hg z hx hp hu hr
  exact ⟨preserve h, preserve (h.sub (inside_ball hz hroom hε hε' hlo hc hg z hx hp hv hr'))⟩


/-- A common threshold for the ordinary radius, source budget, and
one-cell support, independent of the choice of observation map. -/
def Prices (α A r l δ : ℝ) (n m : ℕ) : Prop :=
  Absorb α l δ m ∧ CompactRoom α A l ∧
    ∀ Q : Moving, Q.r₀ = 1 / nextScale l ^ 78 → Q.h * Q.S = r * nextScale l →
      Q.η = Propagator.jetRatio α (nextScale l) → Q.B ≤ q l ^ n →
      Late.ordinaryPrice Q m * nextScale l ^ (-ballPower α m) ≤ 1/64

theorem prices {r : ℝ} (hα : 1 < α) (hu : α < 2) (hr : 0 < r) (hδ : 0 < δ)
    (A : ℝ) (n m : ℕ) : ∀ᶠ l : ℝ in atTop, Prices α A r l δ n m := by
  filter_upwards [absorb α m hδ,compact_room hα hu A,
    Late.radius_price hr α n m] with l h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

def Valid {X : Type uX} (P : Moving) (ε α C H l δ : ℝ) (m : ℕ)
    (g : X → Graph P.W ε C H l m → Graph P.W ε C H l m) : Prop :=
  ∀ {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (O : Observation (domain ε) m F),
    ∀ z x, ‖Late.plain P.W ε C H l m x‖ ≤ 1/64 →
      Controlled P α l m δ O (g z) x ∧
      ∀ u, (P.Z O).mass u ≤ nextScale l ^ (-ballPower α m) → Hermitian (x+u) →
        Hermitian (g z (x+u)) ∧ Preserved P α C H l m (g z (x+u)) ∧
        Inside (radius α 30 l) (g z (x+u))


theorem select {r f : ℝ} {n : ℕ} {σ : X → spanBox l → Icc 0 T} {R V : X → spanBox l → ℝ}
    (h : Prices α A r l δ n m) (hz : Source c l T a)
    (hε : 0 < ε) (hε' : ε ≤ 1/10) (hlo : 0 < lo)
    (hc : Clocks lo ρ A l σ R V)
    (hw : Late.Windows.{uX,uF} ε α C H l r f 1 n m a σ R V)
    (P : Moving) (hq : P.Q = q l) (hf : P.f ≤ f) (h₀ : P.r₀ = 1 / nextScale l ^ 78)
    (hs : P.h * P.S = r * nextScale l) (hη : P.η = Propagator.jetRatio α (nextScale l))
    (hB : P.B ≤ q l ^ n) (hD : P.D ≤ q l ^ n) :
    let ι := Late.embed P hq
    ∃ g, MovingEstimates P ε α C H l (exp (-(7*r*nextScale l))) m a
      (Late.restrict ι σ) (Late.restrict ι R) (Late.restrict ι V) g ∧
      Valid.{uX,uF} P ε α C H l δ m g := by
  intro ι
  obtain ⟨g,hg,hb⟩ := hw P hq hf h₀ hs hη hB hD
  have hp := h.2.2 P h₀ hs hη hB
  refine ⟨g,hg,?_⟩
  intro F _ _ O z x hx
  refine ⟨control h.1 hb O z hx,?_⟩
  intro u hu hr
  have hr' := Late.in_radius P O (x:=x) hu (by linarith only [hx,hp])
  have hy := supported hz h.2.1 hε hε' hlo (hc.restrict ι) hg z hr' hr
  exact ⟨hg.real z hr' hr,preserve hy,hy⟩

end LateField
end GsqgSingular.PreparedYoung
