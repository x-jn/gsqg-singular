/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLatePeriodic
public import GsqgSingular.OldFieldClock

@[expose] public section

/-!
# The old and young potentials on a single physical clock
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open FrameChain Scales
open StripTimes (q nextScale)
open PreparedYoung (spanBox rate lapse packetGrid)
open ClockContinuity (oldTime)
open LateGraph (Moving)
open Horizontal.Capped (Hermitian)
open PacketBudget (radius)
open OldField (MovingMatch)

namespace Late

variable {α C r f Γ B D b : ℝ} {i : ℕ} {X : Type*} {P : Moving}
    {y : X → Stage b} {t : X → ℝ} {z : X}
    {σ : X → spanBox (L b i) → Icc 0 (T b)}

/-- The inverse lies on the interval where both fields are defined. -/
def Aligned (P : Moving) (α f : ℝ) (i : ℕ) (p : Stage b) (u : ℝ)
    (τ : P.Time → Icc 0 (T b)) (R U : P.Time → ℝ) : Prop :=
  ∀ s : P.Time,
    let v := p.speed α i
    let freq := TimeChange.freq f (T b) p.F.g (τ s)
    (τ s:ℝ) = TimeChange.physical u (T b) v s ∧
    (τ s:ℝ) ∈ Icc u (T b) ∧
    TimeChange.clock (T b) v (τ s) = s ∧
    0 < v (τ s) ∧ 0 < R s ∧ R s = freq ∧ U s = (v (τ s))⁻¹

theorem match_product {p : Stage b} {u : ℝ}
    (h : MovingMatch α C r f Γ B D i p u P) :
    P.h * P.S = r * nextScale (L b i) := by
  rw [h.slope,h.span]
  exact growth_duration (P.fpos.trans_eq h.terminal) (P.large.trans_eq h.large) r

theorem matched_clock (h : MovingMatch α C r f Γ B D i (y z) (t z) P)
    (hσ : ∀ s, (σ z s : ℝ) = oldTime α (q (L b i) * H b i) (fun x => (y x).F) t z s) :
    let l := L b i
    let F := fun x => (y x).F
    let J := q l * H b i
    let ι := embed P h.number
    Aligned P α f i (y z) (t z) (restrict ι σ z)
      (restrict ι (rate α J f l F t) z) (restrict ι (lapse α J l F t) z) := by
  intro l F J ι s v freq
  let τ := restrict ι σ z s
  have ht : (τ:ℝ) = oldTime α J F t z s := hσ (ι s)
  obtain ⟨he,hm,hc⟩ := h.physical (x:=z) (y:=y) (t:=t) s
  have hh : (τ:ℝ) = TimeChange.physical (t z) (T b) v s := ht.trans he
  have hr : (τ:ℝ) ∈ Icc (t z) (T b) := ht.symm ▸ hm
  have hs : s.val ∈ TimeChange.span (t z) (T b) v :=
    ⟨h.initial.ge.trans s.property.1,s.property.2⟩
  have hL : restrict ι (rate α J f l F t) z s = freq := by
    change _ = TimeChange.freq f (T b) (y z).F.g τ
    rw [ht]
    rfl
  have hU : restrict ι (lapse α J l F t) z s = (v τ)⁻¹ := by
    unfold v
    rw [ht,OldField.stage_rate]
    rfl
  refine ⟨hh,hr,?_,h.late.rescale.pos _ hr,?_,hL,hU⟩
  · change TimeChange.clock (T b) v τ = s
    rw [ht]
    exact hc
  · rw [hL]
    change 0 < TimeChange.freq f (T b) (y z).F.g τ
    rw [hh]
    exact (h.late.coefficients.pos _ hs).1

section
variable [TopologicalSpace X] {ε Cₘ l : ℝ} {m : ℕ} {a : X → Path}
    {τ : X → P.Time → Icc 0 (T b)} {R U : X → P.Time → ℝ}
    {g : X → Graph P.W ε Cₘ C l m → Graph P.W ε Cₘ C l m}

theorem MovingEstimates.matched_graph
    (h : MovingEstimates P ε α Cₘ C l D m a τ R U g) (z : X)
    (hc : Aligned P α f i (y z) (t z) (τ z) (R z) (U z))
    {u : Graph P.W ε Cₘ C l m} (hu : ‖plain P.W ε Cₘ C l m u‖ ≤ 1/32)
    (hr : Hermitian u) (s : P.Time) (x : ℝ) (w : domain ε) :
    let freq := TimeChange.freq f (T b) (y z).F.g (τ z s)
    let ν := (y z).speed α i (τ z s)
    let ψ := PreparedYoung.potential α (radius α 20 l) (a z (τ z s))
    repeated (packetGrid C l) freq ψ
      (x/freq,w.val + GraphLevel.Lattice.graph P.interval u ((s,x),w)) =
      ν * GraphLevel.Lattice.graph P.interval (g z u) ((s,x),w) := by
  intro freq ν ψ
  obtain ⟨_,_,_,hν,hL,hR,hU⟩ := hc s
  have hv : ν * U z s = 1 := by rw [hU]; exact mul_inv_cancel₀ hν.ne'
  have he := h.graph_repeated z hu hr s hL hv x w
  rwa [hR] at he

end
end Late
end GsqgSingular.YoungStrip

