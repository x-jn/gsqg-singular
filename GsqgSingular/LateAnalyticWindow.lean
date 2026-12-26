/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticStage
public import GsqgSingular.PreparedYoungTrialMatch

@[expose] public section

/-!
# Both exterior maps in a single physical window
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.TrialChoice.admissibleTimes
open Scales FrameChain
open MovingProfile (RowFamily Timed)
open EarlyEnergy (Parameters)
open PreparedYoung (packetGrid)
open PreparedYoung.Window (inverse inverse_back Young)
open YoungStrip.Late (repeated)
open LateAnalytic (Exterior Packet Safe)
open Horizontal.Capped (Hermitian)

universe u

variable {a : Parameters} {b c C₀ τ ε δ : ℝ} {m i n : ℕ}
    {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
    {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
    {F : RowFamily a b i X}
    (hb : admissibleTimes a c τ b)
    (hy : ∀ x, (Y x).admissible c a.H τ i) (hf : F.f ∈ Icc a.lo a.hi)
    (h : Timed a C₀ c τ b m i Y θ P F) (hr : a.c ≤ 1)
    (p r : ℕ) (x : X)
    {f v : hb.rowPacket hy hf h hr p r x ε n}
    {E₀ E₁ : hb.rowPacket hy hf h hr p r x ε n → hb.rowPacket hy hf h hr p r x ε n}

/-- Direct use of the actual prepared old and young maps, in their
common moving coordinates. No choice of an extension of the inverse
outside the physical time window enters the identity. -/
theorem window_exterior
    (h₀ : PreparedOld.Late.Represents ((hb.motion hy hf h hr x).clock a.α p r)
      ε a.C a.H (L b i) n (fun s => P (x,inverse hb hy hf h hr p r x s))
      (fun s => ((hb.motion hy hf h hr x).stretch a.α p r).lam s)
      (fun s => ((Y x).speed a.α i (inverse hb hy hf h hr p r x s))⁻¹) E₀)
    (h₁ : Young.{u} ((hb.motion hy hf h hr x).clock a.α p r)
      a.α ε a.C a.H (L b i) δ n
      (fun s => PreparedYoung.potential a.α (PacketBudget.radius a.α 20 (L b i))
        (θ x (inverse hb hy hf h hr p r x s)))
      (fun s => ((hb.motion hy hf h hr x).stretch a.α p r).lam s)
      (fun s => (Y x).speed a.α i (inverse hb hy hf h hr p r x s)) E₁)
    (hs : Safe ((hb.motion hy hf h hr x).stretch a.α p r) f)
    (hs' : Safe ((hb.motion hy hf h hr x).stretch a.α p r) (f+v))
    (hf' : Hermitian f) (hv' : Hermitian (f+v)) {t : Icc 0 (T b)}
    (ht : t.val ∈ Icc (F.S x) (T b)) :
    let k := TimeChange.freq F.f (T b) (Y x).F.g t
    let Ψ := PreparedOld.stream a.C a.H k (P (x,t))
    let Φ := repeated (packetGrid a.H (L b i)) k
      (PreparedYoung.potential a.α (PacketBudget.radius a.α 20 (L b i)) (θ x t))
    Exterior (hb.atTime hy hf h hr p r x ht) k ((Y x).speed a.α i t)
      E₀ E₁ f v (Ψ + Φ) Ψ := by

  let s := hb.atTime hy hf h hr p r x ht
  have ht' : inverse hb hy hf h hr p r x s = t :=
    Subtype.ext (inverse_back hb hy hf h hr p r x ht)
  have hk : ((hb.motion hy hf h hr x).stretch a.α p r).lam s =
      TimeChange.freq F.f (T b) (Y x).F.g t := (hb.exact hy hf h hr x ht).2.1
  have hv : (Y x).speed a.α i t *
      ((Y x).speed a.α i (inverse hb hy hf h hr p r x s))⁻¹ = 1 := by
    rw [ht',mul_inv_cancel₀ (((hb i).2 hy hf h x).rescale.pos _ ht).ne']
  apply LateAnalytic.exterior_add
  · intro ξ y
    have hD := LateAnalytic.old_difference (s := s) h₀ hs hs' hf' hv' hv ξ y
    simp only [ht',hk] at hD
    exact hD
  · intro ξ y
    have hD := h₁.physical (f+v) hs'.2 hv' s ξ y
    simp only [ht',hk] at hD
    exact hD

end GsqgSingular.TrialChoice.admissibleTimes
