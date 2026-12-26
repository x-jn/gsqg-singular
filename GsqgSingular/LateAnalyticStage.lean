/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticStageClock
public import GsqgSingular.LateAnalyticExterior

@[expose] public section

/-!
# Old and young exterior potentials on one timed family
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
open MovingProfile (RowFamily Timed)
open EarlyEnergy (Parameters)
open PreparedYoung (spanBox rate lapse packetGrid)
open YoungStrip.Late (repeated)
open ClockContinuity (oldTime)
open LateAnalytic (Exterior Packet Safe)
open Horizontal.Capped (Hermitian)

variable {a : Parameters} {b c C₀ τ ε D : ℝ} {m i n : ℕ}
    {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
    {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
    {F : RowFamily a b i X}
    (hb : admissibleTimes a c τ b)
    (hy : ∀ x, (Y x).admissible c a.H τ i) (hf : F.f ∈ Icc a.lo a.hi)
    (h : Timed a C₀ c τ b m i Y θ P F) (hr : a.c ≤ 1)
    (p r : ℕ) (x : X)

abbrev rowPacket (ε : ℝ) (n : ℕ) :=
  Packet ((hb.motion hy hf h hr x).clock a.α p r) ε a.C a.H (L b i) n

abbrev rowRate :=
  YoungStrip.Late.restrict (hb.times hy hf h hr p r x)
    (rate a.α (q (L b i)*H b i) F.f (L b i) (fun z => (Y z).F) F.S)


abbrev rowLapse :=
  YoungStrip.Late.restrict (hb.times hy hf h hr p r x)
    (lapse a.α (q (L b i)*H b i) (L b i) (fun z => (Y z).F) F.S)

abbrev rowIndex (σ : X → spanBox (L b i) → Icc 0 (T b)) :=
  YoungStrip.Late.restrict (hb.times hy hf h hr p r x) σ

variable {σ₀ σ₁ : X → spanBox (L b i) → Icc 0 (T b)}
    {f v : hb.rowPacket hy hf h hr p r x ε n}
    {E₀ : hb.rowPacket hy hf h hr p r x ε n → hb.rowPacket hy hf h hr p r x ε n}
    {g : X → hb.rowPacket hy hf h hr p r x ε n → hb.rowPacket hy hf h hr p r x ε n}

/-- The two witnesses for the inverse clock may have been chosen
independently. They coincide on the physical interval. -/
theorem exterior_at
    (hσ₀ : ∀ z s, (σ₀ z s : ℝ) =
      oldTime a.α (q (L b i)*H b i) (fun z => (Y z).F) F.S z s)
    (hσ₁ : ∀ z s, (σ₁ z s : ℝ) =
      oldTime a.α (q (L b i)*H b i) (fun z => (Y z).F) F.S z s)
    (h₀ : PreparedOld.Late.Represents ((hb.motion hy hf h hr x).clock a.α p r)
      ε a.C a.H (L b i) n (fun s => P (x,hb.rowIndex hy hf h hr p r x σ₀ x s))
      (hb.rowRate hy hf h hr p r x x) (hb.rowLapse hy hf h hr p r x x) E₀)
    (h₁ : YoungStrip.Late.MovingEstimates ((hb.motion hy hf h hr x).clock a.α p r)
      ε a.α a.C a.H (L b i) D n θ (hb.rowIndex hy hf h hr p r x σ₁)
      (hb.rowRate hy hf h hr p r x) (hb.rowLapse hy hf h hr p r x) g)

    (hs : Safe ((hb.motion hy hf h hr x).stretch a.α p r) f)
    (hs' : Safe ((hb.motion hy hf h hr x).stretch a.α p r) (f+v))
    (hf' : Hermitian f) (hv' : Hermitian (f+v)) {t : Icc 0 (T b)}
    (ht : t.val ∈ Icc (F.S x) (T b)) :
    let k := TimeChange.freq F.f (T b) (Y x).F.g t
    let Ψ := PreparedOld.stream a.C a.H k (P (x,t))
    let Φ := repeated (packetGrid a.H (L b i)) k
      (PreparedYoung.potential a.α (PacketBudget.radius a.α 20 (L b i)) (θ x t))
    Exterior (hb.atTime hy hf h hr p r x ht) k ((Y x).speed a.α i t)
      E₀ (g x) f v (Ψ + Φ) Ψ := by
  let s := hb.atTime hy hf h hr p r x ht
  have hL : 0 < hb.rowRate hy hf h hr p r x x s := hb.rate_pos_at hy hf h hr p r x ht
  have hu : (Y x).speed a.α i t * hb.rowLapse hy hf h hr p r x x s = 1 :=
    hb.lapse_scaled hy hf h hr p r x ht
  have he : hb.rowRate hy hf h hr p r x x s = TimeChange.freq F.f (T b) (Y x).F.g t :=
    hb.rate_at hy hf h hr p r x ht
  have h₀' : hb.rowIndex hy hf h hr p r x σ₀ x s = t :=
    hb.sample_at hy hf h hr p r x ht hσ₀
  have h₁' : hb.rowIndex hy hf h hr p r x σ₁ x s = t :=
    hb.sample_at hy hf h hr p r x ht hσ₁
  have hE := LateAnalytic.prepared_exterior (s := s) h₀ h₁ x hs hs' hf' hv' hL rfl hu hu
  simp only [he,h₀',h₁'] at hE
  exact hE

end GsqgSingular.TrialChoice.admissibleTimes
