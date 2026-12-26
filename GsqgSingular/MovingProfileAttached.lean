/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileOnCell
public import GsqgSingular.SlowGraphWindow
public import GsqgSingular.TrialChoiceExteriors
public import GsqgSingular.LateAnalyticWindow
public import GsqgSingular.LateAnalyticFramed
public import GsqgSingular.LateIterationParity

@[expose] public section

/-! # Physical evaluation of the three exterior components -/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open EarlyEnergy (Parameters project project_cont project_at)
open SlowGraph (Profile Prepared continuous_slice)
open TrialChoice (admissibleTimes Components)
open PreparedYoung.Window (clock inverse inverse_back original)
open LateGraph (grid)
open LateIteration (Parity)
open LateAnalytic (Safe Exterior)
open YoungStrip.Late (repeated)
open Horizontal
open GraphLevel (bands)
open PacketBudget (radius)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

variable {a : Parameters} {b c C₀ τ e R : ℝ} {m i j p r : ℕ}
  {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
  {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
  {F : RowFamily a b i X} {Φ : Profile a.α e 15}
  {hb : admissibleTimes a c τ b}
  {hy : ∀ x, (Y x).admissible c a.H τ i}
  {hf : F.f ∈ Icc a.lo a.hi}
  {h : Timed a C₀ c τ b m i Y θ P F} {hr : a.c ≤ 1}
  {bg : Prepared Φ a.C a.H C₀ a.lo a.hi R j (L b i)}
  (u : Components hb hy hf h hr bg p r)

theorem original_sheet (x : X) {t : ℝ} (ht : t ∈ Icc (F.S x) (T b)) :
    let Zb := bg.sheet (F.frame x) (T_pos b) (continuous_slice (p := a.tune 8) (X := EarlyEnergy.project P) (project_cont P) x)
    let s : (clock hb hy hf h hr p r x).Time :=
      ⟨TimeChange.clock (T b) ((Y x).speed a.α i) t,(hb.exact hy hf h hr x ht).1⟩
    ∀ ξ, ∀ y ∈ bands e, Zb ((t,ξ),y) = Capped.field (u.f x) s (ξ,y) := by
  intro Zb s ξ y hy'
  let t₀ : Icc (0:ℝ) (T b) := ⟨t,Icc_subset_Icc_left (F.endTime x).1 ht⟩
  have hi : inverse hb hy hf h hr p r x s = t₀ :=
    Subtype.ext (inverse_back hb hy hf h hr p r x ht)
  have hg := (u.attached x).graph s
  rw [hi] at hg
  let g := original (m := 14) bg F P x
  have he : Zb ((t,ξ),y) = SlowGraph.Clock.plane g t₀ (ξ,y) :=
    congrFun (SlowGraph.Clock.slice_eq g t₀) (ξ,y)
  exact he.trans (represented_field (u.attached x).reflected.1 hg (ξ,y)
    (show y ∈ VerticalJet.domain e from bands_eq_domain e ▸ hy'))

theorem window_source (x : X) {t : ℝ} (ht : t ∈ Icc (F.S x) (T b))
    {v : hb.rowPacket hy hf h hr p r x e 14}
    (hs : Safe ((hb.motion hy hf h hr x).stretch a.α p r) (u.f x))
    (hs' : Safe ((hb.motion hy hf h hr x).stretch a.α p r) (u.f x+v))
    (hv : Parity (-1) v) :
    let s : (clock hb hy hf h hr p r x).Time :=
      ⟨TimeChange.clock (T b) ((Y x).speed a.α i) t,(hb.exact hy hf h hr x ht).1⟩
    let k := TimeChange.freq F.f (T b) (Y x).F.g t
    let Ψb := PreparedOld.stream a.C a.H k (project P x t)
    let Ψ := Ψb + repeated (grid a.H (L b i)) k
      (PreparedYoung.potential a.α (radius a.α 20 (L b i)) (θ x t))
    Exterior s k ((Y x).speed a.α i t) (u.E₀ x) (u.E₁ x) (u.f x) v Ψ Ψb := by
  let t₀ : Icc (0:ℝ) (T b) := ⟨t,Icc_subset_Icc_left (F.endTime x).1 ht⟩
  have hf₀ := (u.attached x).reflected
  have he := hb.window_exterior (t := t₀) hy hf h hr p r x
    (u.old.2 x).2.1 (u.young x) hs hs' hf₀.1 (hf₀.add hv).1 ht
  rw [← project_at P x t₀] at he
  exact he

end GsqgSingular.MovingProfile
end
