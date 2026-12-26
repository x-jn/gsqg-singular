/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartComparison

@[expose] public section

/-!
# Cancellation of all shells of degree at least two
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open Propagator (StripProfile signedProfile)
open Moving.Stretch (data finiteKernel changeCost)
open PreparedYoung.Packet

variable {α ε Q E L K R J e δ θ d Δ B B' b₀ b₁ W : ℝ} {φ χ : ℝ → ℝ}
    {m p : ℕ} {G : Grid} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (hχ : GraphKernel.Window χ)
    (I : LateGraph.Range) (A : Motion L E) (b c : ℕ)
    (hf : A.f ∈ Icc I.lo I.hi)
    (O : Observation (domain ε) m X) (hK : 0 ≤ K)
    (hb : CutBound G Δ 0 m K (A.clock α b c).base B b₀)
    (hB : 0 ≤ B) (ha : B * log 2 ≤ W)
    (h : Margins (A.clock α b c) R J e δ θ)
    (hc : ClockCosts (A.clock α b c) (A.stretch α b c) (data w hm hp) R
      (A.full w hm hp b c).cost ‖A.shearPath‖)
    (hc' : ConstantCosts w hm hp I J)
    (hterm : Motion.distance L ≤ I.lo) (hθ : Motion.distance L ≤ δ)
    (hd : 0 < d) (ht : d^(-(α-1)) ≤ e)
    (Z Pr : ℕ → (A.clock α b c).Paths G K (domain ε) m)
    (hs : ShellSizes (A.clock α b c) p W R J Z Pr)

section Physical
variable {P : Moving} (S : P.Stretch) (D : KernelData ε m)
    (Y Yq : ℕ → P.Paths G K (domain ε) m)

def MovingEvaluation (hK : 0 ≤ K) (Δ : ℝ) (p : ℕ) (e : ℝ) : Prop :=
  let a := P.admissible hK
  let H := (S.kernel D).act G K
  ‖S.toPlain (localized a Δ p Y)‖ ≤ 1/32 →
    (∀ x, ‖S.toPlain (pureWave p (eta G Δ 0 x:ℂ) Y)‖ ≤ 1/32) →
    ∃ U : P.Paths G K (domain ε) m, ‖U‖ ≤ 2 * e^3 ∧
    ∀ t x y,
      let O := observe G (ENNReal.ofReal K) P.W m t x y
      let z := (eta G Δ 0 x:ℂ)
      O (H (series a Δ p Y) + S.Q D (localized a Δ p Y)) -
        O (H (pureTail p z Y) + S.Q D (pureWave p z Y)) = O U

def TerminalEvaluation (hK : 0 ≤ K) (Δ : ℝ) (p : ℕ) (δ : ℝ) : Prop :=
  let a := P.admissible hK
  ∃ err : P.Paths G K (domain ε) m,
    ‖err‖ ≤ P.r₀ * δ ∧ P.sliceMass P.I err ≤ P.re * δ ∧
    (∀ x, 8 * ‖S.toPlain (pureWave p (eta G Δ 0 x:ℂ) Y)‖ < 1) ∧
    ∀ t x y,
      observe G (ENNReal.ofReal K) P.W m t x y (series a Δ p Yq + err) =
      observe G (ENNReal.ofReal K) P.W m t x y
        (S.Q D.full (pureWave p (eta G Δ 0 x:ℂ) Y))

end Physical

include hb hB ha h hc hc' hterm hθ hd ht hs

theorem tail_motion (hW : 1 ≤ W)
    (Y bundle : ℕ → (A.clock α b c).Paths G K (domain ε) m)
    (he : ∀ j, bundle j = ((frozen (A.clock α b c) I hf).full w hm hp 0).act G K (Z j) + Y j)
    (hu : MovingEvaluation (A.stretch α b c) (finiteKernel (data w hm hp) hχ d) Z hK Δ p e)
    (ht' : TerminalEvaluation (frozen (A.clock α b c) I hf)
      (finiteKernel (data w hm hp) hχ d) Z Y hK Δ p δ) :
    let P := A.clock α b c
    let S := A.stretch α b c
    let T := frozen P I hf
    let D := finiteKernel (data w hm hp) hχ d
    let F := (A.cut w hm hp b c hχ d).act G K
    P.Y O (tail hK F (S.Q D) Z (fun j => mult (S.ratio T) (bundle j)) Δ p) ≤
      4*(θ+θ) := by
  intro P S T D F
  let β := S.ratio T
  let V := (Moving.vertical (Moving.shear (P := P) w m A.shearPath)).act G K
  let L₁ := (T.full w hm hp 0).act G K
  have hj : inScale S P.J I.ceiling := motion_late_scale (α := α) I A b c hf
  obtain ⟨_,_,hsmall,hpure⟩ := shell_plain hK Z Pr hb hB ha h hs S hW hc.scale hj hc'.scale
  obtain ⟨U,hU,hphys⟩ := hu hsmall hpure
  obtain ⟨err,herr,hI,hfrozen,hterm'⟩ := ht'
  obtain ⟨hV,hT,hq⟩ :=
    extracted_motion w hm hp hχ I A b c hf O hK hb hB ha h hc hc' hterm hθ hd ht Z Pr hs
  have h₁ : F (series (P.admissible hK) Δ p Z) + S.Q D (localized (P.admissible hK) Δ p Z) =
      U + series (P.admissible hK) Δ p (fun j => F (Z j)) + extracted S D hK Z Δ p := by
    have hF : F = (S.kernel D).act G K - V := truncated_act S w hm hp A.shearPath hχ d G K
    rw [hF]
    exact trailing_identity S D hK hb Z ((S.kernel D).act G K) V w.width w.thin
      (vertical_shift hK (Moving.shear (P := P) w m A.shearPath)) hV
      (fun x => by linarith only [hpure x]) hphys
  have h₂ := frozen_identity T D hK hb Z w.width w.thin β
    (fun j => L₁ (Z j)) Y bundle err he hT hfrozen hterm'
  have h₃ := tail_cancel hK F (S.Q D) Z (fun j => mult β (bundle j)) p Δ β
    (fun j => L₁ (Z j)) U err (extracted S D hK Z Δ p) (extracted T D.full hK Z Δ p) h₁ h₂
  refine sum_four O h₃ ?_ ?_ hq ?_
  · exact (trailing_small O h.early hc.source h.small hU).trans (le_add_of_nonneg_right h.nonneg)
  · exact shell_motion w hm hp hχ I A b c hf O hK hb hB ha h hc hc' hterm hθ hd ht Z Pr hs
  · exact omitted_small O β h.early h.late hc.early h.earlyRadius hc'.outer
      (ratio_bound S T (fun _ => rfl) A.lower) le_rfl (h.last.trans (by norm_num)) hI herr

end GsqgSingular.LateStart
