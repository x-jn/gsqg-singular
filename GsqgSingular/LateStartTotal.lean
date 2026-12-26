/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartTail

@[expose] public section

/-!
# Initial error after solving the shell equations and inserting the cutoff
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2500000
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

include hb hB ha h hc hc' hterm hθ hs

theorem total_motion (hΔ : 0 < Δ) (hd' : 1 ≤ d)
    (hcut : d/Δ + d^(-(α-1)) ≤ e)
    (hb' : CutBound G Δ 0 (m+1) K (A.clock α b c).base B' b₁)
    (hB' : 0 ≤ B') (hb₀ : B ≤ R) (hb₁ : B' ≤ R) (hW : 1 ≤ W) (hW' : W ≤ R)
    (ℓ prim f : (A.clock α b c).Paths G K (domain ε) m)
    (hℓ : PrincipalSizes (A.clock α b c) W R J δ ℓ prim (Z 1))
    (hp' : 1 ≤ p)
    (Y bundle : ℕ → (A.clock α b c).Paths G K (domain ε) m)
    (he : ∀ j, bundle j = ((frozen (A.clock α b c) I hf).full w hm hp 0).act G K (Z j) + Y j)
    (hu : MovingEvaluation (A.stretch α b c) (finiteKernel (data w hm hp) hχ d) Z hK Δ p e)
    (ht' : TerminalEvaluation (frozen (A.clock α b c) I hf)
      (finiteKernel (data w hm hp) hχ d) Z Y hK Δ p δ)
    (Bhat : C(Icc A.s (0:ℝ),ℝ)) (hhat : ‖A.shearPath-Bhat‖ ≤ e^2)
    (hf' : ‖(A.stretch α b c).toPlain f‖ ≤ R*e)
    (E₀ E₁ : (A.clock α b c).Paths G K (domain ε) m →
      (A.clock α b c).Paths G K (domain ε) m)
    (hext : ∀ v, InputSize (A.clock α b c) R J v →
      (A.clock α b c).Y O (E₀ (f+v) - E₀ f) ≤ θ ∧ (A.clock α b c).Y O (E₁ (f+v)) ≤ θ) :
    let P := A.clock α b c
    let S := A.stretch α b c
    let T := frozen P I hf
    let D := finiteKernel (data w hm hp) hχ d
    let F := (A.cut w hm hp b c hχ d).act G K
    let H := (A.full w hm hp b c).act G K
    let a := P.admissible hK
    let v := initial a Δ p ℓ prim Z Pr
    let M := (Moving.vertical (Moving.shear (P := P) w m (A.shearPath-Bhat))).act G K
    let N := LateLipschitz.bilinear (G := G) (K := K) (m := m) w h.small_late Bhat
    P.Y O (source F (nonlinear M N (S.Q D) E₀ E₁ f) v
      (predicted a Δ p (H ℓ) (fun j => mult (S.ratio T) (bundle j)))) ≤
      14 * (θ+θ) := by
  intro P S T D F H a v M N
  let z := leading hK ℓ Z Δ p
  let y := localized a Δ p Z
  have hq : quadCost D ≤ J := hc'.quadratic
  have hj : inScale S P.J I.ceiling := motion_late_scale (α := α) I A b c hf
  obtain ⟨h₀,h₁⟩ := remote_bounds α hd' hΔ hB hb₀ hcut
  obtain ⟨hz,hv,hvz⟩ := input_sizes hK ℓ prim Z Pr hb hB ha h hs hℓ h₀
  obtain ⟨hy,hy',hu',_⟩ := shell_plain hK Z Pr hb hB ha h hs S hW hc.scale hj hc'.scale
  obtain ⟨hS,hS',hS''⟩ := shear_bounds A b c Bhat h hθ hc.shear hhat
  obtain ⟨hE₀,hE₁⟩ := hext v hv
  have hv₀ : ‖S.toPlain v‖ ≤ 1/256 := hv.ordinary S h hc.scale hj hc'.scale
  have hz₀ : ‖S.toPlain z‖ ≤ 1/256 := hz.ordinary S h hc.scale hj hc'.scale
  have hy₀ : ‖S.toPlain y‖ ≤ 1/32 := hu'
  have hf₀ := hf'.trans (h.tiny.trans h.last)
  have hrem : P.sliceMass P.J (z - y) ≤ J*δ :=
    (replacement_size hK ℓ Z (Clip.late P) hb hB ha hp').trans hℓ.difference
  have extend {x : ℝ} (hx : x ≤ θ) := hx.trans (le_add_of_nonneg_right h.nonneg)
  refine price_packet O hK F H M N (S.Q D) E₀ E₁ f ℓ prim Z Pr
    (fun j => mult (S.ratio T) (bundle j)) (Δ := Δ) (p := p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (extend hE₀) (extend hE₁)
  · exact extend (fundamental_small hK O S w hm hp A.shearPath hχ h.early hc.source hd' hΔ
      hb hb' hB hB' hb₀ hb₁ (ha.trans hW') hc.shift hc.tail hc.full hcut hℓ.ell hℓ.primitive)
  · exact extend (differentiated_small O hK (A.cut w hm hp b c hχ d) Pr h.early hc.source
      ((S.same_cost w hm hp A.shearPath hχ d).trans_le hc.full) hb hB ha h₀ hΔ hs.cutoff)
  · exact tail_motion w hm hp hχ I A b c hf O hK hb hB ha h hc hc' hterm hθ
      (zero_lt_one.trans_le hd') h₁ Z Pr hs hW Y bundle he hu ht'
  · exact extend (derivative_small O S D h.early hc.scale (hq.trans h.nested) (hc.double h)
      (u := v) (v := z) (by linarith only [hv₀,hz₀]) hv.whole hz.whole hvz)
  · exact replacement_small O S D h.early h.late hc.scale hq hc.early h.earlyRadius hj hc'.scale
      hc'.outer h.nested (u := z) (v := y) (by linarith only [hz₀,hy₀])
      hz.early hy hz.late hy' hrem
  · exact extend (mixed_small O S D h.early hc.scale (hq.trans h.nested) hc.source
      (f := f) (v := v) (by linarith only [hf₀,hv₀]) hv.whole hf')
  · exact extend (shear_small (P := P) O w A.shearPath Bhat h.early hc.source (hc'.jet.trans h.nested)
      (hc'.height.trans h.nested) hS hv.whole)
  · exact extend (cross_small O S w h.small_late Bhat h.early hc.scale
      (hc'.product.trans h.nested) hc.source hv.whole hf' hS')
  · exact self_small O S w h.small_late Bhat h.early h.late hc.scale hc'.product hc.early
      h.earlyRadius hj hc'.scale hc'.outer h.nested hS' hS'' hv.early hv.late

end GsqgSingular.LateStart
