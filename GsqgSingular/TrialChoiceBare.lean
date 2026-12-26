/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceRow
public import GsqgSingular.TrialInitialStrong
public import GsqgSingular.BareGlueInitial

@[expose] public section

/-! # The periodic comparison starts at exactly the raw cut profile -/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.TrialChoice
open Scales FrameChain SmoothStability StripMollify TrialInitial Causal.Observed
open TrialUpdate (Domain Entry box phased agrees)

variable {α b first c C τ c₀ m A B M : ℝ} {n : ℕ} {d : WaveBounds}
  {K H J : ℕ → ℝ} {ha : 1 < α} {hu : α < 2}
  {s : Domain α b first c C K → ℝ → Path → Prop}
  {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
  {o : ℕ → Entry (Domain α b first c C K) b} {x : Domain α b first c C K}
  {g : Path} {W : ℕ → Path}

open StripMap GlobalEnergy RecoveryEnergy.Geometry
open BareGlue (paste Confined)
variable {δ R ε q e : ℝ} {φ : ℝ → ℝ} {V : Field} {i k : ℕ}

theorem paste_eq_lift (hp : Band.Bump e φ) (he : e ≤ 1/10)
    (a : Fit R ε δ) (h : Slice V) (hq : 10*q ≤ R)
    (hv : Confined q (V - fun z => Band.b φ z.2)) :
    paste δ (1,0) (BareTangent.seed φ δ R) (V - fun z => Band.b φ z.2) =
      lift R δ V := by
  have hr : δ*R ≤ 1 := (mul_comm δ R).le.trans a.tiny
  have ht : 2*δ*q < 1 := by linarith [mul_le_mul_of_nonneg_left hq a.width.le]
  have hper : Periodic (BareTangent.seed φ δ R) := BareTangent.fold_periodic _
  funext x
  obtain ⟨y,hy,j,hx⟩ := Quotient.exists_cell x
  rw [hx,BareGlue.paste_periodic δ _ hper _ y j,lift,
    periodize_periodic one_pi (a.raw_support h) y j,periodize_cell one_pi (a.raw_support h) hy,
    BareGlue.paste_zero_cell hp he a.width a.large hr ht (by linarith [a.large]) hv hy,
    StripMollify.raw,StripMollify.truncate,StripMollify.window,StripMollify.profile,
    div_eq_inv_mul]

theorem Row.pasted
    (p : Row ha hu B n s r M A k d H J o x g W)
    (hp : Band.Bump e φ) (he : e ≤ 1/10)
    (hb : 10 ≤ b) (hk : 1 ≤ k) (hJ : ∀ j ≤ 9, uniformBound J j ≤ b)
    (hi : i < n) {U : Path} (hU : U 0 = fun z => Band.b φ z.2)
    (hv : Confined (localWidth α b i) ((W i-U) 0)) :
    SupBound (w b i) 8
      (paste (w b i) (1,0) (BareTangent.seed φ (w b i) (extent α b i)) ((W i-U) 0)
        - (Schauder.profile x (i+1)).val)
      (Real.exp (-90 * Q b (i+1)^k)) := by
  obtain ⟨a,h,heq,_⟩ := p.placed i hi
  rw [Pi.sub_apply,hU] at hv
  rw [Pi.sub_apply,hU,paste_eq_lift hp he a h (extent_lower α hb i) hv,heq]
  exact strong (by linarith) hk hJ a h (p.bounds i hi).nine

end GsqgSingular.TrialChoice
