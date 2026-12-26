/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueFrame
public import GsqgSingular.BareTangentInitial

@[expose] public section

/-!
# Trace of the pasted profile at time zero

The horizontal window multiplying the full wave is the same window
as in the bare initial profile. No modified window is used at the
joining point.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology Real
namespace GsqgSingular.BareGlue
open Band (Bump b)
open BareTangent (cutoff seed)
open MovingFrame

variable {w r R ε : ℝ} {φ : ℝ → ℝ} {W : Field} {x : Point}

theorem toPlane_zero (w : ℝ) (x : Point) :
    toPlane w (1,0) x = w⁻¹ • x := by
  change w⁻¹ • transpose (1,0) x = _
  rw [transpose_apply,J_apply]
  simp [dot]

theorem paste_zero_cell (hp : Bump ε φ) (he : ε ≤ 1/10)
    (hw : 0 < w) (hr : 2 ≤ r) (hs : w*r ≤ 1)
    (hR : 2*w*R < 1) (hsize : R ≤ (3/5)*r)
    (hv : Confined R (W - fun z => b φ z.2)) (hx : x ∈ cell) :
    paste w (1,0) (seed φ w r) (W - fun z => b φ z.2) x =
      cutoff ((w⁻¹ • x).1 / r) * W (w⁻¹ • x) := by
  have haxis : dot (1,0) (1,0) = 1 := by norm_num [dot]
  rw [paste,Pi.add_apply,BareTangent.seed_central hp he hw hr hs hx,
    (hv.center hw haxis hR hx).eq_of_nhds, Function.comp_apply,toPlane_zero,
    Pi.sub_apply]
  have hx₁ : (w⁻¹ • x).1 / r = x.1 / (w*r) := by
    change w⁻¹ * x.1 / r = _
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  have hx₂ : x.2 / w = (w⁻¹ • x).2 := div_eq_inv_mul _ _
  rw [← hx₁,hx₂]
  by_cases hz : W (w⁻¹ • x) = b φ (w⁻¹ • x).2
  · rw [hz,sub_self,add_zero]
  have hn := hv (w⁻¹ • x) (sub_ne_zero.mpr hz)
  have hr' : 0 < r := by linarith
  have hu : |(w⁻¹ • x).1 / r| ≤ 3/5 := by
    rw [abs_div,abs_of_pos hr',div_le_iff₀ hr']
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le _).trans (hn.trans hsize)
  rw [BareTangent.cutoff_one hu,one_mul,one_mul]
  ring

theorem paste_even {δ : ℝ} {e : Point} {v B : Field}
    (hv : Confined R v) (hδ : 0 < δ) (he : dot e e = 1) (hR : 2*δ*R < 1)
    (hb : Function.Even B) (h : Function.Even v) : Function.Even (paste δ e B v) := by
  have hv' : Function.Even (v ∘ toPlane δ e) := by
    intro z
    rw [Function.comp_apply, map_neg]
    exact h _
  intro x
  exact congrArg₂ (· + ·) (hb x) (BareTangent.fold_even (hv.vanish hδ he hR) hv' x)

end GsqgSingular.BareGlue
