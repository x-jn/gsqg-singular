/- Jianuo Xu, 2026. CC BY 4.0. The local chart argument is adapted from
   x-jn/gsqg-blowup, Gsqg/StripMap.lean, commit
   5315524442723829cee65b04dccfa85617ac1f0a, for the vertical period alone. -/
module

public import GsqgSingular.GraphLevelIdentity
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section

/-!
# The vertically periodic scalar

Translate only the vertical coordinate. The reduction modulo the period
need not be continuous on the seam. The original scalar is identically
zero on both sides, so either neighboring smooth chart gives its value.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory
open scoped ContDiff Topology

variable {L e : ℝ} {w : Field} {p lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}

def center (hL : 0 < L) (Y : ℝ) := toIcoMod hL (-(L/2)) Y

theorem abs_center (hL : 0 < L) (Y : ℝ) : |center hL Y| ≤ L/2 := by
  have h := toIcoMod_mem_Ico hL (-(L/2)) Y
  exact abs_le.mpr ⟨h.1,h.2.le.trans (by linarith)⟩

theorem center_translates (hL : 0 < L) (Y : ℝ) :
    ∃ n : ℤ, Y - n • L = center hL Y :=
  ⟨_,self_sub_toIcoDiv_zsmul hL (-(L/2)) Y⟩

def wrap (hL : 0 < L) (z : Point) : Point := (z.1,center hL z.2)

def periodize (hL : 0 < L) (w : Field) : Field := w ∘ wrap hL

theorem periodize_vertical (hL : 0 < L) (w : Field) (X : ℝ) :
    Function.Periodic (fun Y => periodize hL w (X,Y)) L := by
  intro Y
  change w (X,toIcoMod hL (-(L/2)) (Y+L)) = w (X,toIcoMod hL (-(L/2)) Y)
  rw [toIcoMod_add_right]

theorem Admissible.horizontal (A : Admissible e I p Z) {t : ℝ}
    (hZ : ∀ y ∈ bands e, Function.Periodic (fun x => Z ((t,x),y)) (lam t*L))
    (Y : ℝ) : Function.Periodic (fun X => scalarPath p lam Z t (X,Y)) L := by
  intro X
  change W p lam Z ((t,X+L),Y) = W p lam Z ((t,X),Y)
  rw [A.profile_formula,A.profile_formula]
  refine setIntegral_congr_fun (measurableSet_Icc.union measurableSet_Icc) ?_
  intro y hy
  have he : Z ((t, lam t * X + lam t * L),y) = Z ((t,lam t * X),y) :=
    hZ y hy (lam t * X)
  simp only [indicator,mem_ofPred_eq,mul_add,he]

theorem Admissible.periodize_horizontal (A : Admissible e I p Z) {t : ℝ}
    (hL : 0 < L) (hZ : ∀ y ∈ bands e, Function.Periodic (fun x => Z ((t,x),y)) (lam t*L))
    (Y : ℝ) :
    Function.Periodic (fun X => periodize hL (scalarPath p lam Z t) (X,Y)) L :=
  A.horizontal hZ (center hL Y)

/-- Distinct representatives are separated by at least one period. -/
theorem center_gap (hL : 0 < L) {Y : ℝ} (h : center hL Y ≠ Y) :
    L ≤ |Y - center hL Y| := by
  obtain ⟨n,hn⟩ := center_translates hL Y
  have hn' : n ≠ 0 := fun he => h (by simpa [he] using hn.symm)
  have hn₁ : (1:ℤ) ≤ |n| := Int.one_le_abs hn'
  have hn₂ : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast hn₁
  rw [← hn,sub_sub_cancel,zsmul_eq_mul,abs_mul,abs_of_pos hL]
  exact le_mul_of_one_le_left hL.le hn₂

variable (hL : 0 < L) (hwide : 5/2 < L) (hw : ∀ z : Point, 5/4 ≤ |z.2| → w z = 0)
include hwide hw

theorem periodize_chart {z : Point} (hz : |z.2| < L - 5/4) :
    periodize hL w z = w z := by
  by_cases h : center hL z.2 = z.2
  · simp [periodize,wrap,h]
  · have hgap := (center_gap hL h).trans (abs_sub _ _)
    have hc := abs_center hL z.2
    change w (z.1,center hL z.2) = w z
    rw [hw _ (by change 5/4 ≤ |center hL z.2|; linarith),hw z (by linarith)]

theorem periodize_shift {z : Point} (n : ℤ) (hz : |z.2 - n • L| < L - 5/4) :
    periodize hL w z = w (z - (0,n • L)) := by
  rw [← periodize_chart hL hwide hw (z := z - (0,n • L)) hz]
  simp [periodize,wrap,center]

theorem periodize_local (z : Point) (n : ℤ) (hn : z.2 - n • L = center hL z.2) :
    periodize hL w =ᶠ[𝓝 z] fun q => w (q - (0,n • L)) := by
  have hc : Continuous (fun q : Point => |q.2 - n • L|) :=
    (continuous_snd.sub continuous_const).abs
  have ht : |z.2 - n • L| < L - 5/4 := by rw [hn]; linarith [abs_center hL z.2]
  exact (hc.continuousAt.eventually (gt_mem_nhds ht)).mono fun _ hz =>
    periodize_shift hL hwide hw n hz

theorem periodize_smooth {m : ℕ∞ω} (hs : ContDiff ℝ m w) :
    ContDiff ℝ m (periodize hL w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨n,hn⟩ := center_translates hL z.2
  exact (hs.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
    (periodize_local hL hwide hw z n hn)

theorem periodize_derivative (z : Point) :
    fderiv ℝ (periodize hL w) z = fderiv ℝ w (wrap hL z) := by
  obtain ⟨n,hn⟩ := center_translates hL z.2
  rw [(periodize_local hL hwide hw z n hn).fderiv_eq, fderiv_comp_sub]
  simp only [wrap,Prod.sub_def,sub_zero,hn]

theorem periodize_even (he : Function.Even w) : Function.Even (periodize hL w) := by
  intro z
  obtain ⟨n,hn⟩ := center_translates hL z.2
  have ht : |(-z).2 - (-n) • L| < L - 5/4 := by
    have he' : (-z).2 - (-n) • L = -(z.2 - n • L) := by simp; abel
    rw [he',abs_neg,hn]
    linarith [abs_center hL z.2]
  rw [periodize_shift hL hwide hw (-n) ht]
  have ha : -z - ((0,(-n) • L) : Point) = -(wrap hL z) := by
    ext <;> simp [wrap,← hn]
    abel
  rw [ha,he]
  rfl

end GsqgSingular.GraphLevel
