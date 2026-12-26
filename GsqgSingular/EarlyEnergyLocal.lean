/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyBox
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# Local jet bounds for exterior residuals

An exterior field need only be smooth near the point in question. The
finite product rule is applied to smooth representatives agreeing there.
No derivative bound on the auxiliary cutoff enters the estimate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word step jet indices)

variable {m : ℕ} {f g : Field} {x : Point} {A B R : ℝ} {w : Word}

theorem jet_local (h : f =ᶠ[𝓝 x] g) (w : Word) : jet 1 w f =ᶠ[𝓝 x] jet 1 w g := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    have he : fderiv ℝ (jet 1 w f) =ᶠ[𝓝 x] fderiv ℝ (jet 1 w g) := ih.fderiv
    filter_upwards [he] with y hy
    rw [jet, jet, step, step, hy]

theorem representative (h : ContDiffAt ℝ m f x) :
    ∃ g : Field, ContDiff ℝ m g ∧ f =ᶠ[𝓝 x] g := by
  let S := {y | ContDiffAt ℝ m f y}
  have hs : S ∈ 𝓝 x := h.eventually (by simp)
  obtain ⟨a,ha,_,hd,_,hx⟩ := exists_contDiff_tsupport_subset (n := (m : ℕ∞)) hs
  have hd' : ContDiff ℝ m a := by simpa using hd
  let b : Field := fun z => Real.smoothTransition (2*a z)
  have hb : ContDiff ℝ m b := by
    have hh : ContDiff ℝ m Real.smoothTransition := by
      simpa using (Real.smoothTransition.contDiff (n := (m : ℕ∞)))
    exact hh.comp (contDiff_const.mul hd')
  refine ⟨b*f,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport a
    · exact hb.contDiffAt.mul (show ContDiffAt ℝ m f y from ha hy)
    · refine (show ContDiffAt ℝ m (0 : Field) y from contDiffAt_const).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [b, hz]
  · have hl : (1:ℝ)/2 < a x := by rw [hx]; norm_num
    filter_upwards [hd'.continuous.continuousAt.eventually (lt_mem_nhds hl)] with y hy
    change f y = Real.smoothTransition (2*a y) * f y
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

structure AtPoint (m : ℕ) (x : Point) (f : Field) (B : ℝ) : Prop where
  reg : ContDiffAt ℝ m f x
  nonneg : 0 ≤ B
  bound : ∀ w : Word, w.length ≤ m → |jet 1 w f x| ≤ B

theorem Cb.atPoint (hf : Cb m f B) (x : Point) : AtPoint m x f B :=
  ⟨hf.reg.contDiffAt,hf.nonneg,fun w hw => hf.bound w hw x⟩

namespace AtPoint

theorem cong (hf : AtPoint m x f A) (he : g =ᶠ[𝓝 x] f) : AtPoint m x g A := by
  refine ⟨hf.reg.congr_of_eventuallyEq he,hf.nonneg,fun w hw => ?_⟩
  rw [(jet_local he w).eq_of_nhds]
  exact hf.bound w hw

theorem enlarge (hf : AtPoint m x f A) (h : A ≤ B) : AtPoint m x f B :=
  ⟨hf.reg,hf.nonneg.trans h,fun w hw => (hf.bound w hw).trans h⟩

theorem vanish (h : f =ᶠ[𝓝 x] (0 : Field)) (hB : 0 ≤ B) : AtPoint m x f B := by
  refine cong (f := 0) ⟨contDiffAt_const,hB,?_⟩ h
  intro w
  have hz : jet 1 w (0 : Field) = 0 := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [jet, ih]
      funext y
      simp [step]
  intro _
  simpa only [hz, Pi.zero_apply, abs_zero] using hB

theorem plus (hf : AtPoint m x f A) (hg : AtPoint m x g B) : AtPoint m x (f+g) (A+B) := by
  obtain ⟨u,hu,he⟩ := representative hf.reg
  obtain ⟨v,hv,hv'⟩ := representative hg.reg
  refine cong (f := u+v) ⟨(add_reg hu hv).contDiffAt,add_nonneg hf.nonneg hg.nonneg,?_⟩
    (he.add hv')
  intro w hw
  rw [jet_add hu hv hw, Pi.add_apply, ← (jet_local he w).eq_of_nhds,
      ← (jet_local hv' w).eq_of_nhds]
  exact (abs_add_le _ _).trans (add_le_add (hf.bound w hw) (hg.bound w hw))

theorem times (hf : AtPoint m x f A) (hg : AtPoint m x g B) :
    AtPoint m x (f*g) (2^m*(A*B)) := by
  obtain ⟨u,hu,he⟩ := representative hf.reg
  obtain ⟨v,hv,hv'⟩ := representative hg.reg
  have h₀ := mul_nonneg hf.nonneg hg.nonneg
  refine cong (f := u*v) ⟨(mul_reg hu hv).contDiffAt,mul_nonneg (by positivity) h₀,?_⟩
    (he.mul hv')
  intro w hw
  refine le_trans (split_bound (q := fun a => a x) (probe_eval x) hu hv hw ?_)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) h₀)
  intro l r hl
  rw [Pi.mul_apply, abs_mul, ← (jet_local he l).eq_of_nhds,
    ← (jet_local hv' r).eq_of_nhds]
  exact mul_le_mul (hf.bound l (hl.left_le.trans hw)) (hg.bound r (hl.right_le.trans hw))
    (abs_nonneg _) hf.nonneg

theorem scale (hf : AtPoint m x f A) {v : ℝ} (hv : 0 ≤ v) :
    AtPoint m x (v • f) (v*A) := by
  obtain ⟨g,hg,he⟩ := representative hf.reg
  refine cong (f := v • g) ⟨(smul_reg hg v).contDiffAt,mul_nonneg hv hf.nonneg,?_⟩ ?_
  · intro w hw
    rw [jet_smul hg hw, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hv,
      ← (jet_local he w).eq_of_nhds]
    exact mul_le_mul_of_nonneg_left (hf.bound w hw) hv
  · filter_upwards [he] with y hy
    simp only [Pi.smul_apply, hy]

end AtPoint

def strip (R : ℝ) := {x : Point | |x.1| ≤ R}

def localSobolev (m : ℕ) (R : ℝ) (f : Field) :=
  √(∑ w ∈ indices m, ∫ x in strip R, (jet 1 w f x)^2)

/-- A bound for the full jet on the horizontal strip, with a common
compact vertical margin. -/
structure StripBound (m : ℕ) (R B : ℝ) (f : Field) : Prop where
  width : 0 ≤ R
  point : ∀ x ∈ strip R, AtPoint m x f B
  outer : ∀ x : Point, 2 < |x.2| → f =ᶠ[𝓝 x] (0 : Field)

namespace StripBound

theorem measurable (R : ℝ) : MeasurableSet (strip R) :=
  (isClosed_le continuous_fst.abs continuous_const).measurableSet

theorem sub (R : ℝ) : rect R ⊆ strip R := fun _ hx => (mem_rect.mp hx).1

theorem jet_continuous (hf : StripBound m R B f) (hw : w.length ≤ m) :
    ContinuousOn (jet 1 w f) (rect R) := by
  intro x hx
  obtain ⟨g,hg,he⟩ := representative (hf.point x (sub _ hx)).reg
  exact ((jet_cont hg hw).continuousAt.congr (jet_local he w).symm).continuousWithinAt

theorem jet_zero (hf : StripBound m R B f) (hw : w.length ≤ m)
    (x : Point) (hx : x ∈ strip R \ rect R) : (jet 1 w f x)^2 = 0 := by
  have hv : 2 < |x.2| := lt_of_not_ge fun hy => hx.2 (mem_rect.mpr ⟨hx.1,hy⟩)
  have h := (AtPoint.vanish (m := m) (hf.outer x hv) (le_refl (0:ℝ))).bound w hw
  rw [abs_nonpos_iff.mp h, sq, zero_mul]

theorem integrable (hf : StripBound m R B f) (hw : w.length ≤ m) :
    IntegrableOn (fun x => (jet 1 w f x)^2) (strip R) :=
  (((hf.jet_continuous hw).pow 2).integrableOn_compact (show IsCompact (rect R)
    from isCompact_Icc)).of_forall_sdiff_eq_zero (measurable _) (hf.jet_zero hw)

theorem area_le (hf : StripBound m R B f) (hw : w.length ≤ m) :
    (∫ x in strip R, (jet 1 w f x)^2) ≤ 8*R*B^2 := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurable _) (sub _) (hf.jet_zero hw)]
  exact rect_integral hf.width (hf.jet_continuous hw)
    (fun x hx => (hf.point x (sub _ hx)).bound w hw)

theorem sobolev_le (hf : StripBound m R B f) :
    localSobolev m R f ≤ √(modes m * (8*R*B^2)) := by
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum
    (fun _ hw => hf.area_le (GlobalEnergy.indices_length hw))).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

end StripBound

end GsqgSingular.EarlyEnergy
