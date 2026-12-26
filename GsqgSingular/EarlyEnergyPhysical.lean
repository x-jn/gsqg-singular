/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyFrechet

@[expose] public section

/-!
# Physical bounds on known fields and data at the join

The prescribed data have the regularity used to construct the flow.
Only the lower orders of the corresponding uniform bounds enter the
energy argument. The exponent V can be any common upper bound for the
power in the young field, the support of the young source, and the
joining estimate.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff NNReal
namespace GsqgSingular.EarlyEnergy
open StripTimes PacketBudget
open GlobalEnergy (Word jet step SupBound)
open EarlyProfile (Spatial Admissible Margins cutoff cutoff_jet)

def cutBound (m : ℕ) : ℝ := (cutoff_jet m).choose

theorem cutBound_nonneg (m : ℕ) : 0 ≤ cutBound m := (cutoff_jet m).choose_spec.1

theorem cutBound_cb (m : ℕ) {R L : ℝ} (hR : 1 ≤ R) (hc : cutBound m ≤ L) :
    Cb m (fun x : Point => cutoff R x.1) L :=
  ⟨((EarlyProfile.cutoff_smooth R).comp contDiff_fst).of_le (by simp),
    (cutBound_nonneg m).trans hc,fun w hw z =>
      ((cutoff_jet m).choose_spec.2 R hR w hw z).trans hc⟩

theorem norm_coord {F : Point → Point} {A : ℝ} {m : ℕ}
    (h : ∀ j, SupBound 1 m (coord F j) A) (x : Point) : ‖F x‖ ≤ A := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨h false [] (Nat.zero_le _) x,h true [] (Nat.zero_le _) x⟩

theorem coord_contDiff {F : Point → Point} {m : ℕ} (h : ContDiff ℝ m F) (j : Bool) :
    ContDiff ℝ m (coord F j) := by
  rw [coord_eq]
  exact (GlobalEnergy.proj j).contDiff.comp h

namespace Stream

structure Slow (s : Stream) (p : Tuning) (l S : ℝ) : Prop where
  slow : Spatial S (p.m+1+1) s.Wb
  slowRange : Admissible S s.Wb
  slowBound : ∀ t ∈ Icc 0 S, SupBound 1 (p.m+1) (s.Wb t) p.D
  slowEven : ∀ t ∈ Icc 0 S, ∀ x, s.Wb t (-x) = s.Wb t x
  slowOne : ∀ t ∈ Icc 0 S, ∀ x, |x.2| ≤ 85/100 → s.Wb t x = 1
  slowZero : ∀ t ∈ Icc 0 S, ∀ x, 114/100 ≤ |x.2| → s.Wb t x = 0
  slowEq : EarlyProfile.Transport S
    (EarlyProfile.affine s.χ s.shear + EarlyProfile.background p.α (p.d l) s.ν s.Wb s.O) s.Wb

structure Old (p : Tuning) (l S : ℝ) (O : Velocity) : Prop where
  old : Spatial S (p.m+1) O
  oldBound : ∀ t ∈ Icc 0 S, ∀ j, SupBound 1 p.m (coord (O t) j) (p.B₀ l)
  oldOdd : ∀ t ∈ Icc 0 S, ∀ x, O t (-x) = -O t x

structure Young (p : Tuning) (l S : ℝ) (Y : Velocity) : Prop where
  young : Spatial S (p.m+1) Y
  youngBound : ∀ t ∈ Icc 0 S, ∀ j, SupBound 1 p.m (coord (Y t) j) (p.Y l)
  youngOdd : ∀ t ∈ Icc 0 S, ∀ x, Y t (-x) = -Y t x
  youngX : ∀ t ∈ Icc 0 S, ∀ x, p.d l + q l ^ p.V < |x.1| → Y t x = 0
  youngY : ∀ t ∈ Icc 0 S, ∀ x, 2 < |x.2| → Y t x = 0

structure Joining (p : Tuning) (l S : ℝ) (Wb : Path) (g : Field) : Prop where
  joinReg : ContDiff ℝ (p.m+1 : ℕ) g
  joinRange : ∀ x, g x ∈ Icc 0 1
  joinEven : ∀ x, g (-x) = g x
  joinOne : ∀ x, |x.2| ≤ 86/100 → g x = 1
  joinZero : ∀ x, 114/100 ≤ |x.2| → g x = 0
  joinX : ∀ x, p.R l < |x.1| → g x = Wb S x
  joinBound : SupBound 1 p.m (g-Wb S) (p.Y l)

structure Physical (s : Stream) (p : Tuning) (l S : ℝ) (g : Field) : Prop
    extends Slow s p l S, Old p l S s.O, Young p l S s.Y, Joining p l S s.Wb g

structure Solution (s : Stream) (p : Tuning) (l S : ℝ) (g : Field) (W : Path) : Prop
    extends Regular s p l W S where
  range : Admissible S W
  terminal : W S = g
  even : ∀ t ∈ Icc 0 S, ∀ x, W t (-x) = W t x
  drift : ∃ K : ℝ≥0, EarlyProfile.Drift S K (s.vel p l W)
  profile : Spatial S (p.m+1) W
  derivative : Spatial S p.m (s.dt p l W)

variable {s : Stream} {p : Tuning} {l S t : ℝ} {g : Field} {W : Path}

theorem Solution.endpoints (h : s.Solution p l S g W) (hS : 0 < S) (x : Point) :
    HasDerivWithinAt (fun r => W r x) (s.dt p l W 0 x) (Ici 0) 0 ∧
    HasDerivWithinAt (fun r => W r x) (s.dt p l W S x) (Iic S) S :=
  ⟨(h.transport _ (left_mem_Icc.mpr hS.le) x).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hS),
    (h.transport _ (right_mem_Icc.mpr hS.le) x).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hS)⟩

theorem Solution.interior (h : s.Solution p l S g W) (ht : t ∈ Ioo 0 S) (x : Point) :
    HasDerivAt (fun r => W r x) (s.dt p l W t x) t :=
  (h.transport _ (Ioo_subset_Icc_self ht) x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

namespace Physical
variable (h : s.Physical p l S g)
include h

theorem margins (ht : t ∈ Icc 0 S) : Margins (s.Wb t) :=
  ⟨h.slowOne t ht,fun x hx => h.slowZero t ht x (by linarith)⟩

theorem slow_cb (ht : t ∈ Icc 0 S) : Cb (p.m+1) (s.Wb t) p.D :=
  ⟨(h.slow.1 _ ht).of_le (by simp),p.slow₀,h.slowBound _ ht⟩

theorem old_cb (ht : t ∈ Icc 0 S) (j : Bool) : Cb p.m (coord (s.O t) j) (p.B₀ l) :=
  ⟨(coord_contDiff (h.old.1 _ ht) j).of_le (by simp),
    (oldRate_pos _ _ _).le,h.oldBound _ ht j⟩

theorem young_cb (ht : t ∈ Icc 0 S) (j : Bool) : Cb p.m (coord (s.Y t) j) (p.Y l) :=
  ⟨(coord_contDiff (h.young.1 _ ht) j).of_le (by simp),
    (traceRate_pos _ _ _).le,h.youngBound _ ht j⟩

theorem young_support (ht : t ∈ Icc 0 S) (hR : p.d l + q l ^ p.V ≤ p.R l)
    (x : Point) (hx : x ∉ rect (p.R l)) : s.Y t x = 0 := by
  by_cases hy : 2 < |x.2|
  · exact h.youngY _ ht x hy
  exact h.youngX _ ht x (hR.trans_lt (lt_of_not_ge fun hz =>
    hx (mem_rect.mpr ⟨hz,le_of_not_gt hy⟩)))

theorem trace (hS : 0 ≤ S) : Localized p.m (p.R l) (p.Y l) (g-s.Wb S) := by
  have hT := right_mem_Icc.mpr hS
  have hh : Cb p.m (g-s.Wb S) (p.Y l) :=
    ⟨(h.joinReg.sub (h.slow_cb hT).reg).of_le (by simp),
      (traceRate_pos _ _ _).le,h.joinBound⟩
  refine ⟨hh,p.R₀ l,closure_minimal ?_ isClosed_Icc⟩
  intro z hz
  change (g-s.Wb S) z ≠ 0 at hz
  refine mem_rect.mpr ⟨le_of_not_gt fun hx =>
    hz (sub_eq_zero.mpr (h.joinX z hx)),le_of_not_gt fun hy => hz ?_⟩
  rw [Pi.sub_apply,h.joinZero z (by linarith),h.slowZero _ hT z (by linarith),sub_self]

theorem join_cb (hS : 0 ≤ S) : Cb p.m g (p.Y l + p.D) := by
  have hh := (h.trace hS).toCb.plus (h.slow_cb (right_mem_Icc.mpr hS)).lower
  rwa [sub_add_cancel] at hh

theorem data (hr : p.Ready l) (ht : t ∈ Icc 0 S) (hn : 0 ≤ s.ν t)
    (hR : p.d l + q l ^ p.V ≤ p.R l)
    (hξ : 1 ≤ edgeRadius p.α l) (hL : cutBound p.m ≤ p.L) :
    (s.sample p l t).Bounds p.m (p.R l) p.D p.L (p.B₀ l) (p.Y l) :=
  ⟨p.lower,p.upper,hr.d₁,hn,p.R₀ l,cutBound_cb _ hξ hL,h.slow_cb ht,
    h.old_cb ht,h.young_cb ht,h.young_support ht hR⟩

end Physical

end Stream

end GsqgSingular.EarlyEnergy
