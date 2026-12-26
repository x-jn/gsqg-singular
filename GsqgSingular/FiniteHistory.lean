/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LayerBounds
public import GsqgSingular.SchauderProfiles
public import GsqgSingular.ClockOuter
public import GsqgSingular.FlowClock

@[expose] public section

/-!
# Actual histories for the finite fixed point

At a clock reading, every constituent of the finite sum is pulled back
by the same diffeomorphism. This realizes a continuous history even for
trials whose maximal physical interval ends before the target time.
-/

noncomputable section
open Set Real
namespace GsqgSingular.FiniteHistory
open SmoothStability Schauder Scales LayerScale

variable {α b R : ℝ} {W : ℕ → Window} {lo hi : ℕ → ℝ}

def datum (n : ℕ) : Trials W lo hi → Smooth :=
  assembled (Finset.range (n+1))

theorem datum_continuous (n : ℕ) :
    Continuous (datum (W := W) (lo := lo) (hi := hi) n) := continuous_assembled _

theorem datum_even (n : ℕ) (z : Trials W lo hi) (x : Point) :
    (datum n z).val (-x) = (datum n z).val x :=
  Finset.sum_congr (rfl : Finset.range (n+1) = Finset.range (n+1)) fun i _ => congrArg (Schauder.amplitude z i * ·)
    ((z.1 i).property.2.1 x)

theorem datum_bounded (n : ℕ) (M : ℝ) :
    ∃ B : ℝ, M < B ∧ ∀ z : Trials W lo hi, Clock.h4 (datum n z).val < B := by
  obtain ⟨B,hB,h⟩ := Clock.choose_threshold (isCompact_range
    (datum_continuous (W := W) (lo := lo) (hi := hi) n)) M
  exact ⟨B,hB,fun z => h _ (mem_range_self z)⟩

variable (hα : 1 < α) (hu : α ≤ 2) (B : ℝ) (hR : 0 < R) (n : ℕ)

def strip (z : Trials W lo hi) (i : ℕ) : Path :=
  Clock.clockPassive hα hu B hR (datum n z) (profile z i)

theorem strip_initial (z : Trials W lo hi) (i : ℕ) :
    strip hα hu B hR n z i 0 = (profile z i).val :=
  Clock.clockPassive_initial _ _ _ _ _ _

def history (i : ℕ) : C(Trials W lo hi, C(Icc (0:ℝ) R, Smooth)) :=
  (Clock.passiveHistory hα hu B hR).comp ⟨_,
    (datum_continuous n).prodMk (continuous_profile i)⟩

theorem history_eq (z : Trials W lo hi) (i : ℕ) (t : Icc (0:ℝ) R) :
    (history hα hu B hR n i z t).val = strip hα hu B hR n z i t := rfl

theorem strip_regular (z : Trials W lo hi) (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 R) :
    SmoothPeriodic (strip hα hu B hR n z i t) :=
  (history hα hu B hR n i z ⟨t,ht⟩).regular

theorem strip_max (hW : ∀ i, (0 : Point) ∈ (W i).plateau)
    (z : Trials W lo hi) (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 R) (x : Point) :
    strip hα hu B hR n z i t x ≤ strip hα hu B hR n z i t 0 := by
  let t' : Icc (0:ℝ) R := ⟨t,ht⟩
  let t₀ : Icc (0:ℝ) R := ⟨0,left_mem_Icc.mpr hR.le⟩
  let φ := Clock.clockFlow hα hu B hR (datum n z) t' t₀
  have h : φ 0 = -φ 0 := by
    simpa only [neg_zero] using Clock.clockFlow_odd hα hu B hR (datum_even n z) t' t₀ 0
  have hz : φ 0 = 0 := by
    have hh : (2:ℝ) • φ 0 = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have he : strip hα hu B hR n z i t = (profile z i).val ∘ φ :=
    Clock.clockPassive_pullback hα hu B hR (datum n z) (profile z i) t'
  rw [he, Function.comp_apply, Function.comp_apply, hz]
  exact ((z.1 i).property.1 (φ x)).2.trans_eq
    ((z.1 i).property.2.2.1 _ (hW i)).symm

theorem superposition (z : Trials W lo hi) {t : ℝ} (ht : t ∈ Icc 0 R) (x : Point) :
    Clock.transported hα hu B (datum n z) t x =
      ∑ i ∈ Finset.range (n+1), Schauder.amplitude z i * strip hα hu B hR n z i t x := by
  rw [← Clock.clockPassive_active hα hu B hR (datum n z) ht]
  rfl

end GsqgSingular.FiniteHistory
