/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyKernelPV
public import GsqgSingular.EarlyEnergyJets

@[expose] public section

/-!
# Coordinate derivatives of the two early velocities

The statements use the ordered coordinate words of GlobalEnergy, with
no periodicity or global derivative bounds. All orders are finite.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff

namespace GsqgSingular.EarlyKernel
open PV PV.Convolution EarlyProfile
open GlobalEnergy (Word jet step axis)
open EarlyEnergy (Test act jet_reg jet_cont)

variable {α d ε A M : ℝ} {x : Point} {k f : Field} {n : ℕ} {w : Word}

theorem kcComp_test (α : ℝ) (hd : 0 < d) (hε : 0 < ε) (i : Bool) :
    Test (kcComp α d ε i) :=
  ⟨(kcComp_smooth α d hε i).continuous, kcComp_compact α ε hd i⟩

theorem kcComp_large (ha : 1 < α) (hb : α < 2) (hd : 1 ≤ d) (hε : 0 < ε) (i : Bool) :
    Bound (kcComp α d ε i) d (cost α) := by
  have hp := zero_lt_one.trans_le hd
  have h := kcComp_bound ha hb hp hε i hp
  refine ⟨h.measurable, h.odd, h.integrable, h.mass.trans ?_⟩
  exact mul_le_of_le_one_right (cost_pos ha).le
    (Real.rpow_le_one_of_one_le_of_nonpos hd (sub_nonpos.mpr ha.le))

theorem conv_eq_act (α : ℝ) (hd : 0 < d) (hε : 0 < ε) (hf : Continuous f)
    (i : Bool) :
    (fun x => component i (conv (kc α d ε) f x)) = act (kcComp α d ε i) f :=
  conv_component α hd hε hf i

theorem act_jet (hk : Test k) (hf : ContDiff ℝ n f) (hw : w.length ≤ n) :
    jet 1 w (act k f) = act k (jet 1 w f) :=
  plain_jet hk.cont hk.compact hf hw

theorem act_smooth (α : ℝ) (hd : 0 < d) (hε : 0 < ε) (hf : Continuous f)
    (i : Bool) : ContDiff ℝ ∞ (act (kcComp α d ε i) f) :=
  plain_smooth (kcComp_smooth α d hε i) (kcComp_compact α ε hd i) hf

theorem jet_conv (α : ℝ) (hd : 0 < d) (hε : 0 < ε) (hf : ContDiff ℝ n f)
    (i : Bool) (hw : w.length ≤ n) :
    jet 1 w (fun x => component i (conv (kc α d ε) f x)) =
      fun x => component i (conv (kc α d ε) (jet 1 w f) x) :=
  conv_jet_input α hd hε hf i hw (jet_cont hf hw)

theorem jet_c1 (hf : ContDiff ℝ n f) (hw : w.length < n) :
    ContDiff ℝ 1 (jet 1 w f) := by
  simpa only [Nat.cast_one] using jet_reg hf (m := 1) (w := w) (by omega)

theorem kd_jet_bound (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ n f) (hw : w.length < n) (hA : 0 ≤ A)
    (h₀ : ∀ y, ‖x-y‖ ≤ d → |jet 1 w f y| ≤ A)
    (hD : ∀ b y, ‖x-y‖ ≤ d → |jet 1 (b::w) f y| ≤ A) (i : Bool) :
    |jet 1 w (fun y => component i (Kd α d f y)) x| ≤ cost α * (2*A) := by
  rw [Kd_jet ha hb hd hf i hw]
  change |component i (Kd α d (jet 1 w f) x)| ≤ _
  rw [Kd_component]
  exact (kd_local ha hb hd i).action_bound (jet_c1 hf hw) hA h₀ hD

theorem kc_jet_bound (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : ContDiff ℝ n f) (hw : w.length < n) (hA : 0 ≤ A)
    (h₀ : ∀ y, ‖x-y‖ ≤ d → |jet 1 w f y| ≤ A)
    (hD : ∀ b y, ‖x-y‖ ≤ d → |jet 1 (b::w) f y| ≤ A) (i : Bool) :
    |jet 1 w (act (kcComp α d ε i) f) x| ≤ cost α * (2*A) := by
  rw [← conv_eq_act α hd hε hf.continuous, jet_conv α hd hε hf i hw.le]
  change |component i (conv (kc α d ε) (jet 1 w f) x)| ≤ _
  rw [congrFun (conv_eq_action α hd hε (jet_cont hf hw.le) i) x]
  exact (kc_local ha hb hd hε i).action_bound (jet_c1 hf hw) hA h₀ hD

/-- The first line of (ep:pv), one arbitrary ordered partial at a time. -/
theorem pv_jet (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : ContDiff ℝ n f) (hw : w.length < n) (hA : 0 ≤ A)
    (h₀ : ∀ y, ‖x-y‖ ≤ d → |jet 1 w f y| ≤ A)
    (hD : ∀ b y, ‖x-y‖ ≤ d → |jet 1 (b::w) f y| ≤ A) (i : Bool) :
    |jet 1 w (fun y => component i (conv (kc α d ε) f y)) x| +
    |jet 1 w (fun y => component i (Kd α d f y)) x| ≤ 4 * cost α * A := by
  rw [conv_eq_act α hd hε hf.continuous]
  exact (add_le_add (kc_jet_bound ha hb hd hε hf hw hA h₀ hD i)
    (kd_jet_bound ha hb hd hf hw hA h₀ hD i)).trans_eq (by ring)

/-- The second line of (ep:pv) costs only derivatives on the smaller
closed square. No zeroth order term survives the cancellation. -/
theorem error_jet (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : ContDiff ℝ n f) (hw : w.length < n) (hA : 0 ≤ A)
    (hD : ∀ b y, ‖x-y‖ ≤ ε → |jet 1 (b::w) f y| ≤ A) (i : Bool) :
    |jet 1 w (fun y => component i (Kd α d f y)) x -
      jet 1 w (fun y => component i (conv (kc α d ε) f y)) x| ≤
      4 * cost α * ε ^ (2-α) * A := by
  rw [Kd_jet ha hb hd hf i hw, jet_conv α hd hε hf i hw.le]
  exact error_component ha hb hd hε (jet_c1 hf hw) hA hD i

theorem error_jet_sub (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : ContDiff ℝ (n+1 : ℕ) f) (hw : w.length ≤ n) (hA : 0 ≤ A)
    (hD : ∀ b y, ‖x-y‖ ≤ ε → |jet 1 (b::w) f y| ≤ A) (i : Bool) :
    |jet 1 w (fun y => component i (Kd α d f y - conv (kc α d ε) f y)) x| ≤
      4 * cost α * ε ^ (2-α) * A := by
  have he : (fun y => component i (Kd α d f y - conv (kc α d ε) f y)) =
      (fun y => component i (Kd α d f y)) - fun y => component i (conv (kc α d ε) f y) := by
    cases i <;> rfl
  have hreg : ContDiff ℝ n (fun y => component i (Kd α d f y)) := by
    cases i
    · exact (Kd_regular ha hb hd hf).fst
    · exact (Kd_regular ha hb hd hf).snd
  have hs : ContDiff ℝ n (fun y => component i (conv (kc α d ε) f y)) := by
    rw [conv_eq_act α hd hε hf.continuous]
    exact (act_smooth α hd hε hf.continuous i).of_le (by simp)
  rw [he, EarlyEnergy.jet_sub hreg hs hw, Pi.sub_apply]
  exact error_jet ha hb hd hε hf (by omega) hA hD i

theorem error_jet_early (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ (n+1 : ℕ) f) (hw : w.length ≤ n) (hA : 0 ≤ A)
    (hD : ∀ b y, ‖x-y‖ ≤ εc α M → |jet 1 (b::w) f y| ≤ A) (i : Bool) :
    |jet 1 w (fun y => component i (Kd α d f y - conv (kc α d (εc α M)) f y)) x| ≤
      4 * cost α * Real.exp (-100000 * M) * A := by
  rw [← εc_power hb]
  exact error_jet_sub ha hb hd (εc_pos α M) hf hw hA hD i

/-- At a point in the horizontal tail it is enough to know the input
one square-width inward. -/
theorem kc_jet_tail (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : ContDiff ℝ n f) (hw : w.length < n) (hA : 0 ≤ A)
    {R : ℝ} (hx : R ≤ |x.1|)
    (h₀ : ∀ y : Point, R-d ≤ |y.1| → |jet 1 w f y| ≤ A)
    (hD : ∀ b (y : Point), R-d ≤ |y.1| → |jet 1 (b::w) f y| ≤ A) (i : Bool) :
    |jet 1 w (act (kcComp α d ε i) f) x| ≤ cost α * (2*A) := by
  have h (y : Point) (hy : ‖x-y‖ ≤ d) : R-d ≤ |y.1| := by
    have hp := (norm_fst_le (x-y)).trans hy
    rw [Real.norm_eq_abs, Prod.fst_sub] at hp
    linarith [abs_sub_abs_le_abs_sub x.1 y.1]
  exact kc_jet_bound ha hb hd hε hf hw hA (fun y hy => h₀ y (h y hy))
    (fun b y hy => hD b y (h y hy)) i

/-- Uniform Cᵇ bounds through order n on both velocities and their
difference, using the same ordered words as the energy. -/
theorem pv_supBound (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : ContDiff ℝ (n+1 : ℕ) f) (hA : GlobalEnergy.SupBound 1 (n+1) f A) (i : Bool) :
    GlobalEnergy.SupBound 1 n (fun y => component i (Kd α d f y)) (cost α * (2*A)) ∧
    GlobalEnergy.SupBound 1 n (fun y => component i (conv (kc α d ε) f y)) (cost α * (2*A)) ∧
    GlobalEnergy.SupBound 1 n (fun y => component i (Kd α d f y - conv (kc α d ε) f y))
      (4 * cost α * ε ^ (2-α) * A) := by
  have hA' := (abs_nonneg _).trans (hA [] (Nat.zero_le _) 0)
  have hD (w : Word) (hw : w.length ≤ n) (b : Bool) :
      ∀ y, |jet 1 (b::w) f y| ≤ A := hA (b::w) (by simpa using hw)
  refine ⟨fun w hw x => ?_, fun w hw x => ?_, fun w hw x => ?_⟩
  · exact kd_jet_bound ha hb hd hf (by omega) hA' (fun y _ => hA w (by omega) y)
      (fun b y _ => hD w hw b y) i
  · rw [conv_eq_act α hd hε hf.continuous]
    exact kc_jet_bound ha hb hd hε hf (by omega) hA' (fun y _ => hA w (by omega) y)
      (fun b y _ => hD w hw b y) i
  · exact error_jet_sub ha hb hd hε hf hw hA' (fun b y _ => hD w hw b y) i

/-- The true local field is incompressible even for nonperiodic inputs. -/
theorem Kd_divergence (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hf : ContDiff ℝ 2 f) :
    FourierDeriv.divergence (Kd α d f) = 0 := by
  have he (i : Bool) (x : Point) :
      fderiv ℝ (action (kdComp α d i) f) x (axis i) =
        (if i then 1 else -1) *
          ∫ z, (outer d * green α) z * step 1 (!i) (step 1 i f) (x-z) := by
    have hi : ContDiff ℝ 1 (step 1 i f) :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have h := congrFun ((kd_local ha hb hd i).action_step hf i) x
    rw [GlobalEnergy.step_apply, one_mul, kdComp, outer,
      square_integral ha hb zero_lt_one hd (O := .id ℝ Point) (fun _ => rfl) hi] at h
    simpa only [kdComp, outer, GlobalEnergy.step_apply, one_mul, Real.one_rpow, mul_one] using h
  have hc := EarlyEnergy.step_comm hf true false
  funext x
  change fderiv ℝ (action (kdComp α d false) f) x (axis false) +
    fderiv ℝ (action (kdComp α d true) f) x (axis true) = 0
  rw [he false, he true]
  simp [hc]

end GsqgSingular.EarlyKernel
