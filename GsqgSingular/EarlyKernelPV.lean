/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyKernelBounds
public import GsqgSingular.EarlyKernelAction
public import GsqgSingular.EarlyKernelPlain

@[expose] public section

/-!
# Local principal value estimates for the regularized early equation

This is (ep:pv) on the plane. The closed square of radius d controls the
two velocities separately. The smaller square of radius ε controls
their difference, using only the first derivatives there.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology

namespace GsqgSingular.EarlyKernel
open PV PV.Convolution EarlyProfile
open GlobalEnergy (Word step jet axis)

variable {α d ε A M : ℝ} {x : Point} {f g : Field} {n : ℕ}

def εc (α M : ℝ) : ℝ := Real.exp (-100000 * M / (2-α))

theorem εc_pos (α M : ℝ) : 0 < εc α M := Real.exp_pos _

theorem εc_le (hb : α < 2) (hM : 0 ≤ M) : εc α M ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hM) (sub_nonneg.mpr hb.le))

theorem εc_power (hb : α < 2) (M : ℝ) :
    εc α M ^ (2-α) = Real.exp (-100000 * M) := by
  rw [εc, ← Real.exp_mul, div_mul_cancel₀ _ (sub_pos.mpr hb).ne']

theorem kc_local (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (i : Bool) : LocalKernel (kcComp α d ε i) d (cost α) :=
  ⟨hd, by simpa using kcComp_bound ha hb hd hε i zero_lt_one, kcComp_support α ε hd i⟩

theorem kd_local (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (i : Bool) : LocalKernel (kdComp α d i) d (cost α) :=
  ⟨hd, by simpa using kdComp_bound ha hb hd i zero_lt_one, kdComp_support α hd i⟩

theorem Kd_odd (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (he : ∀ y, f (-y) = f y)
    (x : Point) : Kd α d f (-x) = -Kd α d f x :=
  square_odd ha hb hd (fun _ => rfl) he x

theorem Kd_add (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Kd α d (f+g) = Kd α d f + Kd α d g := by
  funext x
  exact Prod.ext (congrFun ((kd_local ha hb hd false).action_add hf hg) x)
    (congrFun ((kd_local ha hb hd true).action_add hf hg) x)

theorem Kd_regular (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ (n+1 : ℕ) f) : ContDiff ℝ n (Kd α d f) :=
  ((kd_local ha hb hd false).regular hf).prodMk ((kd_local ha hb hd true).regular hf)

theorem conv_smooth (α : ℝ) (hd : 0 < d) (hε : 0 < ε) (hf : Continuous f) :
    ContDiff ℝ ∞ (conv (kc α d ε) f) := by
  have h (i : Bool) : ContDiff ℝ ∞ (fun x => component i (conv (kc α d ε) f x)) := by
    rw [conv_component α hd hε hf]
    exact plain_smooth (kcComp_smooth α d hε i) (kcComp_compact α ε hd i) hf
  exact (h false).prodMk (h true)

/-- Equivalently, take as many spatial derivatives as are available
on the input of the regularized convolution. -/
theorem conv_jet_input (α : ℝ) (hd : 0 < d) (hε : 0 < ε) (hf : ContDiff ℝ n f)
    (i : Bool) {w : Word} (hw : w.length ≤ n) (hc : Continuous (jet 1 w f)) :
    jet 1 w (fun x => component i (conv (kc α d ε) f x)) =
      fun x => component i (conv (kc α d ε) (jet 1 w f) x) := by
  rw [conv_jet α hd hε hf i hw, conv_component α hd hε hc]

theorem Kd_jet (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hf : ContDiff ℝ n f)
    (i : Bool) {w : Word} (hw : w.length < n) :
    jet 1 w (fun x => component i (Kd α d f x)) =
      fun x => component i (Kd α d (jet 1 w f) x) := by
  simp only [Kd_component]
  exact (kd_local ha hb hd i).action_jet hf hw

theorem Kd_pointwise (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ 1 f) (hA : 0 ≤ A)
    (h₀ : ∀ y, ‖x-y‖ ≤ d → |f y| ≤ A)
    (hD : ∀ i y, ‖x-y‖ ≤ d → |step 1 i f y| ≤ A) :
    ‖Kd α d f x‖ ≤ cost α * (2*A) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le ((kd_local ha hb hd false).action_bound hf hA h₀ hD)
    ((kd_local ha hb hd true).action_bound hf hA h₀ hD)

theorem conv_pointwise (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : ContDiff ℝ 1 f) (hA : 0 ≤ A)
    (h₀ : ∀ y, ‖x-y‖ ≤ d → |f y| ≤ A)
    (hD : ∀ i y, ‖x-y‖ ≤ d → |step 1 i f y| ≤ A) :
    ‖conv (kc α d ε) f x‖ ≤ cost α * (2*A) := by
  have h (i : Bool) : |component i (conv (kc α d ε) f x)| ≤ cost α * (2*A) := by
    rw [congrFun (conv_eq_action α hd hε hf.continuous i) x]
    exact (kc_local ha hb hd hε i).action_bound hf hA h₀ hD
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (h false) (h true)

theorem error_component (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : ContDiff ℝ 1 f) (hA : 0 ≤ A)
    (hD : ∀ i y, ‖x-y‖ ≤ ε → |step 1 i f y| ≤ A) (i : Bool) :
    |component i (Kd α d f x) - component i (conv (kc α d ε) f x)| ≤
      4 * cost α * ε ^ (2-α) * A := by
  rw [Kd_component, congrFun (conv_eq_action α hd hε hf.continuous i) x]
  have h := (kd_local ha hb hd i).action_error (kc_local ha hb hd hε i)
    hε (kdComp_bound ha hb hd i hε) (kcComp_bound ha hb hd hε i hε)
    (fun _ hz => (kcComp_eq_kdComp ha d hε i hz).symm) hf hA hD
  exact h.trans_eq (by
    rw [show 2-α = 1-α+1 by ring, Real.rpow_add_one hε.ne']
    ring)

theorem error_pointwise (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : ContDiff ℝ 1 f) (hA : 0 ≤ A)
    (hD : ∀ i y, ‖x-y‖ ≤ ε → |step 1 i f y| ≤ A) :
    ‖Kd α d f x - conv (kc α d ε) f x‖ ≤ 4 * cost α * ε ^ (2-α) * A := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (error_component ha hb hd hε hf hA hD false)
    (error_component ha hb hd hε hf hA hD true)

end GsqgSingular.EarlyKernel
