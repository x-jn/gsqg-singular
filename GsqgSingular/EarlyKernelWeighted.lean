/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyKernelEnergy
public import GsqgSingular.EarlyEnergyKernel

@[expose] public section

/-!
# The regularized velocity in the weighted energy and the true equation

The commutator retains the factor d^(1-α). No derivative of the
weight enters the estimates. The velocity errors use a derivative
bound for the input and its exponentially small horizontal tail.
-/

noncomputable section
open scoped Real ContDiff

namespace GsqgSingular.EarlyKernel
open EarlyProfile EarlyEnergy
open PV.Convolution (component)
open GlobalEnergy (Word jet SupBound)

variable {α d ε A B H R M : ℝ} {x : Point} {f g a b u Ω : Field} {n : ℕ} {w : Word}

/-- Equation (ep:weightedcomm), in the characteristic convolution notation. -/
theorem weighted_commutator (ha : 1 < α) (hb : α < 2) (hε : 0 < ε)
    (hw : Weight Ω d H) (hf : Test f) (i : Bool) :
    norm₂ (Ω * (fun y => component i (conv (kc α d ε) f y)) -
      fun y => component i (conv (kc α d ε) (Ω*f) y)) ≤
      cost α * d ^ (1-α) * H * norm₂ (Ω*f) := by
  have hd := zero_lt_one.trans_le hw.scale
  rw [conv_eq_act α hd hε hf.cont, conv_eq_act α hd hε (hw.cont.mul hf.cont)]
  exact weighted_comm (kcComp_test α hd hε i) (kcComp_bound ha hb hd hε i hd)
    (kcComp_support α ε hd i) hw hf

/-- The top-order derivative passes through the regularization before
the weight is applied. -/
theorem weighted_commutator_jet (ha : 1 < α) (hb : α < 2) (hε : 0 < ε)
    (hw : Weight Ω d H) (hu : ContDiff ℝ n u) (hs : HasCompactSupport u)
    (hj : w.length ≤ n) (i : Bool) :
    norm₂ (Ω * jet 1 w (fun y => component i (conv (kc α d ε) u y)) -
      fun y => component i (conv (kc α d ε) (Ω * jet 1 w u) y)) ≤
      cost α * d ^ (1-α) * H * norm₂ (Ω * jet 1 w u) := by
  rw [jet_conv α (zero_lt_one.trans_le hw.scale) hε hu i hj]
  exact weighted_commutator ha hb hε hw (jet_test hu hs hj) i

/-- Equation (ep:weightedtop) for the sum of the two components. -/
theorem weighted_dot (ha : 1 < α) (hb : α < 2) (hε : 0 < ε)
    (hw : Weight Ω d H) (hf : Test f) (h₁ : Coefficient a B) (h₂ : Coefficient b B) :
    |wpair Ω f (fun y => a y * (conv (kc α d ε) f y).1 +
      b y * (conv (kc α d ε) f y).2)| ≤
      2 * (cost α + cost α * d ^ (1-α) * H) * B * area (Ω*f) := by
  have hd := zero_lt_one.trans_le hw.scale
  let V (i : Bool) := act (kcComp α d ε i) f
  have hc (i : Bool) : Continuous (V i) := ((kcComp_test α hd hε i).act hf).cont
  have ht {g : Field} (hg : Coefficient g B) (i : Bool) :
      |wpair Ω f (g * V i)| ≤ (cost α + cost α * d ^ (1-α) * H) * B * area (Ω*f) :=
    weighted_top (kcComp_test α hd hε i) (kc_local ha hb hd hε i).bound
      (kcComp_bound ha hb hd hε i hd) (kcComp_support α ε hd i) hw hf hg
  have he : wpair Ω f (a * V false + b * V true) =
      wpair Ω f (a * V false) + wpair Ω f (b * V true) := by
    unfold wpair
    rw [mul_add, pair_add (hf.left hw.cont) (hw.cont.mul (h₁.cont.mul (hc false)))
      (hw.cont.mul (h₂.cont.mul (hc true)))]
  change |wpair Ω f (a * (fun y => component false (conv (kc α d ε) f y)) +
      b * (fun y => component true (conv (kc α d ε) f y)))| ≤ _
  rw [conv_eq_act α hd hε hf.cont, conv_eq_act α hd hε hf.cont, he]
  exact ((abs_add_le _ _).trans (add_le_add (ht h₁ false) (ht h₂ true))).trans_eq (by ring)


/-- The two velocity defects in (ep:error), before multiplication by
the horizontal cutoff and by the transported gradient. The exponent
for the given tail may differ from the smoothing exponent. -/
theorem velocity_errors (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hu : ContDiff ℝ (n+1 : ℕ) u) (hw : w.length ≤ n)
    (hA : SupBound 1 (n+1) u A) (hB : 0 ≤ B)
    (hTail : ∀ v : Word, v.length ≤ n+1 → ∀ y : Point, R-d ≤ |y.1| →
      Real.exp H * |jet 1 v u y| ≤ B) (i : Bool) (x : Point) :
    let V := conv (kc α d (εc α M)) u
    |jet 1 w (fun y => component i (Kd α d u y - V y)) x| ≤
      4 * cost α * Real.exp (-100000*M) * A ∧
    (R ≤ |x.1| → |jet 1 w (fun y => component i (V y)) x| ≤
      2 * cost α * Real.exp (-H) * B) := by
  intro V
  have hA' := (abs_nonneg _).trans (hA [] (Nat.zero_le _) 0)
  refine ⟨error_jet_early ha hb hd hu hw hA'
    (fun b y _ => hA (b::w) (by simpa using hw) y) i, fun hx => ?_⟩
  have ht (v : Word) (hv : v.length ≤ n+1) (y : Point) (hy : R-d ≤ |y.1|) :
      |jet 1 v u y| ≤ B / Real.exp H := by
    rw [le_div_iff₀ (Real.exp_pos H), mul_comm]
    exact hTail v hv y hy
  unfold V
  rw [conv_eq_act α hd (εc_pos α M) hu.continuous]
  have he := kc_jet_tail ha hb hd (εc_pos α M) hu (w := w) (by omega)
    (A := B / Real.exp H) (by positivity) hx (ht w (by omega)) (fun b =>
      ht (b::w) (by simpa using hw)) i
  exact he.trans_eq (by rw [Real.exp_neg, div_eq_mul_inv]; ring)

end GsqgSingular.EarlyKernel
