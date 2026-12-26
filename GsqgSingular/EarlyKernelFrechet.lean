/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyKernelPV

@[expose] public section

/-!
# The local Cᵇ estimates in multilinear operator norm

The constants below do not deteriorate with the order of differentiation.
All estimates are on the plane. The derivative of order n+1 is needed
only on the closed square appearing in the conclusion of (ep:pv).
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff

namespace GsqgSingular.EarlyKernel
open PV PV.Convolution EarlyProfile

variable {α d ε A C D M : ℝ} {x : Point} {k l f : Field} {n : ℕ}

namespace LocalKernel
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Point → E}

theorem iterated_bound (hk : LocalKernel k d C) (hg : ContDiff ℝ (n+1 : ℕ) g)
    (hA : 0 ≤ A)
    (h₀ : ∀ y ∈ Metric.closedBall x d, ‖iteratedFDeriv ℝ n g y‖ ≤ A)
    (hD : ∀ y ∈ Metric.closedBall x d, ‖iteratedFDeriv ℝ (n+1) g y‖ ≤ A) :
    ‖iteratedFDeriv ℝ n (applyPV k g) x‖ ≤ C * (2*A) := by
  induction n generalizing E with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    refine hk.pointwise (by simpa using hg) hA ?_ ?_
    · exact fun y hy => by simpa only [norm_iteratedFDeriv_zero] using h₀ y hy
    · intro y hy
      have h := hD y hy
      rw [Nat.zero_add, norm_iteratedFDeriv_one] at h
      exact h.trans (by linarith)
  | succ n ih =>
    have h : ContDiff ℝ 2 g := hg.of_le (by exact_mod_cast (show 2 ≤ n+1+1 by omega))
    have he : fderiv ℝ (applyPV k g) = applyPV k (fderiv ℝ g) :=
      funext fun y => (hk.derivative h y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, he]
    refine ih (hg.fderiv_right (by simp)) ?_ ?_
    · intro y hy
      rw [norm_iteratedFDeriv_fderiv]
      exact h₀ y hy
    · intro y hy
      rw [norm_iteratedFDeriv_fderiv]
      exact hD y hy

theorem iterated_error (hk : LocalKernel k d C) (hl : LocalKernel l d D)
    (hε : 0 < ε) (hk' : Bound k ε M) (hl' : Bound l ε M)
    (he : ∀ z, ε < radius z → k z = l z)
    (hg : ContDiff ℝ (n+1 : ℕ) g) (hA : 0 ≤ A)
    (hD : ∀ y ∈ Metric.closedBall x ε, ‖iteratedFDeriv ℝ (n+1) g y‖ ≤ A) :
    ‖iteratedFDeriv ℝ n (applyPV k g - applyPV l g) x‖ ≤ (M+M) * (ε * (2*A)) := by
  induction n generalizing E with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Pi.sub_apply]
    refine hk.error hl hε hk' hl' he (by simpa using hg) hA ?_
    intro y hy
    have h := hD y hy
    rw [Nat.zero_add, norm_iteratedFDeriv_one] at h
    exact h.trans (by linarith)
  | succ n ih =>
    have h : ContDiff ℝ 2 g := hg.of_le (by exact_mod_cast (show 2 ≤ n+1+1 by omega))
    have hf : fderiv ℝ (applyPV k g - applyPV l g) =
        applyPV k (fderiv ℝ g) - applyPV l (fderiv ℝ g) :=
      funext fun y => ((hk.derivative h y).sub (hl.derivative h y)).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hf]
    refine ih (hg.fderiv_right (by simp)) ?_
    intro y hy
    rw [norm_iteratedFDeriv_fderiv]
    exact hD y hy

end LocalKernel

private theorem vector_bound {v : Point → Point} {B : ℝ} (hv : ContDiff ℝ n v)
    (h : ∀ i, ‖iteratedFDeriv ℝ n (fun y => component i (v y)) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n v x‖ ≤ B := by
  have hh := iteratedFDeriv_prodMk (x := x) (i := n) hv.fst.contDiffAt hv.snd.contDiffAt le_rfl
  change iteratedFDeriv ℝ n v x = _ at hh
  rw [hh, ContinuousMultilinearMap.opNorm_prod]
  exact max_le (h false) (h true)

theorem pv_frechet (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : ContDiff ℝ (n+1 : ℕ) f) (hA : 0 ≤ A)
    (h₀ : ∀ y ∈ Metric.closedBall x d, ‖iteratedFDeriv ℝ n f y‖ ≤ A)
    (hD : ∀ y ∈ Metric.closedBall x d, ‖iteratedFDeriv ℝ (n+1) f y‖ ≤ A) :
    ‖iteratedFDeriv ℝ n (conv (kc α d ε) f) x‖ +
      ‖iteratedFDeriv ℝ n (Kd α d f) x‖ ≤ 4 * cost α * A := by
  have hc : ContDiff ℝ n (conv (kc α d ε) f) :=
    (conv_smooth α hd hε hf.continuous).of_le (by simp)
  have hl : ‖iteratedFDeriv ℝ n (conv (kc α d ε) f) x‖ ≤ cost α * (2*A) := by
    apply vector_bound hc
    intro i
    rw [conv_eq_action α hd hε hf.continuous]
    exact (kc_local ha hb hd hε i).iterated_bound hf hA h₀ hD
  have hr : ‖iteratedFDeriv ℝ n (Kd α d f) x‖ ≤ cost α * (2*A) := by
    apply vector_bound (Kd_regular ha hb hd hf)
    intro i
    simp only [Kd_component]
    exact (kd_local ha hb hd i).iterated_bound hf hA h₀ hD
  exact (add_le_add hl hr).trans_eq (by ring)

theorem error_frechet (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : ContDiff ℝ (n+1 : ℕ) f) (hA : 0 ≤ A)
    (hD : ∀ y ∈ Metric.closedBall x ε, ‖iteratedFDeriv ℝ (n+1) f y‖ ≤ A) :
    ‖iteratedFDeriv ℝ n (Kd α d f - conv (kc α d ε) f) x‖ ≤
      4 * cost α * ε ^ (2-α) * A := by
  have hc : ContDiff ℝ n (conv (kc α d ε) f) :=
    (conv_smooth α hd hε hf.continuous).of_le (by simp)
  apply vector_bound ((Kd_regular ha hb hd hf).sub hc)
  intro i
  have he : (fun y => component i (Kd α d f y - conv (kc α d ε) f y)) =
      action (kdComp α d i) f - action (kcComp α d ε i) f := by
    rw [← conv_eq_action α hd hε hf.continuous]
    cases i <;> rfl
  rw [he]
  have h := (kd_local ha hb hd i).iterated_error (kc_local ha hb hd hε i)
    hε (kdComp_bound ha hb hd i hε) (kcComp_bound ha hb hd hε i hε)
    (fun _ hz => (kcComp_eq_kdComp ha d hε i hz).symm) hf hA hD
  exact h.trans_eq (by
    rw [show 2-α = 1-α+1 by ring, Real.rpow_add_one hε.ne']
    ring)

end GsqgSingular.EarlyKernel
