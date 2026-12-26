/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetBoth
public import GsqgSingular.HyperplaneClock
public import GsqgSingular.LateGraphWork

@[expose] public section

/-!
# Applying the extraction estimate on the moving clock

The evolution bounds imply the horizontal scale estimates on the
two closed time windows. The moving work norm uses the actual
radius and the exact allowance, including the common endpoint.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet Set StripTimes
open LateGraph (Moving)
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512

variable {m : ℕ} {ε K R c l E L : ℝ} {lam B : ℝ → ℝ}
    {err : ℝ → ℝ → ℝ → ℝ → ℂ} {G : Grid}

theorem clock_bounds (P : Moving)
    (h : TimeChange.Evolution P.a (q l) P.S P.f E lam B)
    (hf : P.f ≤ R) (hr : P.r₀ ≤ start l) (hg : c * nextScale l ≤ P.h * P.S) :
    Continuous (fun t : P.Time => lam t) ∧
    Continuous (fun t : P.Time => P.r t) ∧
    ∀ t : P.Time, 0 ≤ lam t ∧ lam t ≤ q l ^ (⌈E⌉₊:ℝ) ∧
      P.r t ≤ start l ∧ (P.r t ≤ edge c l ∨ lam t ≤ R+1) := by
  obtain ⟨_,_,hx,_⟩ := h.lip
  refine ⟨continuousOn_iff_continuous_domRestrict.mp hx.continuousOn,?_,?_⟩
  · unfold Moving.r Propagator.amplitude
    fun_prop
  intro t
  obtain ⟨hu,hv⟩ := h.pos t t.property
  refine ⟨hu.le,?_,(Propagator.amplitude_le P.rpos.le P.growth t.property.2).trans hr,?_⟩
  · rw [Real.rpow_natCast]
    exact (le_add_of_nonneg_right hv.le).trans
      (Hyperplane.clock_bound h (q_ge_one l) P.Spos.le t t.property)
  rcases le_total (t:ℝ) (-P.S) with ht|ht
  · left
    refine (P.r_mono ht).trans (mul_le_mul hr
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (P.rpos.le.trans hr))
    rw [mul_neg,neg_mul]
    exact neg_le_neg hg
  right
  have ht' := h.terminal t ⟨by linarith only [ht,P.Spos],t.property.2⟩
  have hh : q l ^ (-(1/2):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (q_ge_one l) (by norm_num)
  linarith only [hf,hv,ht',hh,le_abs_self (lam t-P.f)]

set_option maxHeartbeats 670000 in
theorem moving_work (P : Moving)
    (h : TimeChange.Evolution P.a (q l) P.S P.f E lam B)
    (hf : P.f ≤ R) (hr : P.r₀ ≤ start l) (hg : c * nextScale l ≤ P.h * P.S)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hK : 0 ≤ K)
    (he : ∀ u v : P.Time → ℝ, (∀ t, 0 ≤ u t) → (∀ t, 0 < v t) →
      ((∀ t, v t ≤ edge c l ∧ u t ≤ q l ^ (⌈E⌉₊:ℝ)) ∨
       (∀ t, v t ≤ start l ∧ u t ≤ R+1)) →
      UniformError G m m K (R/16) ε u v err L) :
    ∃ U : P.Paths G K (domain ε) m, ‖U‖ ≤ 2*L ∧ P.workMass U ≤ 4*L ∧
      ∀ (t : P.Time) x (y : domain ε), workValue U x t y =
        err (lam t) (P.r t) x y := by
  let : Nonempty P.Time := Moving.time_nonempty P
  obtain ⟨hsc,hrc,hh⟩ := clock_bounds P h hf hr hg
  have hX : 0 < edge c l := mul_pos (P.rpos.trans_le hr) (Real.exp_pos _)
  have hΩ : 1 ≤ R+1 := le_add_of_nonneg_left (P.fpos.le.trans hf)
  have hρ (t : P.Time) : P.W.ρ t ≤ R/16 :=
    (P.radius_bounds t).2.trans (div_le_div_of_nonneg_right hf (by norm_num))
  have hw (t : P.Time) : P.r t ≤ P.W.w t := P.r_mono (le_max_left _ _)
  obtain ⟨U,hU,hv⟩ := two_clocks h₀ hε hX hΩ hK hρ (fun _ => le_rfl)
    (fun t => (hh t).1) (fun t => P.r_pos t) hw hsc hrc
    (fun t => (hh t).2.1) (fun t => (hh t).2.2.1) (fun t => (hh t).2.2.2) he
  exact ⟨U,hU,(P.workMass_compare U).2.trans (by linarith only [hU]),hv⟩

end GsqgSingular.PacketBudget
