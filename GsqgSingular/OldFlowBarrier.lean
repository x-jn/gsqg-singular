/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowPaths

@[expose] public section

/-!
# Bootstrap on the early region, including jumps

The small correction is charged by elapsed time. The force and jumps
share the same cost multiplier. Each charge is added just once.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter

structure EarlyZone (U : Velocity) (k g χ : ℝ → ℝ) (a b B E L R : ℝ) : Prop where
  upper : 0 ≤ B
  residual : 0 ≤ E
  charge : 0 ≤ L
  width : 0 ≤ R
  ac : AbsolutelyContinuousOnInterval g a b
  positive : ∀ r ∈ Icc a b, 0 < g r
  derivative : ∀ r ∈ Icc a b, HasDerivWithinAt g (χ r * g r) (Icc a b) r
  ratio : ∀ r s, a ≤ r → r ≤ s → s ≤ b → g r ≤ 2*g s
  small : ∀ r ∈ Icc a b, k r ≤ L
  bound : ∀ r ∈ Ioo a b, ∀ x : Point, ‖x‖ < R →
    |(U r x).1| ≤ B*|x.2| + E*R ∧ |(U r x).2 + 2*χ r*x.2| ≤ E*R

namespace EarlyZone
variable {U : Velocity} {k g χ d : ℝ → ℝ} {a b B E L R I u v m : ℝ}
    {X F : ℝ → Point} {x y : Point}
    (h : EarlyZone U k g χ a b B E L R)
include h

theorem squared (r s : ℝ) (har : a ≤ r) (hrs : r ≤ s) (hsb : s ≤ b) :
    g r^2 ≤ 4*g s^2 :=
  length_squared (h.positive r ⟨har,hrs.trans hsb⟩).le (h.ratio _ _ har hrs hsb)

theorem arc (p : Piece U k u v X F d)
    (hu : a ≤ u) (hv : v ≤ b) (hp : ∀ r ∈ Ico u v, ‖X r‖ < R) :
    Arc g (fun r => E*R+L*d r) B u v X := by
  have hsub := Icc_subset_Icc hu hv
  have ac := ac_sub h.ac (hsub (left_mem_Icc.mpr p.time)) (hsub (right_mem_Icc.mpr p.time))
  have hc : IntervalIntegrable (fun _ => E*R) volume u v := intervalIntegrable_const
  have hF : ∀ᵐ r, r ∈ Icc u v → normE (F r) ≤ L*d r := by
    filter_upwards [p.force,p.nonneg] with r h' h'' hr
    exact (h' hr).trans (mul_le_mul_of_nonneg_right (h.small _ (hsub hr)) (h'' hr))
  have hU : ∀ᵐ r, r ∈ Icc u v →
      |(U r (X r)).1| ≤ B*|(X r).2|+E*R ∧ |(U r (X r)).2+2*χ r*(X r).2| ≤ E*R := by
    filter_upwards [ae_interior u v] with r h' hr
    have h₁ := h' hr
    exact h.bound r ⟨hu.trans_lt h₁.1,h₁.2.trans_le hv⟩ _ (hp _ (Ioo_subset_Ico_self h₁))
  refine ⟨ac_fst p.path,(ac_square ac).fun_mul (ac_snd p.path),hc.add (p.density.const_mul L),
    p.nonneg.mono fun _ h' hr => add_nonneg (mul_nonneg h.residual h.width)
      (mul_nonneg h.charge (h' hr)),?_,?_⟩
  · filter_upwards [p.deriv,hF,hU] with r hd hf hg hr
    have dx : HasDerivAt (fun t => (X t).1) ((U r (X r)).1+(F r).1) r := by
      simpa using (hd hr).hasFDerivAt.fst.hasDerivAt
    rw [dx.deriv,← add_assoc]
    exact (abs_add_le _ _).trans (add_le_add (hg hr).1 ((normE_fst _).trans (hf hr)))
  · filter_upwards [p.deriv,hF,hU,ae_interior a b] with r hd hf hg hi hr
    have dy : HasDerivAt (fun t => (X t).2) ((U r (X r)).2+(F r).2) r := by
      simpa using (hd hr).hasFDerivAt.snd.hasDerivAt
    have h' := hi (hsub hr)
    have dg := (h.derivative _ (hsub hr)).hasDerivAt (Icc_mem_nhds h'.1 h'.2)
    have he : HasDerivAt (fun t => (g t)^2*(X t).2)
        ((g r)^2*((U r (X r)).2 + 2*χ r*(X r).2 + (F r).2)) r := by
      apply ((dg.fun_pow 2).fun_mul dy).congr_deriv
      norm_num
      ring
    rw [he.deriv,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (hg hr).2 ((normE_snd _).trans (hf hr)))) (sq_nonneg _)

theorem pre_exit (p : Piece U k u v X F d)
    (hu : a ≤ u) (hv : v ≤ b) (hp : ∀ r ∈ Ico u v, ‖X r‖ < R)
    (hi : Envelope g a b B u I (X u)) :
    Envelope g a b B v (I + ((v-u)*(E*R) + L * ∫ t in u..v, d t)) (X v) := by
  have he := (h.arc p hu hv hp).propagate ⟨hu,p.time.trans hv⟩ ⟨p.time,hv⟩ h.upper
    h.positive h.squared hi
  have hc : IntervalIntegrable (fun _ => E*R) volume u v := intervalIntegrable_const
  rw [intervalIntegral.integral_add hc (p.density.const_mul L),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,smul_eq_mul] at he
  exact he

theorem propagate (p : Reach U k u x v y m) (hu : a ≤ u) (hv : v ≤ b)
    (hI : 0 ≤ I) (hi : Envelope g a b B u I x)
    (hsmall : shearCost B (b-a) * (I + ((v-u)*(E*R) + L*m)) < R) :
    Envelope g a b B v (I + ((v-u)*(E*R) + L*m)) y := by
  have h₁ := h.charge
  have h₂ := mul_nonneg h.residual h.width
  induction p generalizing I with
  | @arc u v X F d p =>
    have hc := p.path.continuousOn
    rw [uIcc_of_le p.time] at hc
    have h₃ := h.upper
    have hab := sub_nonneg.mpr (hu.trans (p.time.trans hv))
    have hcost : 0 ≤ shearCost B (b-a) := by unfold shearCost; positivity
    have hinside : ∀ r ∈ Icc u v, ‖X r‖ < R := by
      apply stay hc.norm
      intro r hr hgood
      have pr := p.restrict le_rfl hr.1 hr.2
      have hs := h.pre_exit pr hu (hr.2.trans hv) hgood hi
      have ht : r ∈ Icc a b := ⟨hu.trans hr.1,hr.2.trans hv⟩
      refine (hs.bound ht (h.positive _ ht) h.upper
        (add_nonneg hI (add_nonneg (mul_nonneg (sub_nonneg.mpr hr.1) h₂)
          (mul_nonneg h₁ pr.mass)))).trans_lt ?_
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2 u) h₂)
          (mul_le_mul_of_nonneg_left (p.partial hr) h₁))) hcost) hsmall
    exact h.pre_exit p hu hv (fun _ hr => hinside _ (Ico_subset_Icc_self hr)) hi
  | @jump u x y m hm he =>
    rw [sub_self,zero_mul,zero_add]
    exact hi.jump h.upper hu (fun s hs => h.squared u s hu hs.1 hs.2)
      ((norm_le_normE _).trans (he.trans (mul_le_mul_of_nonneg_right
        (h.small _ ⟨hu,hv⟩) hm)))
  | @trans u v t x y z m n p q ih₁ ih₂ =>
    have h₃ := h.upper
    have hab := sub_nonneg.mpr (hu.trans (p.time.trans (q.time.trans hv)))
    have hcost : 0 ≤ shearCost B (b-a) := by unfold shearCost; positivity
    have hsplit : I + ((t-u)*(E*R)+L*(m+n)) =
        I + ((v-u)*(E*R)+L*m) + ((t-v)*(E*R)+L*n) := by ring
    rw [hsplit] at hsmall ⊢
    have hc := add_nonneg (mul_nonneg (sub_nonneg.mpr q.time) h₂) (mul_nonneg h₁ q.nonneg)
    have hpre := ih₁ hu (q.time.trans hv) hI hi
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc) hcost) hsmall)
    exact ih₂ (hu.trans p.time) hv (add_nonneg hI
      (add_nonneg (mul_nonneg (sub_nonneg.mpr p.time) h₂) (mul_nonneg h₁ p.nonneg))) hpre hsmall

end EarlyZone
end GsqgSingular.OldFlow
end
