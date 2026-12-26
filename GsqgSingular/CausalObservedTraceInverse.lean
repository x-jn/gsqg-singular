/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedTraceTorus
public import GsqgSingular.TerminalProfile

@[expose] public section

/-!
# All right inverses fail every positive Hölder test at the peak

Only scalar information enters the obstruction. A Hölder selection
of labels would turn initial flatness into a cubic terminal deficit.
A second-order spatial step then interpolates this bound against
C^{1,(α−1)/2}, contradicting the critical derivative failure.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap

open GsqgSingular.Quotient StrictPeak StripLimit

local instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩
variable {α P M s t : ℝ} {f z : Field} {χ : Path} {v : Velocity} {A B : ℝ → ℝ}
  (o : Outcome α P f χ v z M A B)

theorem flat_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → E} (hF : Differentiable ℝ F) {n : ℕ}
    (hd : ∀ᶠ y in 𝓝 (0:Point), ‖fderiv ℝ F y‖ ≤ ‖y‖^n) :
    ∀ᶠ x in 𝓝 (0:Point), ‖F x - F 0‖ ≤ ‖x‖^(n+1) := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp hd
  filter_upwards [closedBall_mem_nhds (0:Point) hr] with x hx
  have hb (y) (hy : y ∈ closedBall (0:Point) ‖x‖) : ‖fderiv ℝ F y‖ ≤ ‖x‖^n := by
    have hm : ‖y‖ ≤ ‖x‖ := by simpa [mem_closedBall] using hy
    have hr' : ‖x‖ ≤ r := by simpa [mem_closedBall] using hx
    exact (show ‖fderiv ℝ F y‖ ≤ ‖y‖^n from
      h (closedBall_subset_closedBall hr' hy)).trans (pow_le_pow_left₀ (norm_nonneg _) hm _)
  have he := (convex_closedBall (0:Point) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hF y) hb (mem_closedBall_self (norm_nonneg x)) (show x ∈ closedBall 0 ‖x‖ by simp)
  rwa [sub_zero,← pow_succ] at he

include o in
theorem flat_jet (n k : ℕ) (hk : 0 < k) :
    ∀ᶠ x in 𝓝 (0:Point), ‖iteratedFDeriv ℝ k f x‖ ≤ ‖x‖^n := by
  have hf := o.blowup.1.regular.1
  have h₀ (j : ℕ) (hj : 0 < j) : iteratedFDeriv ℝ j f 0 = 0 := by
    have h := (o.torus 0 ⟨le_rfl,o.blowup.2.1⟩).2.2 j hj 0
      ((project_zero_iff 0).mp (map_zero _))
    obtain ⟨r,hr,h'⟩ := exists_between o.blowup.2.1
    rwa [(solved o ⟨hr,h'⟩).initial] at h
  induction n generalizing k with
  | zero =>
    have hc := (hf.continuous_iteratedFDeriv (m := k) (by simp)).norm
    refine ((hc.tendsto (0:Point)).eventually (gt_mem_nhds
      (show ‖iteratedFDeriv ℝ k f 0‖ < 1 by rw [h₀ k hk,norm_zero]; exact zero_lt_one))).mono ?_
    exact fun x hx => (show ‖iteratedFDeriv ℝ k f x‖ < 1 from hx).le.trans_eq (pow_zero _).symm
  | succ n ih =>
    have hd := hf.differentiable_iteratedFDeriv (m := k) (by simp)
    have hb := flat_bound (n := n) hd (by
      simpa only [norm_fderiv_iteratedFDeriv] using ih (k+1) (Nat.zero_lt_succ k))
    simpa only [h₀ k hk,sub_zero] using hb

include o in
theorem flat_value (n : ℕ) : ∀ᶠ x in 𝓝 (0:Point), ‖f x - f 0‖ ≤ ‖x‖^(n+1) :=
  flat_bound (o.blowup.1.regular.1.differentiable (by simp))
    (by simpa only [norm_iteratedFDeriv_one] using flat_jet o n 1 Nat.one_pos)

theorem derivative_comparison (f : Field) (x y : Point) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ 2 * dist (gradient f x) (gradient f y) := by
  rw [dist_eq_norm]
  let D := fderiv ℝ f x - fderiv ℝ f y
  let w := gradient f x - gradient f y
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [EnergyUnique.gradient_components]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h₁ : ‖D (1,0)‖ ≤ ‖w‖ := norm_fst_le w
  have h₂ : ‖D (0,1)‖ ≤ ‖w‖ := norm_snd_le w
  refine (add_le_add (mul_le_mul (norm_fst_le u) h₁ (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le u) h₂ (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  dsimp only [w]
  ring

include o in
theorem derivative_osc (ha : 1 < α) {x y : Point} (hy : ‖y - x‖ ≤ ‖x‖^2) :
    ‖fderiv ℝ z y - fderiv ℝ z x‖ ≤ 2 * |A ((α-1)/2)| * ‖x‖^(α-1) := by
  have hβ := half_pos (sub_pos.mpr ha)
  have hβ' := half_lt_self (sub_pos.mpr ha)
  have he : (‖x‖^2) ^ ((α-1)/2) = ‖x‖^(α-1) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num; ring_nf
  have hb := (o.holder _ ⟨hβ,hβ'⟩ y x).trans (mul_le_mul
    (le_abs_self _) (Real.rpow_le_rpow dist_nonneg ((dist_eq_norm _ _).le.trans hy) hβ.le)
    (Real.rpow_nonneg dist_nonneg _) (abs_nonneg _))
  rw [he] at hb
  refine (derivative_comparison z y x).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

include o in
theorem cubic_impossible (ha : 1 < α) (hu : α ≤ 2) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ x in 𝓝 (0:Point), ‖z x - z 0‖ ≤ C * ‖x‖^3) : False := by
  apply o.critical
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp h
  let D := 2 * |A ((α-1)/2)|
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨9*C + D + 1,by positivity,min 1 (r/2),by positivity,?_⟩
  intro x hx
  have hx' := (lt_min_iff.mp hx).1.le
  have hx'' := (lt_min_iff.mp hx).2.le
  have h₀ : IsLocalMax z 0 := Eventually.of_forall o.terminal_max
  rw [h₀.fderiv_eq_zero,sub_zero]
  by_cases he : x = 0
  · rw [he,h₀.fderiv_eq_zero,norm_zero]
    positivity
  have hxpos := norm_pos_iff.mpr he
  have hd := sq_pos_of_pos hxpos
  obtain ⟨u,hu',hbig⟩ := Terminal.norm_witness (fderiv ℝ z x)
  let y := x + (‖x‖^2) • u
  have hdiff : y - x = (‖x‖^2) • u := add_sub_cancel_left _ _
  have hy : ‖y-x‖ ≤ ‖x‖^2 := by
    rw [hdiff,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le hu'
  have hy' : ‖y‖ ≤ 2*‖x‖ := by
    linarith only [norm_sub_norm_le y x,hy,pow_two ‖x‖,
      mul_le_of_le_one_right (norm_nonneg x) hx']
  have hB (q : Point) (hq : q ∈ closedBall x (‖x‖^2)) :
      ‖fderiv ℝ z q - fderiv ℝ z x‖ ≤ D * ‖x‖^(α-1) := by
    rw [mem_closedBall,dist_eq_norm] at hq
    exact derivative_osc o ha hq
  have hyb : y ∈ closedBall x (‖x‖^2) := by rwa [mem_closedBall,dist_eq_norm]
  have hrem := (convex_closedBall x (‖x‖^2)).norm_image_sub_le_of_norm_fderiv_le'
    (fun q _ => o.regular.differentiable (by simp) q) hB (mem_closedBall_self hd.le) hyb
  have hrem' := hrem.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hval (q : Point) (hq : ‖q‖ ≤ r) : ‖z q - z 0‖ ≤ C*‖q‖^3 :=
    hr' (by rwa [mem_closedBall,dist_zero_right])
  have hyval := (hval y (by linarith only [hy',hx''])).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy' 3) hC)
  have hxval := hval x (by linarith only [hx'',hr])
  have hl : ‖z y - z x‖ ≤ 9*C*‖x‖^3 := by
    have he := norm_sub_le (z y - z 0) (z x - z 0)
    rw [sub_sub_sub_cancel_right] at he
    linarith only [he,hyval,hxval]
  have hL := (norm_sub_norm_le (fderiv ℝ z x (y-x)) (z y-z x)).trans
    ((norm_sub_rev _ _).le.trans hrem')
  rw [hdiff,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hd] at hL
  have hxpow : ‖x‖ ≤ ‖x‖^(α-1) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hxpos hx' (show α-1 ≤ 1 by linarith)
  refine hbig.trans ((mul_le_mul_iff_right₀ hd).mp ?_)
  linarith only [hL,hl,mul_le_mul_of_nonneg_left hxpow
    (show 0 ≤ 9*C*‖x‖^2 by positivity),
    mul_nonneg hd.le (Real.rpow_nonneg (norm_nonneg x) (α-1))]


theorem projection_norm {x : Point} (hx : x ∈ cell) : ‖Quotient.project x‖ = ‖x‖ := by
  have h (q : ℝ) (hq : -π ≤ q) (hq' : q ≤ π) : ‖(q : Quotient.Circle)‖ = ‖q‖ := by
    rw [Real.norm_eq_abs,AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne',
      abs_of_pos Real.two_pi_pos,mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    exact abs_le.mpr ⟨hq,hq'⟩
  rw [Prod.norm_def, Prod.norm_def]
  exact congrArg₂ max (h x.1 hx.1.1 hx.2.1) (h x.2 hx.1.2 hx.2.2)

theorem representative_norm (x : Torus) : ‖rep x‖ = ‖x‖ := by
  rw [← projection_norm (rep_mem x),project_rep]

theorem tiny_chart {x : Point} (hx : ‖x‖ ≤ 1) : ‖Quotient.project x‖ = ‖x‖ := by
  apply projection_norm
  have ht : ‖x‖ ≤ π := hx.trans (by linarith [Real.pi_gt_three])
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at ht
  rw [cell,← Icc_prod_Icc]
  exact ⟨abs_le.mp ht.1,abs_le.mp ht.2⟩

/-- Arbitrarily near zero, no preimage can be chosen within a given
positive power of the final radius, even with any fixed constant. -/
theorem distant_labels (ha : 1 < α) (hu : α ≤ 2)
    (γ C : ℝ) (hγ : 0 < γ) (hC : 0 ≤ C) :
    ∃ᶠ y in 𝓝 (0:Torus), ∀ x, angular o x = y → C * ‖y‖^γ < ‖x‖ := by
  rw [Filter.Frequently]
  intro h
  have hall : ∀ᶠ y in 𝓝 (0:Torus), ∃ x, angular o x = y ∧ ‖x‖ ≤ C * ‖y‖^γ := by
    filter_upwards [h] with y hy
    push Not at hy
    exact hy
  obtain ⟨n,hn⟩ := exists_nat_gt (3/γ)
  have hnk : (3:ℝ) ≤ γ*((n+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [(div_lt_iff₀' hγ).mp hn,hγ]
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (flat_value o n)
  have ht : Tendsto (fun x : Point => C*‖x‖^γ) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x : Point => C*‖x‖^γ) :=
      continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hγ.le)
    simpa only [norm_zero,Real.zero_rpow hγ.ne',mul_zero] using hc.tendsto 0
  have hp : Tendsto Quotient.project (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using project_quotient.continuous.tendsto 0
  apply cubic_impossible o ha hu (pow_nonneg hC (n+1))
  filter_upwards [hp.eventually hall,ht.eventually (gt_mem_nhds hr),
    closedBall_mem_nhds (0:Point) zero_lt_one] with y hy hs hy'
  rw [mem_closedBall,dist_zero_right] at hy'
  obtain ⟨x,hx,hbound⟩ := hy
  rw [tiny_chart hy'] at hbound
  have hlabel : z y = f (rep x) := by
    have he := angular_transport o x
    rw [hx,descend_project o.periodic] at he
    exact he
  rw [hlabel,o.terminal_value]
  have hm : ‖rep x‖ ≤ C * ‖y‖^γ := (representative_norm x).le.trans hbound
  have hB : rep x ∈ closedBall 0 r := by
    rw [mem_closedBall,dist_zero_right]
    exact hm.trans (le_of_lt hs)
  have hd : ‖f (rep x) - f 0‖ ≤ ‖rep x‖^(n+1) := hr' hB
  refine hd.trans ((pow_le_pow_left₀ (norm_nonneg _) hm (n+1)).trans ?_)
  rw [mul_pow,← Real.rpow_mul_natCast (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC _)
  simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hy' (by norm_num) hnk

theorem inverse_not_holder (ha : 1 < α) (hu : α ≤ 2)
    (σ : Torus → Torus) (hσ : ∀ᶠ y in 𝓝 (0:Torus), angular o (σ y) = y)
    (γ C : ℝ) (hγ : 0 < γ) (hC : 0 ≤ C) :
    ¬ ∀ᶠ y in 𝓝 (0:Torus), dist (σ y) (σ 0) ≤ C * dist y 0 ^ γ := by
  intro h
  have he := (angular_fiber o _).mp hσ.self_of_nhds
  obtain ⟨y,hy,hy',hy''⟩ := ((distant_labels o ha hu γ C hγ hC).and_eventually
    (hσ.and h)).exists
  rw [he,dist_zero_right,dist_zero_right] at hy''
  exact (hy (σ y) hy').not_ge hy''

end GsqgSingular.Causal.Observed.EndMap
