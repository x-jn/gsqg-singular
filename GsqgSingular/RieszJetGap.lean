/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszJetImage
public import GsqgSingular.RieszProfileEquation

@[expose] public section

/-!
# The normalized diagonal multiplier on the two active strips

Both signs of the frequency and of the nonzero real shift are allowed.
The length threshold is independent of the vertical order.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz
open Band (Bump Scales density)
open Horizontal Horizontal.VerticalJet

variable {α L R ε u v k ζ : ℝ} {φ : ℝ → ℝ}

def RegularLength (φ : ℝ → ℝ) (α R ε L : ℝ) : Prop :=
  10*π < L ∧ ∀ z ∈ domain ε, Band.gap (α-1) R / 2 ≤ |shear φ α L z|

theorem regularLength_eventually (s : Scales (α-1) R ε) (p : Bump ε φ) :
    ∀ᶠ L in atTop, RegularLength φ α R ε L := by
  have ha : 1 < α := by linarith [s.exponent.1]
  have hu : α < 2 := by linarith [s.exponent.2]
  have hp := p.probability
  have hg := half_pos s.gap_pos
  filter_upwards [eventually_gt_atTop (10*π),(imageCost_limit ha).eventually
    (gt_mem_nhds hg)] with L hL h
  refine ⟨hL,fun z hz => ?_⟩
  have h₁ := Band.shear_domain_gap s p.profile (le_refl 0) hz
  rw [zero_mul,add_zero] at h₁
  have h₂ := shearError_bound ha hu (by linarith [s.thin] : ε ≤ 1/4) p.profile hL
    (y:=z) (by linarith [s.domain_abs hz]) 0
  simp only [iteratedDeriv_zero] at h₂
  have hm := modeConstant_pos ha hu
  have hL' : 0 < L := by linarith [pi_pos]
  have h₃ : |shear φ α L z - Band.U (density φ) (α-1) z| ≤ imageCost α L := by
    refine (le_add_of_nonneg_right (abs_nonneg _)).trans (h₂.trans ?_)
    exact le_add_of_nonneg_right (by positivity)
  have h₄ := abs_sub_abs_le_abs_sub (Band.U (density φ) (α-1) z) (shear φ α L z)
  rw [abs_sub_comm (Band.U _ _ _)] at h₄
  linarith only [h,h₁,h₃,h₄]

theorem both_shear_price (s : Scales (α-1) R ε) (p : Bump ε φ) (m : ℕ) :
    ∃ A > 0, ∀ L, 10*π < L → ∀ j ≤ m, ∀ z ∈ domain ε,
      |iteratedDeriv j (shear φ α L) z| ≤ A := by
  have hp := p.probability
  obtain ⟨A,hA,h⟩ := shear_price s p m
  refine ⟨A,hA,fun L hL j hj z hz => ?_⟩
  rcases hz with hz|hz
  · have hz' : -z ∈ Band.I ε := ⟨by linarith [hz.2],by linarith [hz.1]⟩
    have he : (fun y => shear φ α L (-y)) = -shear φ α L :=
      funext fun y => periodicU_odd _ _ _ _
    have hh := congrArg (fun c : ℝ => |c|) (iteratedDeriv_comp_neg j (shear φ α L) z)
    simp only [he,iteratedDeriv_neg,abs_neg,smul_eq_mul,abs_mul,abs_pow,
      abs_one,one_pow,one_mul] at hh
    exact hh.trans_le (h L hL j hj _ hz')
  exact h L hL j hj z hz

def divisor (φ : ℝ → ℝ) (α L u v z : ℝ) :=
  (u:ℂ) + Complex.I * (v:ℂ) * (shear φ α L z:ℂ)

def divisorGap (α R : ℝ) := min 1 (Band.gap (α-1) R/2) / 2

theorem divisorGap_pos (s : Scales (α-1) R ε) : 0 < divisorGap α R :=
  half_pos (lt_min zero_lt_one (half_pos s.gap_pos))

theorem divisor_ne (φ : ℝ → ℝ) (α L : ℝ) (hu : u ≠ 0) (v z : ℝ) :
    divisor φ α L u v z ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp [divisor,Complex.mul_re,Complex.mul_im] at hh
  exact hu hh

theorem divisor_lower (hL : RegularLength φ α R ε L) (he : |u|+|v|=1)
    (z : ℝ) (hz : z ∈ domain ε) :
    divisorGap α R ≤ ‖divisor φ α L u v z‖ := by
  unfold divisorGap
  rcases le_or_gt (1/2) |u| with h|h
  · have hr := Complex.abs_re_le_norm (divisor φ α L u v z)
    rw [show (divisor φ α L u v z).re = u by simp [divisor,Complex.mul_re,Complex.mul_im]] at hr
    exact (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans (h.trans hr)
  have hi := Complex.abs_im_le_norm (divisor φ α L u v z)
  rw [show (divisor φ α L u v z).im = v*shear φ α L z by
    simp [divisor,Complex.mul_im,Complex.mul_re],abs_mul] at hi
  have h₁ := div_le_div_of_nonneg_right
    (min_le_right (1:ℝ) (Band.gap (α-1) R/2)) (by norm_num : (0:ℝ) ≤ 2)
  refine h₁.trans (le_trans ?_ hi)
  linarith only [hL.2 z hz,mul_le_mul_of_nonneg_right (show 1/2 ≤ |v| by linarith)
    (abs_nonneg (shear φ α L z))]

theorem divisor_smooth (s : Scales (α-1) R ε) (p : Bump ε φ)
    (hL : 10*π < L) (u v : ℝ) : ContDiff ℝ ∞ (divisor φ α L u v) := by
  have ha : 1 < α := by linarith [s.exponent.1]
  have hu : α < 2 := by linarith [s.exponent.2]
  have hL' : 10 < L := by linarith [two_le_pi]
  have hd : 0 < 2*π/L := div_pos two_pi_pos (by linarith)
  have hU := shear_smooth ha hu hL' hd (div_mul_cancel₀ _ (by linarith)) s.thin p
  exact contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hU))

theorem divisor_price (s : Scales (α-1) R ε) (p : Bump ε φ) (m : ℕ) :
    ∃ A > 0, ∀ L, 10*π < L → ∀ u v : ℝ, |u|+|v|=1 → ∀ j ∈ Ioc 0 m, ∀ z ∈ domain ε,
      ‖iteratedDeriv j (divisor φ α L u v) z‖ ≤ A := by
  obtain ⟨A,hA,h⟩ := both_shear_price s p m
  refine ⟨A,hA,fun L hL u v he j hj z hz => ?_⟩
  have ha : 1 < α := by linarith [s.exponent.1]
  have hu : α < 2 := by linarith [s.exponent.2]
  have hL' : 10 < L := by linarith [two_le_pi]
  have hd : 0 < 2*π/L := div_pos two_pi_pos (by linarith)
  have hU := shear_smooth ha hu hL' hd (div_mul_cancel₀ _ (by linarith)) s.thin p
  have h₁ (i : ℕ) : iteratedDeriv i (fun x => (shear φ α L x:ℂ)) =
      fun x => Complex.ofReal (iteratedDeriv i (shear φ α L) x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
      exact funext fun x => (hU.differentiable_iteratedDeriv i (by simp) x).hasDerivAt.ofReal_comp.deriv
  unfold divisor
  rw [iteratedDeriv_const_add hj.1,iteratedDeriv_const_mul_field,h₁,norm_mul,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [abs_nonneg u])).trans (h _ hL j hj.2 z hz)

end GsqgSingular.Riesz
