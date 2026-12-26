/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetNonlinear
public import GsqgSingular.PacketBudgetGridDerivative

@[expose] public section

/-!
# The window in the displacement estimate

The translated first moment controls the variation of every cutoff
power. This argument uses the actual frequency scale only once,
independently of the order of the vertical norm.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory

variable {B ω Ω K ρ Δ ε : ℝ} {G : Grid} {a j m : ℕ}
    {C : ℤ → ℂ} {η : ℝ → ℂ}

def regularMask (B : ℝ) (η : ℝ → ℂ) :=
  Measurable η ∧
    (∀ n : ℕ, ∀ x, ‖η x ^ n‖ ≤ (2*B)^n) ∧
    ∀ n : ℕ, ∀ x r : ℝ, ‖η (x-r)^n - η x^n‖ ≤ (2*B)^n * |r|

theorem regular_frozen (hB : 0 ≤ B) (h : regularMask B η) (t : ℝ) :
    regularMask B (fun _ => η t) :=
  ⟨measurable_const,fun n _ => h.2.1 n t,fun n _ r => by rw [sub_self,norm_zero]; positivity⟩

theorem regular_expansion (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΔ : 1 ≤ Δ)
    (hc : Summable (windowCost G a K ρ C)) (hb : ∑' k, windowCost G a K ρ C k ≤ B)
    (hc' : Summable (windowCost G a K ρ (freqWindow G C)))
    (hb' : ∑' k, windowCost G a K ρ (freqWindow G C) k ≤ B/Δ) :
    regularMask B (expansion G C) := by
  have hB : 0 ≤ B := (tsum_nonneg (windowCost_nonneg _ _ _ _ _)).trans hb
  refine ⟨?_,?_,?_⟩
  · unfold expansion
    refine Measurable.tsum fun n => ?_
    unfold GraphKernel.phase
    fun_prop
  · intro n x
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((expansion_le hK hρ hc hb x).trans (by linarith)) _
  · intro n x r
    obtain ⟨hs,h₁,h₂⟩ := cutoff_translate hK hρ (zero_lt_one.trans_le hΔ) zero_le_one
      hc hb hc' hb' (fun _ => rfl) n r
    have he := (hs x).tsum_eq
    rw [one_mul r] at he h₁ h₂
    rw [mul_one] at h₂
    rw [← he]
    exact expansion_le hK hρ h₁ (h₂.trans (div_le_self (by positivity) hΔ)) x

def pureSlot (k : ℝ) (u : Jet (domain ε) m) (x y : ℝ) :=
  GraphKernel.phase (k*x) * value 0 u y

theorem pureSlot_bound (hω : 0 ≤ ω) (k : ℝ) (u : Jet (domain ε) m) (x y : ℝ) :
    ‖pureSlot k u x y‖ ≤ A ω k u := by
  rw [pureSlot,norm_mul,GraphKernel.norm_phase,one_mul]
  simpa only [pow_zero,one_mul] using value_le_A hω k u (i := 0) (h := 0) (Nat.zero_le m) y

theorem slot_jump (hB : 0 ≤ B) (hη : regularMask B η) (hω : 0 ≤ ω)
    (hΩ : 1 ≤ Ω) (h : ω ≤ Ω) (hε : ε ≤ 1/10) (hm : 0 < m)
    (j : ℕ) (k : ℝ) (u : Jet (domain ε) m)
    (x : ℝ) (y : domain ε) (z : Point) (hz : (y:ℝ)-z.2 ∈ domain ε) :
    let F := slot η j k u
    let H := 4 * Ω * (2*B)^j * A ω k u
    ‖F x y - F (x-ω*z.1) (y-z.2)‖ ≤ H ∧
    ‖F x y - F (x-ω*z.1) (y-z.2)‖ ≤ H * PV.radius z := by
  intro F H
  let X := x-ω*z.1
  let Y := (y:ℝ)-z.2
  let U := pureSlot k u
  have he (s t) : F s t = η s ^ j * U s t := by unfold F slot U pureSlot; ring
  have ha := A_nonneg hω k u
  have hr := PV.radius_nonneg z
  have hn : 0 ≤ (2*B)^j := by positivity
  have h₀ (s t) := mul_le_mul (hη.2.1 j s) (pureSlot_bound hω k u s t)
    (norm_nonneg _) hn
  have hu : ‖U x y - U X Y‖ ≤ 2*A ω k u*PV.radius z :=
    (GraphKernel.phased_bound (x := (x,y)) (fun _ => u) hω hm hε y.property hz k).2
  have hx : ‖η x^j - η X^j‖ ≤ (2*B)^j * (Ω * PV.radius z) := by
    rw [norm_sub_rev]
    refine (hη.2.2 j x (ω*z.1)).trans (mul_le_mul_of_nonneg_left ?_ hn)
    rw [abs_mul,abs_of_nonneg hω]
    exact mul_le_mul h (GraphKernel.abs_first_le_radius _ _) (abs_nonneg _)
      (zero_le_one.trans hΩ)
  change ‖F x y - F X Y‖ ≤ H ∧ ‖F x y - F X Y‖ ≤ H * PV.radius z
  rw [he,he]
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (h₀ x y) (h₀ X Y)).trans ?_
    unfold H
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 4*Ω-2) (mul_nonneg hn ha)]
  · rw [show η x^j * U x y - η X^j * U X Y =
        η x^j * (U x y - U X Y) + (η x^j - η X^j) * U X Y by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (hη.2.1 j x) hu (norm_nonneg _) hn)
      (mul_le_mul hx (pureSlot_bound hω k u X Y) (norm_nonneg _) (by positivity))).trans ?_
    unfold H
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 3*Ω-2)
      (mul_nonneg (mul_nonneg hn ha) hr)]

end GsqgSingular.PacketBudget
