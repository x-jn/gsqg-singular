module

public import GsqgSingular.PropagatorCutoff
public import GsqgSingular.PropagatorInitial

@[expose] public section

/-! # Common jet constants for ev:linear and ev:thin

In both strips the term C/m is bounded by a fixed multiple of P S'.
Here m is the late analytic slope in absolute value, and C includes
the frequency-independent upper bound on λ in the graph equation.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set

variable {α L η Γ B P f S T h r₀ C K U R : ℝ} {i j : ℕ}

def singularOrder (α : ℝ) := ⌈4 + 2/(2-α)⌉₊
def singularCutoff (α L : ℝ) := (1/L^40)^(singularOrder α - 1)
def jetRatio (α L : ℝ) := (1/L^40)^singularOrder α

theorem singularOrder_two (ha : α < 2) : 2 ≤ singularOrder α := by
  have h := Nat.le_ceil (4 + 2/(2-α))
  have hp : 0 < 2-α := sub_pos.mpr ha
  have h₂ : (2:ℝ) ≤ (singularOrder α:ℝ) := by
    unfold singularOrder
    linarith only [h,show 0 < 2/(2-α) by positivity]
  exact_mod_cast h₂

theorem jetRatio_bounds (hL : 1 ≤ L) (α : ℝ) :
    0 < jetRatio α L ∧ jetRatio α L ≤ 1 := by
  have hl := zero_lt_one.trans_le hL
  have hμ : 1/L^40 ≤ 1 := (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hL)).trans_eq
    one_div_one
  exact ⟨pow_pos (by positivity) _,pow_le_one₀ (by positivity) hμ⟩

theorem jet_scale_small (ha : 1 < α) (ha' : α < 2) (hL : 1 ≤ L)
    (hK : 0 ≤ K) (hlarge : 4 * (K*U) ≤ L)
    (hp : P ∈ Icc 1 (L^20)) (hS : 0 < S) (hs : S ≤ U * L^41)
    (hR : 0 ≤ R) (hr : R ≤ K * P * S) :
    0 < singularCutoff α L ∧ singularCutoff α L ≤ 1 ∧
    jetRatio α L = (1/L^40) * singularCutoff α L ∧
    R * singularCutoff α L ^ (2-α) ≤ 1/4 := by
  have hL₀ := zero_lt_one.trans_le hL
  have hb : R ≤ K * U * L^61 := by
    calc
      _ ≤ K * L^20 * (U * L^41) := hr.trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hp.2 hK) hs hS.le (by positivity))
      _ = _ := by ring
  exact (ev_lj_cutoff ha ha' hL hlarge hR hb).2.2

theorem late_slope_cost (hf : 0 < f) (hp : 0 < P) (hS : 0 < S)
    (hC : C ≤ K * f) :
    C * (1 / rate f P S) ≤ 64 * K * P * S := by
  rw [inv_rate hf hp hS]
  exact (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 64*P*S/f)).trans_eq
    (by field_simp)

theorem first_slope_cost (hf : 0 < f) (hp : 0 < P) (hT : 0 < T)
    (hC : C ≤ K * f) :
    C * (1 / firstRate f P T) ≤ 32 * K * P * T := by
  rw [inv_firstRate hf hp hT]
  exact (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 32*P*T/f)).trans_eq
    (by field_simp)

def firstJetWeight (η r₀ : ℝ) (j : ℕ) (_t : ℝ) := (η⁻¹)^(j+1) * r₀

theorem firstJetWeight_pos (hη : 0 < η) (hr : 0 < r₀) (j : ℕ) (t : ℝ) :
    0 < firstJetWeight η r₀ j t := by unfold firstJetWeight; positivity

theorem firstJetWeight_ratios (hη : 0 < η) (hη' : η ≤ 1) (hr : 0 ≤ r₀)
    (j : ℕ) (t : ℝ) :
    r₀ ≤ η * firstJetWeight η r₀ j t ∧
    ∀ i < j, firstJetWeight η r₀ i t ≤ η * firstJetWeight η r₀ j t := by
  have hi := (one_le_inv₀ hη).mpr hη'
  unfold firstJetWeight
  rw [pow_succ',← mul_assoc η,← mul_assoc η,mul_inv_cancel₀ hη.ne',one_mul]
  exact ⟨le_mul_of_one_le_left hr (one_le_pow₀ hi),
    fun _ hij => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hi hij) hr⟩

theorem movingJetWeight_ratios (hη : 0 < η) (hη' : η ≤ 1) (hr : 0 < r₀)
    (hB : 1 ≤ B) (hΓ : 1 ≤ Γ) (hstep : Γ ≤ η * B) (j : ℕ) (h S t : ℝ) :
    energyWeight (Γ * amplitude r₀ h (-S)) r₀ h S t ≤ η * jetWeight B η r₀ h S j t ∧
    ∀ i < j, jetWeight B η r₀ h S i t ≤ η * jetWeight B η r₀ h S j t := by
  have hjet (i : ℕ) (hij : i < j) := jet_ratio hr.le hη hη' hB (hΓ.trans hstep) hij h S t
  refine ⟨(energy_jet_ratio hr.le hη hstep h S t).trans
    (mul_le_mul_of_nonneg_left ?_ hη.le),hjet⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact le_rfl
  exact (hjet 0 hj).trans (mul_le_of_le_one_left
    (jetWeight_pos hr (zero_lt_one.trans_le hB) hη h S j t).le hη')

theorem energyWeight_early {t : ℝ} (hr : 0 ≤ r₀) (hΓ : 1 ≤ Γ) (ht : t ≤ -S) (h : ℝ) :
    energyWeight (Γ * amplitude r₀ h (-S)) r₀ h S t ≤ 2 * (Γ * amplitude r₀ h (-S)) := by
  have he := amplitude_nonneg hr h (-S)
  have hle := le_mul_of_one_le_left he hΓ
  rcases ht.eq_or_lt with rfl | hlt
  · rw [energyWeight,ite_eq_right (lt_irrefl _)]
    linarith only [hle]
  rw [energyWeight,ite_eq_left hlt]
  linarith only [he,hle]

theorem jetWeight_early {t : ℝ} (hr : 0 ≤ r₀) (hη : 0 < η) (hstep : 1 ≤ η * B)
    (ht : t ≤ -S) (j : ℕ) (h : ℝ) :
    jetWeight B η r₀ h S j t ≤ 2 * (B^(j+1) * amplitude r₀ h (-S)) := by
  have he := amplitude_nonneg hr h (-S)
  have hi : η⁻¹ ≤ B := by rw [← one_div,div_le_iff₀ hη,mul_comm B]; exact hstep
  have hB := (inv_pos.mpr hη).trans_le hi
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_pos.mpr hη).le hi (j+1)) he
  rcases ht.eq_or_lt with rfl | hlt
  · rw [jetWeight,activeAmplitude,ite_eq_right (lt_irrefl _)]
    linarith only [hp]
  rw [jetWeight,activeAmplitude,ite_eq_left hlt,mul_zero,add_zero]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

end GsqgSingular.Propagator
