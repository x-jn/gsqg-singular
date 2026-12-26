/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudget

@[expose] public section

/-!
# The compact packet scales and the capped weight

The order of the four radii is strict for every fixed 1 < α < 2.
All comparisons are simultaneous in the parent strip index after a
single lower threshold. Constants need not remain bounded at α = 1.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes

/-- D^(1−(α−1)/j), with j = 20,25,30,40,60. -/
def radius (α j l : ℝ) : ℝ := width α l ^ (1 - (α-1)/j)

def mass (C l : ℝ) : ℝ := q l ^ C

def cap (C l : ℝ) : ℝ := mass C l ^ 2

theorem radius_pos (α j l : ℝ) : 0 < radius α j l :=
  Real.rpow_pos_of_pos (width_pos _ _) _

theorem mass_pos (C l : ℝ) : 0 < mass C l := Real.rpow_pos_of_pos (q_pos _) _

theorem mass_ge {C : ℝ} (hC : 0 ≤ C) (l : ℝ) : 1 ≤ mass C l :=
  Real.one_le_rpow (q_ge_one _) hC

theorem tendsto_mass {C : ℝ} (hC : 0 < C) : Tendsto (mass C) atTop atTop :=
  (tendsto_rpow_atTop hC).comp tendsto_q

theorem cap_eq (C l : ℝ) : cap C l = q l ^ (C * 2) := by
  rw [cap, mass, Real.rpow_mul (q_pos l).le, Real.rpow_two]

theorem next_ladder (b : ℝ) (i : ℕ) :
    nextScale (Ladder.L b i) = Ladder.L b (i+1) := rfl

theorem q_ladder (b : ℝ) (i : ℕ) : q (Ladder.L b i) = Ladder.Q b (i+1) := rfl

theorem width_ladder (α b : ℝ) (i : ℕ) : width α (Ladder.L b i) = Ladder.D α b i := rfl

theorem q_scales (b : ℝ) (i : ℕ) : q (Scales.L b i) = Scales.Q b (i+1) := by
  rw [← Ladder.L_exp, q_ladder, Ladder.Q_exp]

theorem next_scales (b : ℝ) (i : ℕ) : nextScale (Scales.L b i) = Scales.L b (i+1) := by
  rw [← Ladder.L_exp, next_ladder, Ladder.L_exp]

theorem gap {α x y η : ℝ} (ha : 0 < α) (hxy : x < y) (hη : 0 < η) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ A * width α l ^ x ≤ η * width α l ^ y := by
  have h := (width_little_o ha (sub_pos.mpr hxy) A 0).def hη
  filter_upwards [h] with l hl
  have hp := width_pos α l
  have hq := q_pos l
  change ‖q l ^ A * width α l ^ (-(y-x))‖ ≤ η * ‖epsilon l ^ (0:ℝ)‖ at hl
  rw [Real.rpow_zero, norm_one, mul_one, Real.norm_of_nonneg (by positivity),
      neg_sub, Real.rpow_sub hp, ← mul_div_assoc] at hl
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp hl

theorem radius_gap {α i j η : ℝ} (ha : 1 < α) (hi : 0 < i) (hij : i < j)
    (hη : 0 < η) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ A * radius α i l ≤ η * radius α j l :=
  gap (zero_lt_one.trans ha)
    (sub_lt_sub_left (div_lt_div_of_pos_left (sub_pos.mpr ha) hi hij) 1) hη A

theorem radius_large {α j η : ℝ} (ha : 0 < α) (hu : α < 2) (hj : 1 ≤ j)
    (hη : 0 < η) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ A ≤ η * radius α j l := by
  have h : 0 < 1-(α-1)/j := by
    rw [sub_pos, div_lt_iff₀ (zero_lt_one.trans_le hj)]
    linarith
  simpa only [Real.rpow_zero, mul_one, radius] using gap ha h hη A

/-- The exact cut-off loss in the gradient bound for the slow exterior field. -/
theorem exterior_identity (α l : ℝ) :
    (width α l / radius α 20 l)^2 * width α l ^ (-(α-1)/2) =
      width α l ^ (-2*(α-1)/5) := by
  have h := width_pos α l
  have he : width α l / radius α 20 l = width α l ^ ((α-1)/20) := by
    rw [div_eq_iff (radius_pos α 20 l).ne', radius, ← Real.rpow_add h,
      show (α-1)/20 + (1-(α-1)/20) = 1 by ring, Real.rpow_one]
  rw [he, ← Real.rpow_two, ← Real.rpow_mul h.le, ← Real.rpow_add h]
  congr 1
  ring

theorem commutator_cost {α η : ℝ} (ha : 1 < α) (hu : α < 2)
    (hη : 0 < η) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ A *
      (radius α 20 l / radius α 30 l + radius α 20 l ^ (-(α-1))) ≤ η := by
  have hη' : 0 < η/2 := by positivity
  have h₁ := radius_gap ha (by norm_num : (0:ℝ)<20)
    (by norm_num : (20:ℝ)<30) hη' A
  have hx : (1 - (α-1)/20)*(-(α-1)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have h₂ := gap (zero_lt_one.trans ha) hx hη' A
  filter_upwards [h₁,h₂] with l h₁ h₂
  rw [Real.rpow_zero, mul_one, Real.rpow_mul (width_pos α l).le] at h₂
  rw [mul_add, ← mul_div_assoc]
  refine (add_le_add ((div_le_iff₀ (radius_pos α 30 l)).mpr h₁) h₂).trans ?_
  linarith

/-- Space for the forcing, the carrier and all the finitely many cutoffs.
A is a common exponent for the upper bound on λ, P for the support of
the young source, c a lower bound for the frozen frequency. -/
theorem room {α c C : ℝ} (ha : 1 < α) (hu : α < 2) (hc : 0 < c)
    (hC : 0 ≤ C) (A P : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      q l ^ A * (radius α 20 l + q l ^ P) ≤ radius α 30 l / 8 ∧
      q l ^ A * radius α 25 l ≤ radius α 30 l / 8 ∧
      ((rounds (mass C l) : ℝ)+4) * radius α 30 l ≤ c/2 * radius α 40 l ∧
      radius α 20 l + q l ^ P < radius α 25 l := by
  have hp := zero_lt_one.trans ha
  filter_upwards [radius_large hp hu (by norm_num : (1:ℝ) ≤ 20) zero_lt_one P,
    radius_gap ha (by norm_num : (0:ℝ) < 20) (by norm_num : (20:ℝ) < 30)
      (by norm_num : (0:ℝ) < 1/16) A,
    radius_gap ha (by norm_num : (0:ℝ) < 25) (by norm_num : (25:ℝ) < 30)
      (by norm_num : (0:ℝ) < 1/8) A,
    radius_gap ha (by norm_num : (0:ℝ) < 30) (by norm_num : (30:ℝ) < 40)
      (by positivity : (0:ℝ) < c/200010) C,
    radius_gap ha (by norm_num : (0:ℝ) < 20) (by norm_num : (20:ℝ) < 25)
      (by norm_num : (0:ℝ)<1/3) 0] with l hs h₁ h₂ h₃ h₄
  rw [one_mul] at hs
  rw [Real.rpow_zero, one_mul] at h₄
  have h₅ := mul_le_mul_of_nonneg_right (rounds_le (mass_ge hC l)) (radius_pos α 30 l).le
  change mass C l * _ ≤ _ at h₃
  refine ⟨?_, by linarith only [h₂], by linarith only [h₃,h₅], ?_⟩
  · linarith only [h₁,mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos (q_pos l) A).le]
  · linarith only [hs,h₄,radius_pos α 25 l]

/-- A single translation by the full range d fits in the next plateau. -/
theorem cover {x t Δ : ℝ} {i : ℕ} (hΔ : 0 < Δ)
    (hx : |x| ≤ ((i:ℝ)+2+1/8)*Δ) (ht : |t| ≤ Δ/8) :
    |x+t| ≤ ((i:ℝ)+2+1/4)*Δ ∧
    ((i:ℝ)+2+1/4)*Δ < (((i+1:ℕ):ℝ)+2-1/8)*Δ := by
  constructor
  · exact (abs_add_le _ _).trans (by linarith)
  · push_cast
    linarith

theorem capped_gevrey {K ρ c d : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hd : 0 ≤ d)
    (h : 4*ρ^2*K ≤ c^2*d) (k : ℝ) :
    ρ * min |k| K ≤ c/2 * √(d*|k|) := by
  have hm : (min |k| K)^2 ≤ K*|k| := by
    rw [sq]
    exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (le_min (abs_nonneg _) hK) hK
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg ρ),
    mul_le_mul_of_nonneg_right h (abs_nonneg k)]

theorem cap_room {α j c ρ : ℝ} (ha : 0 < α) (hu : α < 2) (hj : 1 ≤ j)
    (hc : 0 < c) (hρ : 0 < ρ) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ k : ℝ,
      ρ * min |k| (cap C l) ≤ c/2 * √(radius α j l * |k|) := by
  have h := radius_large ha hu hj (by positivity : 0 < c^2/(4*ρ^2)) (C*2)
  filter_upwards [h] with l hl k
  refine capped_gevrey (sq_nonneg _) hc (radius_pos _ _ _).le ?_ k
  change 4*ρ^2*cap C l ≤ c^2*radius α j l
  rw [cap_eq]
  rw [div_mul_eq_mul_div] at hl
  exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hl)

/-- Both kernels retain half the decay after weighting the Fourier
coefficients of the actual forcing. No high frequency projection of
that forcing is used. -/
theorem forcing_cap {α c ρ : ℝ} (ha : 0 < α) (hu : α < 2) (hc : 0 < c)
    (hρ : 0 < ρ) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ lam : ℝ, 16*ρ ≤ lam → ∀ k : ℝ,
      ρ * min |k| (cap C l) ≤ |lam*k| / 16 ∧
      ρ * min |k| (cap C l) ≤ c/2 * √(radius α 20 l * |lam*k|) := by
  have h₀ : 0 < c * √(16*ρ) := by positivity
  filter_upwards [cap_room ha hu (by norm_num : (1:ℝ) ≤ 20) h₀ hρ C] with l hl lam hf k
  rw [abs_mul, abs_of_pos (show 0 < lam by linarith)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (min_le_left |k| (cap C l)) hρ.le,
      mul_le_mul_of_nonneg_right hf (abs_nonneg k)]
  · have hp := radius_pos α 20 l
    refine (hl k).trans ?_
    calc
      _ = c/2 * √(16*ρ * (radius α 20 l * |k|)) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 16*ρ)]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.sqrt_le_sqrt
        linarith only [mul_le_mul_of_nonneg_right hf
          (mul_nonneg hp.le (abs_nonneg k))]

/-- A tail with an exponential of the square root of a cutoff radius
beats every prescribed fixed exponential of Mₐ = Q^C. -/
theorem gevrey_decay {α j c Z : ℝ} (ha : 0 < α) (hu : α < 2)
    (hj : 1 ≤ j) (hc : 0 < c) (hZ : 0 < Z) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, exp (-c * √(radius α j l)) ≤ exp (-Z * mass C l) := by
  have h : 0 < (1-(α-1)/j)*(1/2) := by
    apply mul_pos _ (by norm_num)
    rw [sub_pos, div_lt_iff₀ (zero_lt_one.trans_le hj)]
    linarith
  filter_upwards [gap ha h (by positivity : 0 < c / Z) C] with l hl
  rw [Real.rpow_zero, mul_one, Real.rpow_mul (width_pos α l).le, div_mul_eq_mul_div] at hl
  rw [Real.exp_le_exp, Real.sqrt_eq_rpow, radius, mass]
  linarith only [(le_div_iff₀ hZ).mp hl]

/-- Exact separation of the exceptional band from both translated
inputs, valid on the whole real line including the frequencies of the
lattice cutoff. -/
theorem shifted_input {k δ μ e : ℝ} (hμ : μ < 1/4)
    (hk : abs (|k| - 1) ≤ μ) (hd : |δ| ≤ 1/4) (he : |e| = 1) :
    2*μ < 3/4-μ ∧ 3/4-μ ≤ abs (|k+e-δ| - 1) := by
  refine ⟨by linarith, ?_⟩
  obtain ⟨ha,hb⟩ := abs_le.mp hk
  obtain ⟨hc,hd⟩ := abs_le.mp hd
  rcases le_total 0 k with h | h
  · rw [abs_of_nonneg h] at ha hb
    rcases le_total 0 e with he' | he'
    · rw [abs_of_nonneg he'] at he
      exact (show 3/4-μ ≤ |k+e-δ|-1 by linarith [le_abs_self (k+e-δ)]).trans (le_abs_self _)
    · rw [abs_of_nonpos he'] at he
      have h' : |k+e-δ| ≤ μ+1/4 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (show 3/4-μ ≤ -(|k+e-δ|-1) by linarith).trans (neg_le_abs _)
  · rw [abs_of_nonpos h] at ha hb
    rcases le_total 0 e with he' | he'
    · rw [abs_of_nonneg he'] at he
      have h' : |k+e-δ| ≤ μ+1/4 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (show 3/4-μ ≤ -(|k+e-δ|-1) by linarith).trans (neg_le_abs _)
    · rw [abs_of_nonpos he'] at he
      exact (show 3/4-μ ≤ |k+e-δ|-1 by linarith [neg_le_abs (k+e-δ)]).trans (le_abs_self _)

/-- Only for the integer carrier, before multiplying by a cutoff. -/
theorem quadratic_input {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) (hk : |i+j| = 1) :
    2 ≤ |i| ∨ 2 ≤ |j| := by
  rw [abs_eq_max_neg] at hk
  rw [abs_eq_max_neg, abs_eq_max_neg]
  omega

end GsqgSingular.PacketBudget
