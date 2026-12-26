/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileFinite
public import GsqgSingular.PacketBudgetCutoffScale

@[expose] public section

/-!
# Numerical room for the moving packet

All thresholds precede the time, the actual stretching factor and
the number of Fourier coefficients of the input. The final strict
margin controls the support even at |X|=R₊.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.LateProfile
open Real PacketBudget StripTimes

def halfPeriod (H l : ℝ) := π * cells H l

theorem period_room {α H C : ℝ}
    (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H) (hC : 0 ≤ C) :
    ∀ᶠ l : ℝ in atTop, ((rounds (mass C l) : ℝ)+4)*radius α 30 l < halfPeriod H l := by
  filter_upwards [cell_step ha hu hH hC] with l hs
  let n := rounds (mass C l)
  have hg : 0 < (cells H l : ℝ) := cells_pos H l
  have hp : 0 < (n:ℝ)+2 := by positivity
  have h := (hs.2 n le_rfl).1
  rw [stepSize,← one_div,div_le_div_iff₀ hg hp,one_mul] at h
  change ((n:ℝ)+4)*_ < _
  have hm := mul_lt_mul_of_pos_right Real.pi_gt_three hg
  have hΔ := radius_pos α 30 l
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hΔ.le
  unfold halfPeriod
  linarith only [h,hm,hΔ,ht]

theorem packet_room {α H C c : ℝ}
    (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H) (hC : 0 ≤ C) (hc : 0 < c)
    (A E : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {N : ℕ} {Δ d R P l₀ : ℝ},
      N = rounds (mass C l) → Δ = radius α 30 l → d = radius α 20 l →
      R = radius α 40 l → halfPeriod H l ≤ P → |l₀| ≤ q l ^ A →
      1 ≤ d ∧ 2 ≤ R ∧ 0 < Δ ∧ |l₀| * (d + q l ^ E) ≤ Δ/8 ∧
      |l₀| * d ≤ Δ/8 ∧
      ((N:ℝ)+3)*Δ + |l₀| * d < P ∧
      Primitive.radius Δ N + |l₀| * d < ((N:ℝ)+3)*Δ ∧
      Primitive.edge Δ N < P ∧ Primitive.radius Δ N < c * R := by
  filter_upwards [period_room ha hu hH hC,room ha hu hc hC A E,
    radius_large (zero_lt_one.trans ha) hu (by norm_num : (1:ℝ) ≤ 20) zero_lt_one 0,
    radius_large (zero_lt_one.trans ha) hu (by norm_num : (1:ℝ) ≤ 40)
      (by norm_num : (0:ℝ) < 1/2) 0] with l hp hr hd hR
  rw [Real.rpow_zero,one_mul] at hd
  rw [Real.rpow_zero] at hR
  intro N Δ d R P l₀ hN hΔ hd' hR' hP hfreq
  rw [← hN,← hΔ] at hp
  obtain ⟨hy,_,hn,_⟩ := hr
  rw [← hΔ,← hd'] at hy
  rw [← hN,← hΔ,← hR'] at hn
  rw [← hd'] at hd
  rw [← hR'] at hR
  have hΔp := radius_pos α 30 l
  rw [← hΔ] at hΔp
  have hq := Real.rpow_pos_of_pos (q_pos l) E
  have hy' := (mul_le_mul_of_nonneg_right hfreq
    (show 0 ≤ d + q l ^ E by linarith only [hd,hq])).trans hy
  have hL := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hq.le)
    (abs_nonneg l₀)).trans hy'
  obtain ⟨hi,ho,he⟩ := Primitive.margins hΔp hL (hp.trans_le hP)
  refine ⟨hd,by linarith only [hR],hΔp,hy',hL,hi,ho,he,?_⟩
  have hRpos : 0 < R := by linarith only [hR]
  unfold Primitive.radius
  linarith only [hn,hΔp,mul_pos hc hRpos]

theorem projection_room {C ρ A : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, 122000 ≤ ρ * mass C l ∧
      (2:ℝ)^m * q l ^ A * q l ^ A ≤ exp (500 * mass C l) := by
  filter_upwards [(tendsto_mass hC).eventually_ge_atTop (122000/ρ),
    tendsto_q.eventually_ge_atTop ((2:ℝ)^m),
    fixed_loss hC (by norm_num : (0:ℝ) < 500) ((1+A)+A)] with l hρ' hq hc
  rw [Real.rpow_add (q_pos l),Real.rpow_add (q_pos l),Real.rpow_one] at hc
  have hqa := (Real.rpow_pos_of_pos (q_pos l) A).le
  exact ⟨(div_le_iff₀' hρ).mp hρ',
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hqa) hqa).trans hc⟩

end GsqgSingular.LateProfile
