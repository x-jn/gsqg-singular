/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedLogSpace

@[expose] public section

/-!
# Lower bounds with explicit dependence on the generation

For p between Lᵢ^(9/10) and Lᵢ₊₁^(9/10), use the same observation
square as for the pointwise modulus. This gives a sharper lower
bound than estimating a single p-dependent level from a distribution
inequality. The construction supplies no matching upper coefficient.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real
namespace GsqgSingular.Causal.Observed.EndMap

open Scales Terminal

variable {b P p l K : ℝ} {v : Velocity} {i : ℕ}

def indexPower (b : ℝ) (i : ℕ) := L b i ^ (9/10:ℝ)

theorem indexPower_positive (b : ℝ) (i : ℕ) : 0 < indexPower b i :=
  Real.rpow_pos_of_pos (L_pos b i) _

theorem indexPower_log (b : ℝ) (i : ℕ) :
    Real.log (indexPower b i) = 9/10 * Real.log (L b i) :=
  Real.log_rpow (L_pos b i) _

theorem indexPower_mono (hb : 0 < b) : Monotone (indexPower b) :=
  fun _ _ h => Real.rpow_le_rpow (L_pos _ _).le ((L_strictMono hb).monotone h) (by norm_num)

theorem indexPower_top (hb : 0 < b) : Tendsto (indexPower b) atTop atTop :=
  (tendsto_rpow_atTop (show (0:ℝ) < 9/10 by norm_num)).comp (tendsto_L hb)

theorem indexPower_cross (hb : 0 < b) (n : ℕ) (h : indexPower b n ≤ p) :
    ∃ i : ℕ, n ≤ i ∧ indexPower b i ≤ p ∧ p < indexPower b (i+1) := by
  have he : ∃ i, p < indexPower b (i+1) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((indexPower_top hb).eventually (eventually_gt_atTop p))
    exact ⟨N,hN _ (Nat.le_succ _)⟩
  refine ⟨Nat.find he,?_,?_,Nat.find_spec he⟩
  · by_contra! hl
    exact (Nat.find_spec he).not_ge (((indexPower_mono hb) (show Nat.find he + 1 ≤ n from hl)).trans h)
  cases hi : Nat.find he with
  | zero => exact ((indexPower_mono hb) (Nat.zero_le n)).trans h
  | succ j =>
    exact le_of_not_gt (Nat.find_min he (show j < Nat.find he by omega))

theorem levels_at_scales (hb : 0 < b) (h : Envelope b P v)
    (hP : 0 < P) (hv : TendstoUniformly v (v P) (𝓝[<] P)) (hz : Lower b P v) :
    ∃ κ > 0, ∀ᶠ i in atTop, ∀ l : ℝ, 1 ≤ l → l ≤ κ * H b i →
      Real.exp (-(3/2:ℝ) * indexPower b i) ≤ volume.real {x ∈ cell | 2*l < rotation (v P) x} := by
  obtain ⟨A,hA,D,_,hc⟩ := closed_cost h hP hv
  obtain ⟨κ,hκ,hm⟩ := hz
  refine ⟨κ/4,by positivity,?_⟩
  filter_upwards [hc,hm,control_below hb hA D,(tube_limit hb).eventually
    (gt_mem_nhds (show 0 < π/6 by positivity))] with i hi hm' hu hπ
  intro l hl hl'
  have hπ' : 6 * tube b i ≤ π := by linarith only [show tube b i < π/6 from hπ]
  have ht : Real.exp (-(3/2:ℝ) * indexPower b i) = tube b i ^ 3 := by
    rw [tube,← Real.exp_natCast_mul,indexPower,Nat.cast_ofNat]
    congr 1
    ring
  rw [ht]
  refine large_area (tube_pos _ _) hπ' hl
    (Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ (v P))) ?_ ?_
  · intro x hx
    exact (square_bound hA (hi P (right_mem_Icc.mpr hP.le)) hπ' hx).trans
      (mul_le_mul_of_nonneg_left hu zero_le_two)
  exact (mul_le_mul_of_nonneg_right (by linarith only [hl'] : 4*l ≤ κ * H b i)
    (sq_nonneg _)).trans hm'

theorem moments_at_scales (hb : 0 < b) (h : Envelope b P v)
    (hP : 0 < P) (hv : TendstoUniformly v (v P) (𝓝[<] P)) (hz : Lower b P v) :
    ∃ κ > 0, ∀ᶠ i in atTop, ∀ p : ℝ, indexPower b i ≤ p →
      κ * H b i ≤ (∫ x in cell, |rotation (v P) x| ^ p) ^ p⁻¹ := by
  obtain ⟨κ,hκ,hκ'⟩ := levels_at_scales hb h hP hv hz
  refine ⟨Real.exp (-(3/2:ℝ))*κ,mul_pos (Real.exp_pos _) hκ,?_⟩
  filter_upwards [hκ',((tendsto_H hb).const_mul_atTop hκ).eventually_ge_atTop 1] with i hi hK
  intro p hp
  have hp' := (indexPower_positive b i).trans_le hp
  obtain ⟨_,hi'⟩ := uniform_moments hb h hP hv hp'
  have hZ := (rotation_power hp' (hi' P (right_mem_Icc.mpr hP.le)).1).1
  rw [mul_assoc]
  apply scalar_power_low_scaled hp' (mul_pos hκ (H_pos _ _))
    (Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ (v P))) hZ
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp (by norm_num))).trans (hi _ hK le_rfl)


theorem height_coeff (b : ℝ) (i : ℕ) :
    Real.exp (-(25/9:ℝ)*b^2) * Real.exp (2500/729 * (Real.log (indexPower b i))^2) = H b i := by
  rw [← Real.exp_add,indexPower_log,H]
  congr 1
  ring

theorem height_interval (hb : 0 < b) (h : indexPower b i ≤ p)
    (h' : p < indexPower b (i+1)) :
    Real.exp (-(25/9:ℝ)*b^2) * Real.exp (1600/729 * (Real.log p)^2) ≤ H b i := by
  have hp := (indexPower_positive b i).trans_le h
  have hlo := Real.log_le_log (indexPower_positive b i) h
  have hhi := Real.log_le_log hp h'.le
  rw [indexPower_log] at hlo
  rw [indexPower_log,log_L_succ] at hhi
  have hh := pow_le_pow_left₀ (by linarith only [hlo,log_L_pos hb i] : 0 ≤ Real.log p) hhi 2
  rw [← height_coeff b i,indexPower_log]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [Real.exp_le_exp]
  linarith only [hh]

end GsqgSingular.Causal.Observed.EndMap

namespace GsqgSingular.Causal.Observed.Diagonal

open EndMap Terminal

variable {α b P M : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}

/-- The lower bounds refer to the same scalar multiplier at the prescribed
terminal time. The two constants come from consecutive observation indices. -/
theorem History.high_moments (h : History α b P f χ v z M A B) (hb : 0 < b) :
    ∃ K > 0, (∀ᶠ p : ℝ in atTop,
      K * Real.exp (1600/729 * (Real.log p)^2) ≤ (∫ x in cell, |rotation (v P) x| ^ p) ^ p⁻¹) ∧
      ∃ᶠ p : ℝ in atTop,
      K * Real.exp (2500/729 * (Real.log p)^2) ≤ (∫ x in cell, |rotation (v P) x| ^ p) ^ p⁻¹ := by
  obtain ⟨κ,hκ,h'⟩ := moments_at_scales hb h.2.2.2.2.2.2.1 h.1.blowup.2.1
    h.1.velocity.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
  obtain ⟨n,hn⟩ := eventually_atTop.mp h'
  refine ⟨κ * Real.exp (-(25/9:ℝ) * b^2),mul_pos hκ (Real.exp_pos _),?_,?_⟩
  · filter_upwards [eventually_ge_atTop (indexPower b n)] with p hp
    obtain ⟨i,hi,hlo,hhi⟩ := indexPower_cross hb n hp
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (height_interval hb hlo hhi) hκ.le).trans (hn i hi p hlo)
  rw [Filter.Frequently]
  intro he
  obtain ⟨i,hi,hp⟩ := ((eventually_ge_atTop n).and ((indexPower_top hb).eventually he)).exists
  apply hp
  rw [mul_assoc,height_coeff]
  exact hn i hi _ le_rfl

end GsqgSingular.Causal.Observed.Diagonal
