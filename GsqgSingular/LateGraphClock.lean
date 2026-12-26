/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphNorm
public import GsqgSingular.PropagatorWeights
public import GsqgSingular.PropagatorRadius

@[expose] public section

/-!
# The weights on the actual moving time interval

Γ, B and η stand for Q^C₆, Q^C₇ and μ^d₀. The ordinary envelope
is the continuous function r(max(s,−S)). The two sharp time weights
need only be bounded relative to this envelope.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator

structure Moving where
  a : ℝ
  Q : ℝ
  S : ℝ
  f : ℝ
  L : ℝ
  Γ : ℝ
  B : ℝ
  η : ℝ
  D : ℝ
  r₀ : ℝ
  h : ℝ
  start : -(Q^2) ≤ a
  early : a ≤ -S
  Qpos : 0 < Q
  Spos : 0 < S
  fpos : 0 < f
  large : 1 ≤ L
  energy : 1 ≤ Γ
  jet : 1 ≤ B
  step : η ∈ Ioc 0 1
  source : 1 ≤ D
  rpos : 0 < r₀
  growth : 0 ≤ h

namespace Moving
variable (P : Moving)

abbrev Time := Icc P.a (0:ℝ)

theorem interval : P.a ≤ 0 := P.early.trans (neg_nonpos.mpr P.Spos.le)

scoped instance time_nonempty (P : Moving) : Nonempty P.Time :=
  ⟨⟨P.a,left_mem_Icc.mpr P.interval⟩⟩

def base := P.f/16
def radius := movingRadius P.f 1 P.Q P.S
def r := amplitude P.r₀ P.h
def re := P.r (-P.S)
def allowance (s : ℝ) := P.r (max s (-P.S))
def v := energyWeight (P.Γ * P.re) P.r₀ P.h P.S
def w := jetWeight P.B P.η P.r₀ P.h P.S

theorem base_pos : 0 < P.base := div_pos P.fpos (by norm_num)
theorem Lpos : 0 < P.L := zero_lt_one.trans_le P.large
theorem Bpos : 0 < P.B := zero_lt_one.trans_le P.jet
theorem Γpos : 0 < P.Γ := zero_lt_one.trans_le P.energy
theorem Dpos : 0 < P.D := zero_lt_one.trans_le P.source
theorem ηpos : 0 < P.η := P.step.1
theorem ηinv : 1 ≤ P.η⁻¹ := (one_le_inv₀ P.ηpos).mpr P.step.2

theorem radius_bounds (t : P.Time) :
    P.base/2 ≤ P.radius t ∧ P.radius t ≤ P.base := by
  simpa only [base,baseRadius,mul_one,radius] using
    movingRadius_bounds P.fpos zero_lt_one P.Qpos P.Spos (P.start.trans P.early)
      (show (t:ℝ) ∈ Icc (-(P.Q^2)) 0 from ⟨P.start.trans t.property.1,t.property.2⟩)

theorem radius_mono : Antitone P.radius :=
  movingRadius_antitone P.fpos zero_lt_one P.Qpos P.Spos

theorem r_pos (s : ℝ) : 0 < P.r s := mul_pos P.rpos (Real.exp_pos _)
theorem re_pos : 0 < P.re := P.r_pos _
theorem r_mono : Monotone P.r := amplitude_mono P.rpos.le P.growth
theorem allowance_pos (s : ℝ) : 0 < P.allowance s := P.r_pos _
theorem allowance_mono : Monotone P.allowance :=
  fun _ _ h => P.r_mono (max_le_max h le_rfl)

theorem allowance_early {s : ℝ} (hs : s ≤ -P.S) : P.allowance s = P.re := by
  rw [allowance,max_eq_right hs,re]

theorem allowance_late {s : ℝ} (hs : -P.S ≤ s) : P.allowance s = P.r s := by
  rw [allowance,max_eq_left hs]

theorem allowance_le_v (s : ℝ) : P.allowance s ≤ P.v s := by
  have h₀ := le_mul_of_one_le_left P.re_pos.le P.energy
  rcases le_total s (-P.S) with hs|hs
  · rw [P.allowance_early hs]
    exact h₀.trans (energyWeight_ge P.rpos.le _ _ _ _)
  rw [P.allowance_late hs,v,energyWeight,ite_eq_right (not_lt.mpr hs)]
  exact le_add_of_nonneg_left (mul_nonneg P.Γpos.le P.re_pos.le)

theorem allowance_le_w (j : ℕ) (s : ℝ) : P.allowance s ≤ P.w j s := by
  have h₁ := le_mul_of_one_le_left P.re_pos.le (show 1 ≤ P.B^(j+1) from one_le_pow₀ P.jet)
  have h₂ := le_mul_of_one_le_left (P.r_pos s).le
    (show 1 ≤ (P.η⁻¹)^(j+1) from one_le_pow₀ P.ηinv)
  rw [w,jetWeight]
  rcases le_total s (-P.S) with hs|hs
  · rw [P.allowance_early hs]
    exact h₁.trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (inv_nonneg.mpr P.ηpos.le) _)
      (activeAmplitude_nonneg P.rpos.le _ _ _)))
  rw [P.allowance_late hs,activeAmplitude,ite_eq_right (not_lt.mpr hs)]
  exact h₂.trans (le_add_of_nonneg_left (mul_nonneg (pow_nonneg P.Bpos.le _) P.re_pos.le))

def jetCost (m : ℕ) := P.B^(m+1) + (P.η⁻¹)^(m+1)

theorem jetCost_pos (m : ℕ) : 0 < P.jetCost m :=
  add_pos (pow_pos P.Bpos _) (pow_pos (inv_pos.mpr P.ηpos) _)

theorem w_le {m j : ℕ} (hj : j ≤ m) (s : ℝ) :
    P.w j s ≤ P.jetCost m * P.allowance s := by
  have he : P.re ≤ P.allowance s := P.r_mono (le_max_right _ _)
  have hr : activeAmplitude P.r₀ P.h P.S s ≤ P.allowance s := by
    unfold activeAmplitude
    split
    · exact (P.allowance_pos _).le
    · exact P.r_mono (le_max_left _ _)
  rw [w,jetWeight,jetCost,add_mul]
  exact add_le_add
    (mul_le_mul (pow_le_pow_right₀ P.jet (Nat.succ_le_succ hj)) he P.re_pos.le
      (pow_nonneg P.Bpos.le _))
    (mul_le_mul (pow_le_pow_right₀ P.ηinv (Nat.succ_le_succ hj)) hr
      (activeAmplitude_nonneg P.rpos.le _ _ _) (pow_nonneg (inv_nonneg.mpr P.ηpos.le) _))

theorem v_pos (s : ℝ) : 0 < P.v s := (P.allowance_pos _).trans_le (P.allowance_le_v s)
theorem w_pos (j : ℕ) (s : ℝ) : 0 < P.w j s :=
  (P.allowance_pos _).trans_le (P.allowance_le_w j s)

def W : Weights P.Time where
  ω := 1
  ρ := ⟨fun t => P.radius t,(movingRadius_continuous ..).comp continuous_subtypeVal⟩
  w := ⟨fun t => P.allowance t,by unfold allowance r amplitude; fun_prop⟩
  ω_pos := fun _ => zero_lt_one
  ρ_nonneg := fun t => (half_pos P.base_pos).le.trans (P.radius_bounds t).1
  w_pos := fun t => P.allowance_pos _

theorem admissible {K : ℝ} (hK : 0 ≤ K) : Admissible P.W K P.base :=
  ⟨hK,P.base_pos.le,fun _ => le_rfl,fun t => (P.radius_bounds t).2⟩

abbrev Paths (G : Grid) (K : ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) :=
  Space G (ENNReal.ofReal K) P.W E m

end Moving
end GsqgSingular.LateGraph
