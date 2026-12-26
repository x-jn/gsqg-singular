/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileMargins
public import GsqgSingular.EarlyEnergy

@[expose] public section

/-! # Space for the central cutoff inside the physical graph -/

noncomputable section
open Set Filter
namespace GsqgSingular.MovingProfile

open EarlyEnergy (Parameters)
open PacketBudget (radius rounds mass)
open StripTimes (q exponent q_pos)
open LateProfile (halfPeriod)
open LateProfile.Primitive (radius_le_edge)

def extent (a : Parameters) (l : ℝ) :=
  LateProfile.Primitive.radius (radius a.α 30 l) (rounds (mass a.C l))

theorem room (a : Parameters) :
    ∀ᶠ l : ℝ in atTop, extent a l < halfPeriod a.H l ∧
      extent a l < a.lo * radius a.α 40 l ∧ 2 ≤ radius a.α 40 l ∧
      ∀ v ∈ Icc a.lo (q l ^ exponent a.α), |v| * (2*radius a.α 20 l) < halfPeriod a.H l := by
  have hb := LateProfile.packet_room a.lower a.upper (zero_le_one.trans a.strain)
    (zero_le_one.trans a.mass) a.positive (exponent a.α) 0
  filter_upwards [hb] with l h
  let N := rounds (mass a.C l)
  let Δ := radius a.α 30 l
  have h' (x : ℝ) (hx : |x| ≤ q l ^ exponent a.α) :=
    h (N := N) (Δ := Δ) (d := radius a.α 20 l) (R := radius a.α 40 l)
      (P := halfPeriod a.H l) rfl rfl rfl rfl le_rfl hx
  obtain ⟨_,hR,hΔ,_,_,_,_,hedge,hinner⟩ :=
    h' 0 (by rw [abs_zero]; exact Real.rpow_nonneg (q_pos l).le _)
  refine ⟨(radius_le_edge hΔ N).trans_lt hedge,hinner,hR,?_⟩
  intro v hv
  obtain ⟨_,_,_,_,h₁,h₂,_⟩ := h' v (by rw [abs_of_pos (a.positive.trans_le hv.1)]; exact hv.2)
  linarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hΔ.le,hΔ]

end GsqgSingular.MovingProfile
end
