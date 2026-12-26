/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierExpansion
public import GsqgSingular.PacketBudgetRadius

@[expose] public section

/-!
# Uniform smallness of the nonlinear graph displacement

Both bounds for the primitive expansion follow from the same first-order
sum, uniformly in the two spatial variables.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Horizontal Horizontal.VerticalJet GraphKernel PacketBudget Finset

variable {α ε ω μ Ω r x y : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {p : ℕ} {Z : Coeff} {u : pairJet ε 1}

theorem jump_bound (hZ : ∀ j k, Regular ε (Z j k)) (hz : ∀ j, Z j 0 = 0)
    (hr : ∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y)
    (hu : ∑ a ∈ pairs p, |r|^a.1 * entry ω u a ≤ 1/32)
    (z : Point) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ a ∈ pairs p, ‖delta ω a.2 y (Z a.1 a.2) z‖ ≤ 2 * entry ω u a * T) :
    |jump ω p Z r x y z| ≤ (1/16) * T := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,jump_sum hZ hz hr]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ pairs p, |r|^a.1 * (2 * entry ω u a * T) := by
      refine sum_le_sum fun a ha => ?_
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_phase,one_mul]
      exact mul_le_mul_of_nonneg_left (h a ha) (by positivity)
    _ = 2 * (∑ a ∈ pairs p, |r|^a.1 * entry ω u a) * T := by
      rw [mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hT

theorem small_of_entries (H : Region α ε ω φ) (hZ : ∀ j k, Regular ε (Z j k))
    (hz : ∀ j, Z j 0 = 0)
    (hr : ∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y)
    (hu : ∀ a ∈ pairs p, value 0 (u a) = Z a.1 a.2)
    (hM : ∑ a ∈ pairs p, |r|^a.1 * entry ω u a ≤ 1/32)
    (x : ℝ) (hy : y ∈ domain ε) :
    Small (domain ε) y (1/16) (1/16) (jump ω p Z r x y) := by
  refine ⟨by norm_num,by norm_num,le_rfl,?_,?_⟩
  · intro z _
    refine (jump_bound (x := x) (y := y) hZ hz hr hM z (T := 1) zero_le_one ?_).trans_eq
      (mul_one _)
    intro a ha
    rw [←hu a ha,entry,mul_one]
    simpa only [delta,pow_zero,one_mul] using
      delta_free_le_A H.scale (u a) (by decide : 0+0 ≤ 1) (a.2:ℝ) y z
  · intro z hz'
    apply jump_bound hZ hz hr hM z (PV.radius_nonneg _)
    intro a ha
    rw [←hu a ha,entry]
    simpa only [delta,pow_zero,one_mul] using
      delta_le_A (j := 0) (h := 0) (k := (a.2:ℝ)) (z := z) H.upper H.scale (u a)
        (by decide : 0+0+1 ≤ 1) hy hz'

theorem entry_sum {D : coefficientData} (H : Region α ε ω φ) (hω : ω ≤ Ω)
    (hμ : 0 < μ) (hu : μ ≤ 1)
    (hD : ∀ b, ∀ a ∈ pairs p, 0 ≤ D b a)
    (hsize : ∀ b, ∀ a ∈ pairs p,
      amplitudeSize ε Z (b+1) a ≤ D b a * μ⁻¹^spent a.1 a.2)
    (hval : ∀ a ∈ pairs p, value 0 (u a) = Z a.1 a.2)
    (hr : |r| ≤ μ) :
    ∑ a ∈ pairs p, |r|^a.1 * entry ω u a ≤ inputRadius p 1 (liftedSize p Ω D 0) * μ := by
  have ht := pair_input (p := p) (A := liftedSize p Ω D 0) (X := entry ω u)
    hμ (by norm_num : (0:ℝ) ≤ 1)
    (fun a ha => lifted_entry H hω hμ hu ha (hD 0 a ha) (hval a ha) (hsize 0 a ha))
  refine le_trans (sum_le_sum fun a _ => ?_) ht
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hr _)
    (A_nonneg H.scale _ _)

theorem entry_threshold {D : coefficientData} (hμ : 0 ≤ μ)
    (h : 2 * waveRadius p 1 Ω D * μ ≤ 1/2) :
    inputRadius p 1 (liftedSize p Ω D 0) * μ ≤ 1/32 := by
  unfold waveRadius firstRadius at h
  linarith

end GsqgSingular.Carrier
