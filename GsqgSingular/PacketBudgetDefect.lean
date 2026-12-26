/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetShell

@[expose] public section

/-!
# The marked remainder of the nonlinear wave potential

The estimate is a sum over the actual Fourier coefficients, including
the mean, with the additional factor 1+j. The cutoff is fixed before
the horizontal and vertical derivative orders are chosen.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Finset Filter Horizontal Horizontal.VerticalJet GraphKernel

variable {p n m a j : ℕ} {k : ℤ} {α ε ω Ω ρ Q t B L r : ℝ}
    {φ : ℝ → ℝ} {Z : Carrier.Coeff} {R : coefficientData}

def remainderMass (p : ℕ) (ε ρ B r : ℝ) (a m : ℕ) (F : Carrier.Coeff) (i : ℕ) :=
  r^(i+(p+1)) * weighted B (formNorm ε ρ a m F) (i+(p+1))

def waveConstant (p : ℕ) (a m : ℕ) (α Ω Q ρ B : ℝ) (R : coefficientData) :=
  let D := B * Real.exp ρ
  let t := highFactor p D Ω R m
  majorant p (a+(m+1)) ((1+(p:ℝ))^a * (kernelScale α (m+1) Q * t^(m+1)))
    (waveRadius p D Ω R)

theorem remainderMass_nonneg (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (a m p i : ℕ) :
    0 ≤ remainderMass p ε ρ B r a m (Carrier.form α ε ω φ p Z) i := by
  unfold remainderMass weighted
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg fun k _ => ?_))
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (P_nonneg zero_le_one _) _))
    ((H.form_regular (fun i _ l => hZ i l)).size_nonneg H.small H.upper)

theorem remainderMass_le (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hB : 0 ≤ B) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (a m p i : ℕ) :
    remainderMass p ε ρ B r a m (Carrier.form α ε ω φ p Z) i ≤
      r^(i+(p+1)) * weighted (B*Real.exp ρ)
        (column (wordMass p (normWord α ε ω φ Z a m))) (i+(p+1)) := by
  unfold remainderMass weighted
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (norm_shell H hZ hρ p a m (i+(p+1)))
    (by positivity : 0 ≤ (1+((i+(p+1):ℕ):ℝ))*B^(i+(p+1)))).trans_eq ?_
  rw [mul_pow]
  ring

theorem word_ratio {p m : ℕ} {M : wordCost} {X : ℕ × ℤ → ℝ}
    {B L C T : ℝ} (hL : 1 ≤ L) (hp : 1 ≤ p)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hs : T*L^(-40:ℝ) ≤ 1/2)
    (hX : ∀ z ∈ Carrier.pairs p, 0 ≤ X z)
    (hM₀ : ∀ n ≥ 2, ∀ v ∈ Carrier.tuples p n, 0 ≤ M n v)
    (hM : ∀ n ≥ 2, ∀ v ∈ Carrier.tuples p n,
      M n v ≤ C * ((n:ℝ)+1)^m * ∏ i, X (v i))
    (hsmall : ∑ z ∈ Carrier.pairs p, (B*L^(-40:ℝ))^z.1 * X z ≤ T*L^(-40:ℝ))
    {r : ℝ} (hr : 0 ≤ r) (hr₀ : r ≤ L^(-78:ℝ)) :
    let w := weighted B (column (wordMass p M))
    Summable (fun i => r^(i+(p+1)) * w (i+(p+1))) ∧
    ∑' i, r^(i+(p+1)) * w (i+(p+1)) ≤ majorant p m C T * r^2 * (r/L^(-40:ℝ))^(p-1) := by
  have hμ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) (-40:ℝ)
  have h₀ := wordMass_nonneg hM₀
  obtain ⟨h₁,h₂⟩ := regroup hμ.le hB hC hT hs h₀ (wordMass_support p M)
    (word_row_bound hμ.le hB hC hX hM hsmall)
  have hh (j : ℕ) : 0 ≤ weighted B (column (wordMass p M)) j :=
    mul_nonneg (by positivity) (sum_nonneg fun n _ => h₀ n j)
  obtain ⟨hv,hu⟩ := ratio_bound hL hr₀
  exact absolute_tail hp hμ hr le_rfl (hv.trans hu)
    (PacketBudget.majorant_nonneg p m hC T) hh h₁ h₂

theorem ratio_to_defect {p : ℕ} {C : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hr : 0 ≤ r) (hr₀ : r ≤ L^(-78:ℝ)) :
    C * r^2 * (r/L^(-40:ℝ))^(p-1) ≤ C * r^2 * L^defect p := by
  have h := zero_lt_one.trans_le hL
  rw [defect,Real.rpow_mul_natCast h.le]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (ratio_bound hL hr₀).1 _) (by positivity)

theorem weighted_wave_remainder (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hR : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ R b z)
    (hs : waveRadius p (B*Real.exp ρ) Ω R * L^(-40:ℝ) ≤ 1/2)
    (hsize : ∀ b, ∀ z ∈ Carrier.pairs p,
      amplitudeSize ε Z (b+1) z ≤ R b z * (L^(-40:ℝ))⁻¹^spent z.1 z.2)
    (a : ℕ) (hq : ProfileJet ε (m+1) (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    (hr : 0 ≤ r) (hr₀ : r ≤ L^(-78:ℝ)) :
    let w := remainderMass p ε ρ B r a (m+1) (Carrier.form α ε ω φ p Z)
    Summable w ∧
    ∑' i, w i ≤ waveConstant p a m α Ω Q ρ B R * r^2 * (r/L^(-40:ℝ))^(p-1) := by
  intro w
  let D := B*Real.exp ρ
  let t := highFactor p D Ω R m
  let d := H.data (Nat.succ_pos m) hq
  have hD : 0 ≤ D := by unfold D; positivity
  have ht : 1 ≤ t := one_le_high p D Ω R m
  have hμ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) (-40:ℝ)
  have hu : L^(-40:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  choose u hval using fun z : ℕ × ℤ => hZ z.1 z.2 (m+1)
  have hv (z) (_ : z ∈ Carrier.pairs p) : value 0 (u z) = Z z.1 z.2 := hval z
  have hsmall := wave_input H hω hD hR hμ hu hsize hv
  have hT : 0 ≤ waveRadius p D Ω R :=
    firstRadius_nonneg hD (lifted_nonneg Ω hR 0)
  have hC : 0 ≤ (1+(p:ℝ))^a * tameConstant d t :=
    mul_nonneg (by positivity) (tameConstant_nonneg d ht)
  obtain ⟨h₁,h₂⟩ := word_ratio hL hp hD hC hT hs
    (fun z _ => mixed_nonneg (Nat.succ_pos m) ht H.scale u z)
    (fun n hn v _ => normWord_nonneg H hZ a (m+1) n hn v)
    (normWord_bound H (Nat.succ_pos m) hq ht hv a) hsmall hr hr₀
  have h₃ := remainderMass_le H hZ hB hr hρ a (m+1) p
  have hw : Summable w := Summable.of_nonneg_of_le
    (remainderMass_nonneg H hZ hB hr a (m+1) p) h₃ h₁
  have he : tameConstant d t = kernelScale α (m+1) Q * t^(m+1) := by
    simp only [tameConstant,d,Carrier.Region.data,kernelScale]
    exact mul_right_comm _ _ _
  rw [he] at h₂
  exact ⟨hw,(hw.tsum_le_tsum h₃ h₁).trans h₂⟩

end GsqgSingular.PacketBudget
