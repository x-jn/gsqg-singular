/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetTable

@[expose] public section

/-!
# Uniform input envelopes for every mode of the finite wave

The resonant loss at degree j is at most j − 1. The amplitude r is
kept outside the estimate so that all constants below are independent
of the small parameter μ. The price of passing to the current scale
is only a fixed power of Ω.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphKernel (Tuple ProfileJet)

variable {p m a : ℕ} {α ε ω σ Q B K ρ Ω r μ d : ℝ}
    {φ χ : ℝ → ℝ} {Z : Carrier.Coeff} {D : coefficientData}

def packetCharge (p a m : ℕ) (ρ Ω : ℝ) (D : coefficientData) (i : Pair p) :=
  8 * Ω^(m+1) * spatial ρ (a+m) i.val.2 * D m i.val

def packetMass (p a m : ℕ) (ρ Ω B : ℝ) (D : coefficientData) :=
  ∑ i, commMass B (pairDegree p) (packetCharge p a m ρ Ω D) i

theorem packetCharge_nonneg (a m : ℕ) (ρ : ℝ) (hΩ : 1 ≤ Ω)
    (hD : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) (i : Pair p) :
    0 ≤ packetCharge p a m ρ Ω D i :=
  mul_nonneg (mul_nonneg (by positivity) (spatial_nonneg _ _ _)) (hD m _ i.property)

theorem packetMass_nonneg (a m : ℕ) (ρ : ℝ) (hΩ : 1 ≤ Ω) (hB : 0 ≤ B)
    (hD : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) :
    0 ≤ packetMass p a m ρ Ω B D :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (packetCharge_nonneg a m ρ hΩ hD i)

theorem packetMass_scale (p a m : ℕ) (ρ Ω B : ℝ) (D : coefficientData) :
    packetMass p a m ρ Ω B D = Ω^(m+1) * packetMass p a m ρ 1 B D := by
  rw [packetMass,packetMass,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [commMass,commMass,packetCharge,packetCharge,one_pow]
  ring

theorem pulse_factor {j : ℕ} (hj : 1 ≤ j) (k : ℤ)
    (hμ : 0 < μ) (hμ₀ : μ ≤ 1) (hr : 0 ≤ r) (hu : r ≤ μ) :
    r^j * μ⁻¹^spent j k ≤ r := by
  have hs : spent j k ≤ j-1 := by unfold spent; split <;> omega
  have he := (pow_le_pow_left₀ hr hu (j-1)).trans (pow_le_pow_of_le_one hμ.le hμ₀ hs)
  have hp : r^j = r * r^(j-1) := by rw [← pow_succ',Nat.sub_add_cancel hj]
  rw [hp,inv_pow,mul_assoc,← div_eq_mul_inv]
  exact mul_le_of_le_one_right hr ((div_le_one (pow_pos hμ _)).mpr he)

theorem space_transfer (hσ : 0 ≤ σ) (hΩ : 1 ≤ Ω) (h : σ ≤ Ω) (hρ : 0 ≤ ρ)
    (a m : ℕ) (K : ℝ) (k : ℤ) :
    multiplier a K ρ k * P σ k ^ m ≤ Ω^m * spatial ρ (a+m) k := by
  refine (scaled_order hσ hΩ h a m K ρ k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [multiplier,spatial,P,one_mul,mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) hρ)) (by positivity)

variable (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k))
    (hm : 0 < m) (hQ : ProfileJet ε m (fun y => (GraphLevel.signedDensity φ y:ℂ)) Q)
    (hχ : Measurable χ) (hb : ∀ s, |χ s| ≤ 1)

theorem packet_base (d : ℝ) (p : ℕ) (hs : 0 ≤ σ) (r : ℝ) (hΩ : 1 ≤ Ω) (h : σ ≤ Ω) :
    mainFactor (packetTable H hZ hm hQ hχ hb d p hs r) Ω ≤
      Ω^(m+1) * kernelScale α m Q := by
  have h₀ := scale_nonneg H.ha H.hb m (hQ.profile (Nat.zero_le _)).nonneg
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ Ω^m)) h₀
  unfold mainFactor
  rw [pow_succ]
  refine le_trans (le_of_eq ?_) hh
  simp only [packetTable,kernelScale]
  ring

theorem packet_input (d : ℝ) (hs : 0 ≤ σ)
    (hΩ : 1 ≤ Ω) (h : σ ≤ Ω) (hρ : 0 ≤ ρ) (a : ℕ) (K : ℝ)
    (hD : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z)
    (hz : Carrier.Controlled p ε μ Z D)
    (hμ : 0 < μ) (hμ₀ : μ ≤ 1) (hr : 0 ≤ r) (hu : r ≤ μ) (i : Pair p) :
    chargedInput (packetTable H hZ hm hQ hχ hb d p hs r) a K ρ Ω i ≤
      r * packetCharge p a m ρ Ω D i := by
  let T := packetTable H hZ hm hQ hχ hb d p hs r
  let k := i.val.2
  let j := i.val.1
  have hp := hD m _ i.property
  have ht := (Carrier.size_mono H.small H.upper (hZ j k) (Nat.le_succ m)).trans
    (hz m _ i.property)
  have h₁ : ‖T.u i‖ ≤ r * D m i.val := by
    change ‖(r:ℂ)^j • Carrier.Lift.jet m (hZ j k)‖ ≤ _
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,
      Carrier.Lift.jet_norm m H.small H.upper]
    refine (mul_le_mul_of_nonneg_left ht (pow_nonneg hr _)).trans ?_
    rw [mul_comm (D _ _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (pulse_factor (Carrier.mem_pairs.mp i.property).1 k hμ hμ₀ hr hu) hp
  have h₂ := mul_le_mul_of_nonneg_left
    ((A_le hs k (T.u i)).trans (mul_le_mul_of_nonneg_left h₁
      (pow_nonneg (P_nonneg hs _) _))) (mult_pos a K ρ k).le
  rw [← mul_assoc] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right (space_transfer hs hΩ h hρ a m K k)
    (mul_nonneg hr hp))
  unfold chargedInput packetCharge
  rw [mul_assoc (8 * Ω),pow_succ]
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 8*Ω)).trans_eq ?_
  unfold k
  ring

end GsqgSingular.PacketBudget
