/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetKernel
public import GsqgSingular.PacketBudgetTail
public import GsqgSingular.CarrierSize

@[expose] public section

/-!
# Quantitative transfer from vertical norms to the finite graph potential

The size is the norm of an actual representative, unique on the two strips.
The kernel constant is independent of the horizontal frequency ω ≤ Ω.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Finset Filter Horizontal Horizontal.VerticalJet GraphKernel MeasureTheory

variable {p n m j : ℕ} {k : ℤ} {α ε ω Ω Q t B L T r x y : ℝ}
    {φ : ℝ → ℝ} {Z : Carrier.Coeff}

def amplitudeSize (ε : ℝ) (Z : Carrier.Coeff) (m : ℕ) (z : ℕ × ℤ) :=
  Carrier.size ε m (Z z.1 z.2)

def pitchFactor (Ω : ℝ) (p m : ℕ) := (1 + |Ω| * (p:ℝ))^m

def kernelScale (α : ℝ) (m : ℕ) (Q : ℝ) :=
  (m+1:ℝ) * greenConstant α * Q * ∫ z, GraphKernel.majorant α z ∂strip

def kernelWeight (p : ℕ) (Ω α : ℝ) (m : ℕ) (Q : ℝ) : wordCost :=
  fun n _ => kernelScale α m Q * ((n:ℝ)+1)^m * (16 * pitchFactor Ω p m)^n

theorem scale_nonneg (ha : 1 < α) (hb : α < 2) (m : ℕ) (hQ : 0 ≤ Q) :
    0 ≤ kernelScale α m Q := by
  have := greenConstant_pos ha hb
  exact mul_nonneg (by positivity) (integral_nonneg (GraphKernel.majorant_nonneg _))

theorem kernelWeight_nonneg (ha : 1 < α) (hb : α < 2) (p m : ℕ) (hQ : 0 ≤ Q)
    (n : ℕ) (v : Carrier.Word n) : 0 ≤ kernelWeight p Ω α m Q n v := by
  have := scale_nonneg ha hb m hQ
  unfold kernelWeight pitchFactor
  positivity

theorem pitch_factor (hω : 0 ≤ ω) (hu : ω ≤ Ω) (m : ℕ) {z : ℕ × ℤ}
    (hz : z ∈ Carrier.pairs p) : P ω z.2 ^ m ≤ pitchFactor Ω p m := by
  obtain ⟨_,hp,hk⟩ := Carrier.mem_pairs.mp hz
  have h₀ := (Carrier.mem_shell.mp (Carrier.mem_harmonics.mp hk).2).1
  have h₁ : |(z.2:ℝ)| ≤ (p:ℝ) := by
    exact_mod_cast h₀.trans (Int.ofNat_le.mpr hp)
  unfold pitchFactor
  refine pow_le_pow_left₀ (P_nonneg hω _) ?_ m
  unfold P
  apply add_le_add le_rfl
  exact mul_le_mul (hu.trans (le_abs_self _)) h₁ (abs_nonneg _) (abs_nonneg _)

theorem entry_size (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω)
    {u : pairJet ε m} {z : ℕ × ℤ} (hz : z ∈ Carrier.pairs p)
    (hu : value 0 (u z) = Z z.1 z.2) :
    entry ω u z ≤ pitchFactor Ω p m * amplitudeSize ε Z m z := by
  rw [amplitudeSize,← hu,Carrier.size_value H.small H.upper]
  exact (A_le H.scale _ _).trans
    (mul_le_mul_of_nonneg_right (pitch_factor H.scale hω m hz) (norm_nonneg _))

theorem mixed_size (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω) (hm : 0 < m)
    {u : pairJet ε m} {z : ℕ × ℤ} (hz : z ∈ Carrier.pairs p)
    (hu : value 0 (u z) = Z z.1 z.2) :
    mixedEntry hm 1 ω u z ≤ 16 * pitchFactor Ω p m * amplitudeSize ε Z m z := by
  unfold mixedEntry tameCost
  rw [div_one]
  have h₁ := firstJet_bound hm H.scale z.2 (u z)
  have h₂ := entry_size H hω hz hu
  unfold entry at h₂
  linarith only [h₁,h₂]

theorem size_term (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω) (hm : 0 < m)
    (hq : ProfileJet ε m (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) {v : Carrier.Word n}
    (hv : v ∈ Carrier.tuples p n) (hn : 0 < n) :
    Carrier.size ε m (Carrier.term α ε ω φ Z v) ≤
      productMass (kernelWeight p Ω α m Q) (amplitudeSize ε Z m) n v := by
  choose u hu using fun z : ℕ × ℤ => hZ z.1 z.2 m
  have ht := Carrier.mem_tuples.mp hv
  let D := H.data hm hq
  have he : tameConstant D 1 = kernelScale α m Q := by
    simp only [tameConstant,D,Carrier.Region.data,one_pow,mul_one,kernelScale]
  rw [← kernel_value H hm hq (u := u) (fun z _ => hu z) hv hn,
    Carrier.size_value H.small H.upper]
  refine ((norm_le_A H.scale (Carrier.freq v) _).trans
    (kernel_budget D H.scale le_rfl u v hn)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (s := univ)
      (fun j _ => mixed_nonneg D.order le_rfl H.scale u (v j))
      (fun j _ => mixed_size H hω D.order (ht j) (hu (v j))))
    (mul_nonneg (tameConstant_nonneg D le_rfl) (by positivity))).trans_eq ?_
  rw [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  exact (mul_assoc _ _ _).symm

theorem size_form (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω) (hm : 0 < m)
    (hq : ProfileJet ε m (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (p j : ℕ) (k : ℤ) :
    Carrier.size ε m (Carrier.form α ε ω φ p Z j k) ≤
      componentMass p j k (productMass (kernelWeight p Ω α m Q) (amplitudeSize ε Z m)) := by
  have ht (n) (hn : n ∈ Icc 2 j) (v) (_ : v ∈ Carrier.fiber p n j k) :
      Carrier.Regular ε (Carrier.term α ε ω φ Z v) :=
    H.term_regular (by have := (mem_Icc.mp hn).1; omega) fun _ => hZ _ _
  unfold Carrier.form
  refine (Carrier.size_sum H.small H.upper (fun n hn => Carrier.Regular.sum (ht n hn)) m).trans ?_
  refine sum_le_sum fun n hn =>
    (Carrier.size_sum H.small H.upper (ht n hn) m).trans
      (sum_le_sum fun v hv => size_term H hω hm hq hZ (Carrier.mem_fiber.mp hv).1 ?_)
  have := (mem_Icc.mp hn).1
  omega

end GsqgSingular.PacketBudget
