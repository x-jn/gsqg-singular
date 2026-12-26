/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetRadius

@[expose] public section

/-!
# The spatially differentiated Fourier norm of each coefficient

We charge the exponential weight to the total amplitude degree.
The polynomial horizontal weight contributes only to the moment in
the arity n, so it has no effect on the radius of convergence.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Finset Filter Horizontal Horizontal.VerticalJet GraphKernel

variable {p n m a j : ℕ} {k : ℤ} {α ε ω Ω ρ Q t B L r : ℝ}
    {φ : ℝ → ℝ} {Z : Carrier.Coeff} {R : coefficientData}

def spatial (ρ : ℝ) (a : ℕ) (k : ℤ) :=
  Real.exp (ρ*|(k:ℝ)|) * P 1 k ^ a

def formNorm (ε ρ : ℝ) (a m : ℕ) (F : Carrier.Coeff) (j : ℕ) :=
  ∑ k ∈ Carrier.shell j, spatial ρ a k * Carrier.size ε m (F j k)

def normWord (α ε ω : ℝ) (φ : ℝ → ℝ) (Z : Carrier.Coeff) (a m : ℕ) : wordCost :=
  fun _ v => P 1 (Carrier.freq v) ^ a * Carrier.size ε m (Carrier.term α ε ω φ Z v)

theorem shell_le (hρ : 0 ≤ ρ) (a : ℕ) (hk : k ∈ Carrier.shell j) :
    spatial ρ a k ≤ Real.exp ρ ^ j * P 1 k ^ a := by
  have hh : |(k:ℝ)| ≤ (j:ℝ) := by exact_mod_cast (Carrier.mem_shell.mp hk).1
  unfold spatial
  rw [← Real.exp_natCast_mul,mul_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hρ))
    (pow_nonneg (P_nonneg zero_le_one _) _)

theorem arity_le {v : Carrier.Word n} (hv : v ∈ Carrier.tuples p n) :
    P 1 (Carrier.freq v) ≤ (1+(p:ℝ)) * ((n:ℝ)+1) := by
  have h₀ := (Carrier.mem_shell.mp (Carrier.tuple_shell hv)).1
  have h₁ : |(Carrier.freq v:ℝ)| ≤ (p:ℝ)*n := by
    exact_mod_cast h₀.trans (Int.ofNat_le.mpr (Carrier.tuple_degrees hv).2)
  unfold P
  linarith only [h₁, Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) n]

theorem normWord_nonneg (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (a m : ℕ)
    (n : ℕ) (hn : 2 ≤ n) (v : Carrier.Word n) :
    0 ≤ normWord α ε ω φ Z a m n v :=
  mul_nonneg (pow_nonneg (P_nonneg zero_le_one _) _)
    ((H.term_regular (v := v) (Z := Z) (by omega) (fun _ => hZ _ _)).size_nonneg H.small H.upper)

theorem normWord_bound (H : Carrier.Region α ε ω φ) (hm : 0 < m)
    (hq : ProfileJet ε m (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q) (ht : 1 ≤ t)
    {u : pairJet ε m} (hu : ∀ z ∈ Carrier.pairs p, value 0 (u z) = Z z.1 z.2)
    (a : ℕ) (n : ℕ) (hn : 2 ≤ n) (v : Carrier.Word n) (hv : v ∈ Carrier.tuples p n) :
    normWord α ε ω φ Z a m n v ≤
      ((1+(p:ℝ))^a * tameConstant (H.data hm hq) t) *
        ((n:ℝ)+1)^(a+m) * ∏ j, mixedEntry hm t ω u (v j) := by
  have h₀ : 0 < n := by omega
  let D := H.data hm hq
  unfold normWord
  rw [← kernel_value H hm hq hu hv h₀, Carrier.size_value H.small H.upper]
  refine (mul_le_mul (pow_le_pow_left₀ (P_nonneg zero_le_one _) (arity_le hv) a)
    ((norm_le_A H.scale (Carrier.freq v) _).trans (kernel_budget D H.scale ht u v h₀))
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,pow_add]
  change (1+(p:ℝ))^a * ((n:ℝ)+1)^a *
    (tameConstant D t * ((n:ℝ)+1)^m * ∏ j, mixedEntry hm t ω u (v j)) =
    ((1+(p:ℝ))^a * tameConstant D t) *
        (((n:ℝ)+1)^a * ((n:ℝ)+1)^m) * ∏ j, mixedEntry hm t ω u (v j)
  ring

theorem norm_shell (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hρ : 0 ≤ ρ) (p a m j : ℕ) :
    formNorm ε ρ a m (Carrier.form α ε ω φ p Z) j ≤
      Real.exp ρ ^ j * column (wordMass p (normWord α ε ω φ Z a m)) j := by
  rw [column_eq,mul_sum]
  refine sum_le_sum fun k hk => ?_
  have ht (n) (hn : n ∈ Icc 2 j) (v) (_ : v ∈ Carrier.fiber p n j k) :
      Carrier.Regular ε (Carrier.term α ε ω φ Z v) :=
    H.term_regular (by have := (mem_Icc.mp hn).1; omega) fun _ => hZ _ _
  have h₀ := H.form_regular (Z := Z) (p := p) (j := j) (k := k) (fun i _ l => hZ i l)
  have h₁ := Carrier.size_sum H.small H.upper (fun n hn => Carrier.Regular.sum (ht n hn)) m
  refine (mul_le_mul (shell_le hρ a hk)
    (h₁.trans (sum_le_sum fun n hn => Carrier.size_sum H.small H.upper (ht n hn) m))
    (h₀.size_nonneg H.small H.upper)
    (mul_nonneg (by positivity) (pow_nonneg (P_nonneg zero_le_one _) _))).trans_eq ?_
  rw [mul_assoc]
  congr 1
  simp only [componentMass,mul_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun v hv => ?_
  rw [normWord,(Carrier.mem_fiber.mp hv).2.2]

end GsqgSingular.PacketBudget
