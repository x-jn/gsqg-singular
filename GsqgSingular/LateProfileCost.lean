/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileIteration

@[expose] public section

/-!
# Summing the omitted primitive in the ordinary spatial norm

All products are estimated after Fourier projection. In particular
no decay is claimed in a capped exponential norm above the cap.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.LateProfile.Primitive
open GraphLevel GraphLevel.Estimates Plane Real

variable {s : Set Point} {e A B : ℝ} {m : ℕ} {f g : Field}

theorem add_bound (hu : UniqueDiffOn ℝ s) (hf : Bounded s m A f)
    (hg : Bounded s m B g) : Bounded s m (A+B) (f+g) := by
  refine ⟨hf.reg.add hg.reg,fun j hj z hz => ?_⟩
  have hk : (j : ℕ∞ω) ≤ m := by exact_mod_cast hj
  rw [iteratedFDerivWithin_add_apply ((hf.reg.of_le hk) z hz) ((hg.reg.of_le hk) z hz) hu hz]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound j hj z hz) (hg.bound j hj z hz))

theorem sum_bound (hu : UniqueDiffOn ℝ s) {F : ℕ → Field} {b : ℕ → ℝ}
    (n : ℕ) (hf : ∀ i < n, Bounded s m (b i) (F i)) :
    Bounded s m (∑ i ∈ Finset.range n, b i) (∑ i ∈ Finset.range n, F i) := by
  induction n with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty] using
      (bounded_zero (S := s) (m := m) (le_refl (0:ℝ)))
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact add_bound hu (ih fun i h => hf i (Nat.lt_succ_of_lt h)) (hf n (Nat.lt_succ_self n))

theorem mul_bound (hu : UniqueDiffOn ℝ s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : Bounded s m A f) (hg : Bounded s m B g) :
    Bounded s m (2^m*A*B) (fun z => f z * g z) := by
  refine ⟨hf.reg.mul hg.reg,fun j hj z hz => ?_⟩
  refine (norm_iteratedFDerivWithin_mul_le hf.reg hg.reg hu hz
    (show (j : ℕ∞ω) ≤ m by exact_mod_cast hj)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hf.bound i (hi'.trans hj) z hz) (Nat.cast_nonneg _))
        (hg.bound (j-i) ((Nat.sub_le _ _).trans hj) z hz) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,
        Nat.cast_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) hA) hB

theorem geometric (N : ℕ) : ∑ i ∈ Finset.range N, (1/2:ℝ)^i ≤ 2 := by
  have h (n : ℕ) : (∑ i ∈ Finset.range n, (1/2:ℝ)^i) + 2*(1/2:ℝ)^n = 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,pow_succ]; linarith
  exact (le_add_of_nonneg_right (show 0 ≤ 2*(1/2:ℝ)^N by positivity)).trans_eq (h N)

def total (N : ℕ) (η : ℕ → ℝ → ℝ) (F J : ℕ → Field) : Field :=
  F N + ∑ i ∈ Finset.range N, (fun z : Point => η (i+1) z.1 * (F i - J i) z)

variable {N : ℕ} {η : ℕ → ℝ → ℝ} {F J : ℕ → Field}

theorem total_bound (he : 0 < e)
    {M ρ : ℝ} (hN : N = PacketBudget.rounds M)
    (hM : 1 ≤ M) (hρ : 122000 ≤ ρ*M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hcost : 2^m*B*A ≤ exp (500*M))
    {a : ℕ → ℝ} (ha : ∀ i < N, 0 ≤ a i)
    (hdec : a N ≤ (1/2:ℝ)^N) (hs : (∑ i ∈ Finset.range N, a i) ≤ 2)
    (hF : Bounded (domain e) m (2^m*B*A*a N) (F N))
    (hη : ∀ i < N, Bounded (domain e) m B (fun z => η (i+1) z.1))
    (hD : ∀ i < N,
      Bounded (domain e) m (A * exp (-ρ * M^2 / 2) * a i) (F i-J i)) :
    Bounded (domain e) m (exp (-60000*M)) (total N η F J) := by
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have h (i : ℕ) (hi : i < N) := mul_bound hu hB
    (mul_nonneg (mul_nonneg hA (exp_pos _).le) (ha _ hi)) (hη i hi) (hD i hi)
  have ht := add_bound hu hF (sum_bound hu N h)
  apply ht.enlarge
  have hdec' : a N ≤ (1/2:ℝ)^PacketBudget.rounds M := by simpa only [hN] using hdec
  refine PacketBudget.terminal_error hM hρ (by positivity) hcost hdec' hs ?_
  rw [Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => le_of_eq ?_)
  ring

theorem replace_primitive {I : Set ℝ} {P t l ν β : ℝ}
    {K : ℝ → ℝ → ℝ} {p lam : ℝ → ℝ} {Z : Event → ℝ} {Ψ R : Field}
    (hr : ResidualEquation I e K p lam Z t ν β Ψ (differentiated ν l R))
    (h : ∀ x, |x| ≤ P → ∀ y ∈ bands e,
      R (x,y) = F N (x,y) +
        ∑ i ∈ Finset.range N, η (i+1) x * (F i (x,y) - J i (x,y))) :
    InteriorEquation P I e K p lam Z t ν β Ψ (differentiated ν l (total N η F J)) := by
  intro x hx y hy
  have h' : (fun s => R (s,y)) =ᶠ[𝓝 x] (fun s => total N η F J (s,y)) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with s hs
    simpa only [total,Pi.add_apply,Finset.sum_apply,Pi.sub_apply] using h s hs.le y hy
  have he : differentiated ν l (total N η F J) (x,y) = differentiated ν l R (x,y) :=
    congrArg (fun v => -ν*l*v) h'.deriv_eq.symm
  rw [he]
  exact hr x y hy

end GsqgSingular.LateProfile.Primitive
