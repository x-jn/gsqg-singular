/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothFlexibleSign

@[expose] public section

/-!
# Expanding a matrix product of integral operators

Almost-everywhere equality of the input components suffices for each
row integration. Absolute integrability of the finitely many path
terms is checked before every exchange of a sum and an integral.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.Band.Smooth.Paths

variable {P : Type*} {b c : ℕ → P} {d n N : ℕ} {ν : Measure ℝ}

def step (ν : Measure ℝ) (K : P → ℝ → ℝ → ℂ) (M : P → ℝ → ℂ) (p : P)
    (f : ℝ → ℂ) (t : ℝ) := M p t * ∫ z, K p t z * f z ∂ν

def single (ν : Measure ℝ) (K : P → ℝ → ℝ → ℂ) (M : P → ℝ → ℂ) (b : ℕ → P)
    (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | n+1 => step ν K M (b n) (single ν K M b f n)

def product (ν : Measure ℝ) (K : P → ℝ → ℝ → ℂ) (M : P → ℝ → ℂ)
    (a : ℕ → Fin d → Fin d → P) (f : Fin d → ℝ → ℂ) : ℕ → Fin d → ℝ → ℂ
  | 0 => f
  | n+1 => fun i t => ∑ j, step ν K M (a n i j) (product ν K M a f n j) t

variable {K : P → ℝ → ℝ → ℂ} {M : P → ℝ → ℂ} {a : ℕ → Fin d → Fin d → P}
    {f : Fin d → ℝ → ℂ} {G : P → Prop}

theorem single_congr (h : ∀ l < n, b l = c l) (x : ℝ → ℂ) :
    single ν K M b x n = single ν K M c x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [single,single,h n (Nat.lt_succ_self _),ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem single_before (p : P) (x : ℝ → ℂ) :
    single ν K M (Function.update b n p) x n = single ν K M b x n :=
  single_congr (fun _ hi => Function.update_of_ne hi.ne _ _) x

theorem single_append (p : P) (x : ℝ → ℂ) :
    single ν K M (Function.update b n p) x (n+1) = step ν K M p (single ν K M b x n) := by
  rw [single,single_before,Function.update_self]

theorem step_sum {ι : Type*} [Fintype ι] (p : P) (M : P → ℝ → ℂ) {t : ℝ}
    {x : ℝ → ℂ} {v : ι → ℝ → ℂ} (he : x =ᵐ[ν] fun z => ∑ l, v l z)
    (hi : ∀ l, Integrable (fun z => K p t z * v l z) ν) :
    Integrable (fun z => K p t z * x z) ν ∧
      step ν K M p x t = ∑ l, step ν K M p (v l) t := by
  have hh (l : ι) (_ : l ∈ Finset.univ) := hi l
  have eq : (fun z => K p t z * x z) =ᵐ[ν] fun z => ∑ l, K p t z * v l z := by
    filter_upwards [he] with z hz
    rw [hz,Finset.mul_sum]
  refine ⟨(integrable_finsetSum _ hh).congr eq.symm,?_⟩
  rw [step,integral_congr_ae eq,integral_finsetSum _ hh,Finset.mul_sum]
  rfl

abbrev Index (d n : ℕ) := Fin n → Fin d

theorem expansion
    (ha : ∀ l < N, ∀ i j, G (a l i j))
    (hr : ∀ (b : ℕ → P), (∀ l < N, G (b l)) → ∀ i, ∀ r < N, ∀ᵐ t ∂ν,
      Integrable (fun z => K (b r) t z * single ν K M b (f i) r z) ν)
    (hn : n ≤ N) :
    (∀ l < n, ∀ i j, ∀ᵐ t ∂ν, Integrable
      (fun z => K (a l i j) t z * product ν K M a f l j z) ν) ∧
    ∃ (u : Fin d → Index d n → Fin d) (b : Fin d → Index d n → ℕ → P),
      (∀ i γ l, l < N → G (b i γ l)) ∧
      ∀ i, product ν K M a f n i =ᵐ[ν]
        fun z => ∑ γ, single ν K M (b i γ) (f (u i γ)) n z := by
  induction n with
  | zero =>
    refine ⟨fun i hi => (Nat.not_lt_zero i hi).elim,
      fun i _ => i,fun i _ l => a l i i,fun i _ l hl => ha l hl i i,?_⟩
    intro i
    exact Eventually.of_forall fun z => by simp [product,single,Index]
  | succ n ih =>
    obtain ⟨hi,u,b,hb,he⟩ := ih (Nat.le_of_succ_le hn)
    let e : Fin d × Index d n ≃ Index d (n+1) := Fin.consEquiv (fun _ => Fin d)
    let B := fun i j γ => Function.update (b j γ) n (a n i j)
    have hB (i j : Fin d) (γ : Index d n) (l : ℕ) (hl : l < N) : G (B i j γ l) := by
      by_cases h : l = n
      · subst l
        simpa only [B,Function.update_self] using ha n hl i j
      simpa only [B,Function.update_of_ne h] using hb j γ l hl
    have h₁ (i j : Fin d) : ∀ᵐ t ∂ν, ∀ γ : Index d n,
        Integrable (fun z => K (a n i j) t z * single ν K M (b j γ) (f (u j γ)) n z) ν := by
      refine ae_all_iff.mpr fun γ => ?_
      simpa only [B,Function.update_self,single_before] using
        hr _ (hB i j γ) (u j γ) n (Nat.lt_of_succ_le hn)
    refine ⟨?_,fun _ γ => u (e.symm γ).1 (e.symm γ).2,
      fun i γ => B i (e.symm γ).1 (e.symm γ).2,fun _ _ => hB _ _ _,?_⟩
    · intro l hl i j
      rcases (Nat.le_of_lt_succ hl).eq_or_lt with h|h
      · subst l
        filter_upwards [h₁ i j] with t ht
        exact (step_sum (K := K) (t := t) (a n i j) M (he j) ht).1
      exact hi l h i j
    intro i
    filter_upwards [ae_all_iff.mpr (h₁ i)] with t ht
    simp only [product]
    rw [← e.sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa only [B,Equiv.symm_apply_apply,single_append] using
      (step_sum (K := K) (t := t) (a n i j) M (he j) (ht j)).2

end GsqgSingular.Band.Smooth.Paths
