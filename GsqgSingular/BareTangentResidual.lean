/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentPotential

@[expose] public section

/-!
# Differentiating a product with a flat factor

If g vanishes to order j at the test point, only k−j derivatives of f
are used. In the transport estimate the second factor is the difference
between the velocity and its affine approximation, hence j = 2. This
allows us to control the first factor, a gradient, below the top order.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.BareTangent

def Cap (W : Set Point) (z : Point) (k j : ℕ) (f : Field) (M : ℝ) : Prop :=
  ∀ r, r+j ≤ k → ∀ v : Fin r → Point, (∀ i, v i ∈ W) → |iteratedFDeriv ℝ r f z v| ≤ M

def Flat (W : Set Point) (z : Point) (k j : ℕ) (g : Field) (N ε : ℝ) : Prop :=
  ∀ r ≤ k, ∀ v : Fin r → Point, (∀ i, v i ∈ W) →
    |iteratedFDeriv ℝ r g z v| ≤ if j ≤ r then N * ε^(r-j) else 0

variable {W : Set Point} {z u : Point} {k j : ℕ} {f g : Field} {M N ε : ℝ}

theorem Cap.next (h : Cap W z (k+1) j f M) (hf : ContDiff ℝ ∞ f) (hu : u ∈ W) :
    Cap W z k j (d f u) M := by
  intro r hr v hv
  rw [jet_d hf]
  exact h (r+1) (by omega) _ (snoc_mem hv hu)

theorem Cap.drop (h : Cap W z (k+1) (j+1) f M) : Cap W z k j f M :=
  fun r hr => h r (by omega)

theorem Flat.lower (h : Flat W z (k+1) j g N ε) : Flat W z k j g N ε :=
  fun r hr => h r (by omega)

theorem Flat.next (h : Flat W z (k+1) (j+1) g N ε) (hg : ContDiff ℝ ∞ g) (hu : u ∈ W) :
    Flat W z k j (d g u) N ε := by
  intro r hr v hv
  rw [jet_d hg]
  simpa only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub] using
    h (r+1) (by omega) _ (snoc_mem hv hu)

theorem Flat.next_zero (h : Flat W z (k+1) 0 g N ε) (hg : ContDiff ℝ ∞ g) (hu : u ∈ W) :
    Flat W z k 0 (d g u) (N*ε) ε := by
  intro r hr v hv
  rw [jet_d hg]
  have ht := h (r+1) (by omega) _ (snoc_mem hv hu)
  simpa only [Nat.zero_le, ite_true, Nat.sub_zero, pow_succ', mul_assoc] using ht

theorem jet_mul_step (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (z : Point) (v : Fin (k+1) → Point) :
    |iteratedFDeriv ℝ (k+1) (f*g) z v| ≤
      |iteratedFDeriv ℝ k (d f (v (Fin.last k)) * g) z (Fin.init v)| +
      |iteratedFDeriv ℝ k (f * d g (v (Fin.last k))) z (Fin.init v)| := by
  rw [jet_succ (f := f*g) (hf.mul hg), d_mul hf hg]
  exact jet_add_abs (f := d f _ * g) (g := f * d g _)
    ((d_smooth hf _).mul hg) (hf.mul (d_smooth hg _)) _ _

theorem flat_product (hM : 0 ≤ M) (hN : 0 ≤ N) (he : 0 ≤ ε)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hF : Cap W z k j f M) (hG : Flat W z k j g N ε)
    (v : Fin k → Point) (hv : ∀ i, v i ∈ W) :
    |iteratedFDeriv ℝ k (f*g) z v| ≤ M*N*(k:ℝ)^j*(1+ε)^k := by
  induction j generalizing k f g N with
  | zero =>
    induction k generalizing f g N with
    | zero =>
      have h₁ := hF 0 (by simp) v hv
      have h₂ := hG 0 le_rfl v hv
      simp only [iteratedFDeriv_zero_apply, le_rfl, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one,
        Pi.mul_apply, abs_mul] at h₁ h₂ ⊢
      exact mul_le_mul h₁ h₂ (abs_nonneg _) hM
    | succ k ih =>
      let u := v (Fin.last k)
      have hu : u ∈ W := hv _
      have hv' : ∀ i, Fin.init v i ∈ W := fun i => hv _
      have h₁ := ih hN (d_smooth hf u) hg (hF.next hf hu) hG.lower _ hv'
      have h₂ := ih (mul_nonneg hN he) hf (d_smooth hg u)
        (fun r hr => hF r (by omega)) (hG.next_zero hg hu) _ hv'
      exact (jet_mul_step hf hg z v).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  | succ j ih =>
    induction k generalizing f g with
    | zero =>
      have h₂ := hG 0 le_rfl v hv
      simp only [iteratedFDeriv_zero_apply] at h₂
      have hz := abs_nonpos_iff.mp h₂
      simp [hz]
    | succ k ihk =>
      let u := v (Fin.last k)
      have hu : u ∈ W := hv _
      have hv' : ∀ i, Fin.init v i ∈ W := fun i => hv _
      have h₁ := ihk (d_smooth hf u) hg (hF.next hf hu) hG.lower _ hv'
      have h₂ := ih hN hf (d_smooth hg u) hF.drop (hG.next hg hu) _ hv'
      refine (jet_mul_step hf hg z v).trans ((add_le_add h₁ h₂).trans ?_)
      push_cast
      calc
        _ = M*N*((k:ℝ)+1)*(k:ℝ)^j*(1+ε)^k := by ring
        _ ≤ M*N*((k:ℝ)+1)*((k:ℝ)+1)^j*(1+ε)^(k+1) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity))
            (pow_le_pow_right₀ (by linarith) (Nat.le_succ _)) (by positivity) (by positivity)
        _ = _ := by ring

end GsqgSingular.BareTangent
