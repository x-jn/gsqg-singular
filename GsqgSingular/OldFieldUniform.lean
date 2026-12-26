/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldBudget
public import GsqgSingular.OldFieldH3

@[expose] public section

/-!
# Uniform high-order bounds on the moving plateau

The exponential gain is simultaneous in the layer index and the order.
Only the lower threshold on the base and the first derivative constant
depend on the fixed exponent.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff
namespace GsqgSingular.OldField
open Scales MovingFrame PV
open PV.Convolution (exteriorVelocity exterior_smooth)

variable {α : ℝ}

/-- The two different sources of gain are kept separate. -/
theorem total_gevrey (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ d ρ H ν : ℝ} {e x : Point}
      {S : Finset ℕ} {g : ℕ → Field} {r b l : ℕ → ℝ} {u : ℕ → Point} {f : Field},
      Layers α ρ H S g r b l u → 0 < δ → 0 < d → dot e e = 1 →
      Measurable f → (∀ y, |f y| ≤ ν*δ^α) → x ∈ interior S r l u →
      ∀ n : ℕ, 1 ≤ n →
      δ^((n:ℝ)-1) * ‖iteratedFDeriv ℝ n
        (old α S g + exteriorVelocity α (δ*d) (transpose e) f) x‖ ≤
      C^(n+1) * (n.factorial:ℝ)^2 * (H*(δ/ρ)^((n:ℝ)-1) + ν*d^(1-α-n)) := by
  obtain ⟨A,hA,hg⟩ := old_gevrey ha hb
  obtain ⟨B,hB,hv⟩ := far_gevrey ha hb
  refine ⟨A+B,by positivity,?_⟩
  intro δ d ρ H ν e x S g r b l u f h hδ hd he hf hν hx n hn
  have h₁ : ContDiffAt ℝ n (old α S g) x :=
    ((h.solenoidal ha hb).smooth.of_le (by simp)).contDiffAt
  have h₂ : ContDiffAt ℝ n (exteriorVelocity α (δ*d) (transpose e) f) x :=
    ((exterior_smooth ha (mul_pos hδ hd) (radius_transpose he) hf hν).of_le (by simp)).contDiffAt
  rw [iteratedFDeriv_add_apply h₁ h₂]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg hδ.le _)).trans ?_
  rw [mul_add,mul_add]
  refine add_le_add ((hg h hx n hn δ hδ).trans ?_) ((hv hδ hd he hf hν n x).trans ?_)
  · have hH := h.rate
    have hρ := h.positive
    gcongr
    linarith
  · have hν' : 0 ≤ ν :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hν 0)) (Real.rpow_pos_of_pos hδ _)
    rw [mul_assoc _ ν]
    gcongr
    linarith

private theorem power_cost {q C d t γ M N : ℝ}
    (ha : 1 < α) (hq : 16 ≤ q) (hC : 0 < C) (hc : C ≤ q)
    (hd : 1 ≤ d) (ht : 0 < t) (htd : t ≤ d⁻¹) (hγ : d⁻¹ ≤ exp γ)
    (_hM : 0 ≤ M) (hm : M ≤ 8*q^3) (_hN : 0 ≤ N) (hn : N ≤ 8*q^3)
    (n : ℕ) (hn' : 1 ≤ n) :
    C^(n+1) * (n.factorial:ℝ)^2 * (M*t^((n:ℝ)-1) + N*d^(1-α-n)) ≤
      q^(6*n) * (n.factorial:ℝ)^2 * exp (γ*((n:ℝ)-1)) := by
  let p : ℝ := n - 1
  have hp : 0 ≤ p := sub_nonneg.mpr (by exact_mod_cast hn')
  have hq' : 1 ≤ q := by linarith
  have hq₀ : 0 < q := by linarith
  have hd' := zero_lt_one.trans_le hd
  have h₁ : t^p ≤ (exp γ)^p := Real.rpow_le_rpow ht.le (htd.trans hγ) hp
  have h₂ : d^(1-α-n) ≤ (exp γ)^p := by
    rw [show 1-α-(n:ℝ) = -α + -p by unfold p; ring, Real.rpow_add hd',
      Real.rpow_neg hd'.le p,← Real.inv_rpow hd'.le]
    exact (mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hd (by linarith))).trans
        (Real.rpow_le_rpow (inv_nonneg.mpr hd'.le) hγ hp)
  have h₃ : M*t^p + N*d^(1-α-n) ≤ (16*q^3)*(exp γ)^p := by
    refine (add_le_add (mul_le_mul hm h₁ (by positivity) (by positivity))
      (mul_le_mul hn h₂ (by positivity) (by positivity))).trans_eq ?_
    ring
  have h₄ : C^(n+1)*(16*q^3) ≤ q^(6*n) := by
    calc
      _ ≤ q^(n+1)*(q*q^3) := by gcongr
      _ = q^(n+1+1+3) := by rw [pow_add q (n+1+1) 3,pow_succ q (n+1)]; ring
      _ ≤ _ := pow_le_pow_right₀ hq' (by omega)
  change _ * (M*t^p + _) ≤ _ * exp (γ*p)
  rw [Real.exp_mul]
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity :
    0 ≤ C^(n+1) * (n.factorial:ℝ)^2)).trans ?_
  calc
    _ = C^(n+1)*(16*q^3) * (n.factorial:ℝ)^2 * (exp γ)^p := by ring
    _ ≤ _ := by gcongr

/-- Here the old field includes the strip whose plateau is being
observed. The younger correction includes every remaining layer. -/
theorem uniform_gevrey (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      let D := exp (α/100 * √(L b i))
      let d := D ^ (1-(α-1)/20)
      let τ := exp (-(9/10) * L b i ^ (9/10:ℝ))
      ∀ {δ ρ : ℝ} {e x : Point} {S : Finset ℕ} {g : ℕ → Field}
        {r a l : ℕ → ℝ} {u : ℕ → Point} {f : Field},
        Layers α ρ (8*H b i) S g r a l u → 0 < δ → δ/ρ ≤ τ →
        dot e e = 1 → Measurable f → (∀ y, |f y| ≤ 8*H b (i+1)*δ^α) →
        x ∈ interior S r l u →
        let U := old α S g + exteriorVelocity α (δ*d) (transpose e) f
        ‖fderiv ℝ U x‖ ≤ C*H b i ∧
        ∀ n : ℕ, 2 ≤ n →
          δ^((n:ℝ)-1) * ‖iteratedFDeriv ℝ n U x‖ ≤
          Q b (i+1)^(6*n) * (n.factorial:ℝ)^2 *
            exp (-(α/200) * √(L b i) * ((n:ℝ)-1)) := by
  obtain ⟨C,hC,h⟩ := total_gevrey ha hb
  refine ⟨9*C^2,by positivity,?_⟩
  filter_upwards [eventually_budget ha hb,eventually_Q 16,eventually_Q C] with b hbud hq hc
  intro i D d τ δ ρ e x S g r a l u f hl hδ hsep he hf hm hx U
  have hρ := hl.positive
  have hα := zero_lt_one.trans ha
  have hD' : 1 ≤ D := one_le_exp (mul_nonneg (by positivity) (sqrt_nonneg _))
  have hd' : 1 ≤ d := Real.one_le_rpow hD' (by linarith)
  let R := D * Q b (i+1)^1000
  obtain ⟨hD,hd,hdr,ht,_,hv⟩ := hbud i
  have hτ : 0 < τ := exp_pos _
  have hk := h hl hδ hd he hf hm hx
  have hH := H_pos b i
  have hH' := H_pos b (i+1)
  constructor
  · have hf' : 8*H b (i+1)*d^(-α) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd'
        (by linarith : -α ≤ 1-α)) (by positivity)).trans
      (hv.trans (Real.rpow_le_one_of_one_le_of_nonpos hD' (by linarith)))
    have h₁ := hk 1 le_rfl
    rw [norm_iteratedFDeriv_one,Nat.cast_one,sub_self,Real.rpow_zero,one_mul,
      Real.rpow_zero,mul_one,show (1:ℝ)-α-1 = -α by ring] at h₁
    refine h₁.trans ?_
    norm_num
    have hv' : 8*H b i + 8*H b (i+1)*d^(-α) ≤ 9*H b i := by linarith [one_le_H b i]
    exact (mul_le_mul_of_nonneg_left hv' (sq_nonneg C)).trans_eq (by ring)
  · intro n hn
    have htd : δ/ρ ≤ d⁻¹ := by
      rw [← one_div,le_div_iff₀ hd]
      have hh : δ/ρ*d ≤ τ*R := mul_le_mul hsep hdr hd.le hτ.le
      change 4*τ*R ≤ 1/4 at ht
      linarith only [ht,hh]
    have hγ : d⁻¹ ≤ exp (-(α/200)*√(L b i)) := by
      have hdp : 0 < d := Real.rpow_pos_of_pos (exp_pos _) _
      rw [← log_le_log_iff (inv_pos.mpr hdp) (exp_pos _),log_inv,log_exp]
      unfold d D
      rw [log_rpow (exp_pos _),log_exp]
      have hu : 1/2 ≤ 1-(α-1)/20 := by linarith
      linarith only [mul_le_mul_of_nonneg_right hu
        (show 0 ≤ α/100 * √(L b i) from mul_nonneg (by positivity) (sqrt_nonneg _))]
    have hH₀ : H b i ≤ H b (i+1) := by
      rw [H_succ]
      exact le_mul_of_one_le_left hH.le (one_le_Q _ _)
    refine (hk n (by omega)).trans (power_cost ha (hq (i+1)) hC (hc (i+1))
      hd' (div_pos hδ hρ) htd hγ (by positivity)
      (mul_le_mul_of_nonneg_left (hH₀.trans (H_le_Q_cube b (i+1))) (by norm_num))
      (by positivity) (mul_le_mul_of_nonneg_left (H_le_Q_cube b (i+1)) (by norm_num))
      n (by omega))

end GsqgSingular.OldField
end
