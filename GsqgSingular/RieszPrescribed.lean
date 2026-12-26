/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszEdgeInvert

@[expose] public section

/-!
# Frequency selection with the quartic and periodic error terms

The linear coefficient is determined by the nonzero left derivative
of the squared phase growth rate on the line. The choice of the
positive parameter is independent of the large integer.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Bump density kc tauSq)

variable {α R ε a : ℝ} {n : ℕ} {φ : ℝ → ℝ}

theorem angular_exp_power (hu : α < 2) (hn : 0 < n) :
    exp (-(n:ℝ)/4) ≤ 384 * (n:ℝ)^(-(α+1)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ (n:ℝ)/4) 3
  norm_num [Nat.factorial] at hx
  have he : (n:ℝ)^(α+1) ≤ (n:ℝ)^3 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hn' (by norm_num; linarith)
  rw [neg_div,exp_neg,rpow_neg (Nat.cast_nonneg _),← div_eq_mul_inv,
    inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith only [hx,he]

theorem movingPrice_power (ha : 1 < α) (hu : α < 2) (hR : 0 < R) :
    ∃ B > 0, ∀ n : ℕ, 0 < n → movingPrice α R n ≤ B * (n:ℝ)^(-(α+1)) := by
  have h := Cboth_pos ha hu 1
  have h' := angularConstant_pos ha hu 0
  refine ⟨20*Cboth α 1 * R^(α+1) + 2*(angularConstant α 0*384),by positivity,?_⟩
  intro n hn
  rw [movingPrice,div_rpow hR.le (Nat.cast_nonneg _)]
  have he : R^(α+1)/(n:ℝ)^(α+1) = R^(α+1)*(n:ℝ)^(-(α+1)) := by
    rw [rpow_neg (Nat.cast_nonneg n),div_eq_mul_inv]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (angular_exp_power hu hn) h'.le]

theorem prescribed_periodic (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let b := kc (density φ) (α-1) 0
    ∃ μ₀ c C : ℝ, 0 < μ₀ ∧ 0 < c ∧ 0 < C ∧
      HasDerivWithinAt (fun k => tauSq (density φ) (α-1) k 0) (-c) (Iic b) b ∧
      ∀ᶠ n : ℕ in atTop, 5*R < n ∧
        ∀ μ ∈ Ioo 0 μ₀, ∃ k ∈ Ioo (3/4*b) R,
          |k-(b-μ^2/c)| ≤ C*(μ^4+(n:ℝ)^(-(α+1))) ∧
          AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) μ := by
  intro b
  have hB := Band.Bstar_pos s p.profile
  have hb : 0 < b := Band.kc_pos s p.profile le_rfl hB
  let a := 3/4*b
  have h₀ : 0 < a := by unfold a; positivity
  have hab : a < kc (density φ) (α-1) 0 := by change a < b; unfold a; linarith
  obtain ⟨v,z,he⟩ := (Band.tauSq_edge s p.profile le_rfl hB).2
  obtain ⟨hc,hD⟩ := Band.tauSq_left_derivative s p.profile le_rfl hB he
  obtain ⟨A,hA,h⟩ := edge_inversion ha hu s p h₀ hab he
  obtain ⟨B,hB,h'⟩ := movingPrice_power ha hu s.Rpos
  obtain ⟨μ₀,hμ₀,hs⟩ := moving_prescribed ha hu s p h₀ hab
  refine ⟨μ₀,_,A*(1+B),hμ₀.1,hc,by positivity,hD,?_⟩
  filter_upwards [hs,eventually_gt_atTop (0:ℕ)] with n hn hn'
  refine ⟨hn.1,?_⟩
  intro μ hμ
  obtain ⟨k,hk,⟨M,hM⟩,hm⟩ := hn.2.2.2 μ hμ
  refine ⟨k,hk,?_,hm⟩
  have ht : μ^2 ∈ Icc (0:ℝ) 1 := by
    exact ⟨sq_nonneg _,by nlinarith [hμ.1,hμ.2.trans_le hμ₀.2]⟩
  refine (h hn.1 hn.2.2.1 ⟨hk.1.le,hk.2.le⟩ ht M hM).trans ?_
  rw [mul_assoc A]
  apply mul_le_mul_of_nonneg_left _ hA.le
  have hpow : 0 ≤ (n:ℝ)^(-(α+1)) := by positivity
  linarith only [hpow,h' n hn',mul_nonneg hB.le (by positivity : 0 ≤ μ^4)]

end GsqgSingular.Riesz
