/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileFreeFamily
public import GsqgSingular.PVCommutator

@[expose] public section

/-!
# No polynomial bound for a smooth one-unit flow

The terminal differential can exceed every prescribed polynomial
in a common bound for any fixed finite list of initial derivatives.
At the same time the scalar and its gradient, and the velocity,
are uniformly small throughout the slab.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter Scales TorusFlow Synthesis
open scoped Real Topology

variable {α S B c : ℝ} {q : Field} {θ : Path} {u : Velocity}

theorem velocity_of_c1 (ha : 1 < α) (hu : α < 2) (h : Solves α q S θ u)
    {t : ℝ} (ht : t ∈ Icc 0 S) (hb : ∀ y, |θ t y| + ‖fderiv ℝ (θ t) y‖ ≤ B)
    (x : Point) :
    |θ t x| + ‖fderiv ℝ (θ t) x‖ + ‖u t x‖ ≤ (1 + 12 / (α*(α-1))) * B := by
  have hs := Lifetime.slice h ht
  have hu' : u t = velocity α (θ t) := (velocity_eq_rotatedGradient hu.le hs
    (EnergyUnique.velocity_slice h ht).continuous (h.velocityPeriodic t ht)
    (h.law t ht)).trans (velocity_as_potential hu.le hs).symm
  have hdir (v : Point) (hv : ‖v‖ = 1) (y : Point) :
      1 * |fderiv ℝ (θ t) y v| ≤ B := by
    rw [one_mul,← Real.norm_eq_abs]
    exact ((fderiv ℝ (θ t) y).le_opNorm v).trans
      ((by rw [hv,mul_one] : ‖fderiv ℝ (θ t) y‖ * ‖v‖ ≤ ‖fderiv ℝ (θ t) y‖).trans
        ((le_add_of_nonneg_left (abs_nonneg _)).trans (hb y)))
  have hv := PV.velocity_linf_scale ha hu zero_lt_one hs
    (fun y => (le_add_of_nonneg_right (norm_nonneg _)).trans (hb y))
    (hdir (1,0) (by simp [Prod.norm_def])) (hdir (0,1) (by simp [Prod.norm_def])) x
  rw [Real.one_rpow,mul_one] at hv
  rw [hu',add_mul,one_mul]
  exact add_le_add (hb x) hv

theorem polynomial_budget (hc : 0 < c) (A D β : ℝ) (m p : ℕ) :
    ∀ᶠ l : ℝ in atTop, A * (D * (l^β)^m)^p ≤ Real.exp (c*l) := by
  filter_upwards [eventually_gt_atTop 0, PacketBudget.power_exp_small
    (A*D^p) (β * ↑(m*p)) 0 hc zero_lt_one] with l hl h
  rw [Real.rpow_zero,one_mul,Real.rpow_mul hl.le,Real.rpow_natCast,pow_mul,
    neg_mul,Real.exp_neg] at h
  apply (div_le_one (Real.exp_pos _)).mp
  rw [div_eq_mul_inv,mul_pow]
  exact le_trans (le_of_eq (by ring : A * (D^p * ((l^β)^m)^p) * (Real.exp (c*l))⁻¹ =
    A*D^p * (((l^β)^m)^p * (Real.exp (c*l))⁻¹))) h


theorem superpolynomial (ha : 1 < α) (hu : α < 2) {ε : ℝ} (hε : 0 < ε)
    (m p : ℕ) (A : ℝ) :
    ∃ (B : ℝ) (q : Field) (θ : Path) (u : Velocity) (h : Solves α q 1 θ u),
      1 ≤ B ∧ Datum q ∧ Function.Even q ∧
      (∀ t ∈ Icc (0:ℝ) 1, θ t (0,π) < θ t 0 ∧ FiniteEnergy θ u t ∧
        (∀ x, |θ t x| + ‖fderiv ℝ (θ t) x‖ + ‖u t x‖ < ε) ∧
        ∀ i ≤ m, t = 0 ∨ i ≤ 5 → ∀ x, ‖iteratedFDeriv ℝ i (θ t) x‖ ≤ B) ∧
      (∃ δ : ℝ, FlatStrip δ θ ∧ δ⁻¹ ≤ B) ∧
      (∀ r t : Icc (0:ℝ) 1, TorusFlow.flow (of_solves h) r t 0 = 0) ∧
      A * B^p < horizontalLength h ⟨1,right_mem_Icc.mpr zero_le_one⟩ := by
  obtain ⟨c,C,H,F,K,hc,_,_,hF,hK,hG⟩ := free_family ha hu
  let D := max (max 1 F⁻¹) (∑ i ∈ Finset.range (m+1), K i)
  let β := FirstScale.countExponent α
  have hL : Tendsto (fun b => L b 0) atTop atTop := by
    simpa only [L_zero] using Real.tendsto_exp_atTop
  have he := hL.eventually (polynomial_budget hc (|A|+1) D β (m+1) p)
  have hs : Tendsto (fun b => (1+12/(α*(α-1))) * (H/L b 0)) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun b => H/L b 0) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
    simpa only [mul_zero] using h₀.const_mul (1+12/(α*(α-1)))
  obtain ⟨b,hb,hb',he',hs'⟩ := (hG.and ((hL.eventually_ge_atTop 2).and
    (he.and (hs.eventually (gt_mem_nhds hε))))).exists
  obtain ⟨q,θ,u,h,hq,heven,htime,⟨δ,hδ,hwidth⟩,hfix,hjet,hstretch⟩ := hb
  let B := D * (L b 0 ^ β)^(m+1)
  have hl := one_le_two.trans hb'
  have hp : 1 ≤ L b 0 ^ β := Real.one_le_rpow hl
    (zero_le_one.trans (FirstScale.waveCount_bounds (zero_lt_one.trans ha) hu hb').1)
  have hD₀ : 1 ≤ D := (le_max_left 1 F⁻¹).trans (le_max_left _ _)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hD₀ (one_le_pow₀ hp)
  have hw : δ⁻¹ ≤ B := by
    rw [div_eq_mul_inv,mul_comm] at hwidth
    exact hwidth.trans (mul_le_mul ((le_max_right 1 F⁻¹).trans (le_max_left _ _))
      (le_self_pow₀ hp (by omega : m+1 ≠ 0)) (zero_le_one.trans hp) (zero_le_one.trans hD₀))
  refine ⟨B,q,θ,u,h,hB,hq,heven,?_,⟨δ,hδ,hw⟩,hfix,?_⟩
  · intro t ht
    obtain ⟨h₁,h₂,h₃,_⟩ := htime t ht
    refine ⟨h₁,h₃,fun x => (velocity_of_c1 ha hu h ht h₂ x).trans_lt hs',?_⟩
    intro i hi hi' x
    have hD : K i ≤ D := (Finset.single_le_sum
      (f := K) (fun j _ => (hK j).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (le_max_right _ _)
    exact (hjet t ht i hi' x).trans
      (mul_le_mul ((div_le_self (hK i).le hl).trans hD)
        (pow_le_pow_right₀ hp (Nat.le_succ_of_le hi)) (pow_nonneg (zero_le_one.trans hp) _) ((hK i).le.trans hD))
  · exact (mul_lt_mul_of_pos_right ((le_abs_self A).trans_lt
      (lt_add_one _)) (pow_pos (zero_lt_one.trans_le hB) p)).trans_le
      (he'.trans hstretch.1)

end GsqgSingular.FirstProfile
