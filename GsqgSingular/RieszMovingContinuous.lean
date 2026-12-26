/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszMovingEigen

@[expose] public section

/-!
# Continuous scalar test for a prescribed rate

Every selected value of the scalar test comes from the corrected
Rayleigh quotient. No continuity of a choice of eigenvectors is
needed.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Profile Bump density floorK)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {α R ε a k l t c : ℝ} {n : ℕ} {φ : ℝ → ℝ}

theorem moving_pencil_difference (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (h₀ : 0 < a) (hn : 5*R < n) (hc : 0 < c) (ht : 0 ≤ t) :
    ∃ C > 0, ∀ {k l : ℝ}, k ∈ Icc a R → l ∈ Icc a R → k ≤ l →
      ∀ (M : MovingBlock (density φ) α c n k) (N : MovingBlock (density φ) α c n l),
      |ray (N.pencil t) - ray (M.pencil t)| ≤ C * (l-k) := by
  obtain ⟨A,hA,h⟩ := moving_extra_difference ha hu s p h₀ hn
  let D := evenVariation (α-1) a + A
  let K := oddVariation (α-1) R + A
  have hD : 0 < D := add_pos (evenVariation_pos s h₀) hA
  have hK : 0 < K := add_pos (oddVariation_pos s) hA
  refine ⟨D+t*(K/c^2),by positivity,?_⟩
  intro k l hk hl hkl M N
  have h₁ (x : Space (density φ)) : |N.A x x - M.A x x| ≤ D*(l-k)*‖x‖^2 := by
    have he := h (by norm_num : |(2:ℝ)-1| ≤ 1) hk hl x
    rw [abs_of_nonneg (sub_nonneg.mpr hkl)] at he
    rw [N.A_eq,M.A_eq,movingForm_diag s p.profile,movingForm_diag s p.profile,
      add_sub_add_comm]
    have hd := even_variation s p.profile h₀ hk.1 hkl hl.2 x
    unfold Band.D at hd
    exact (abs_add_le _ _).trans ((add_le_add hd he).trans_eq (by unfold D; ring))
  have h₂ (x : Space (density φ)) : |N.K x x - M.K x x| ≤ K*(l-k)*‖x‖^2 := by
    have he := h (by norm_num : |(0:ℝ)-1| ≤ 1) hk hl x
    rw [abs_of_nonneg (sub_nonneg.mpr hkl)] at he
    rw [N.K_eq,M.K_eq,movingForm_diag s p.profile,movingForm_diag s p.profile,
      add_sub_add_comm]
    have hd := odd_variation s p.profile (h₀.trans_le hk.1).le hkl hl.2 x
    unfold Band.K at hd
    exact (abs_add_le _ _).trans ((add_le_add hd he).trans_eq (by unfold K; ring))
  apply ray_abs (basis_nonzero _)
  intro x
  refine (shift_abs N.coercive M.coercive N.K_symm M.K_symm hc N.lower M.lower
    (mul_nonneg hK.le (sub_nonneg.mpr hkl)) h₂ h₁ ht x).trans_eq ?_
  ring

theorem moving_path (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (h₀ : 0 < a) (hn : 5*R < n)
    (hK : 2*movingPrice α R n ≤ floorK (α-1) R a/2) (ht : 0 ≤ t) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc a R) ∧
      ∀ k ∈ Icc a R, ∃ M : MovingBlock (density φ) α (floorK (α-1) R a/2) n k,
        f k = ray (M.pencil t) := by
  classical
  let c := floorK (α-1) R a/2
  have hc : 0 < c := half_pos (Band.floorK_pos s h₀)
  have hex (k : ℝ) : ∃ r : ℝ, k ∈ Icc a R →
      ∃ M : MovingBlock (density φ) α c n k, r = ray (M.pencil t) := by
    by_cases hk : k ∈ Icc a R
    · obtain ⟨M⟩ := movingBlock_exists ha hu s p h₀ hn hK hk
      exact ⟨_,fun _ => ⟨M,rfl⟩⟩
    exact ⟨0,fun h => (hk h).elim⟩
  choose f hf using hex
  refine ⟨f,?_,hf⟩
  obtain ⟨C,hC,h⟩ := moving_pencil_difference ha hu s p h₀ hn hc ht
  have h₁ (x : ℝ) (hx : x ∈ Icc a R) (y : ℝ) (hy : y ∈ Icc a R) (hxy : x ≤ y) :
      |f y - f x| ≤ C * |y-x| := by
    obtain ⟨M,hM⟩ := hf x hx
    obtain ⟨N,hN⟩ := hf y hy
    rw [hM,hN,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h hx hy hxy M N
  suffices LipschitzOnWith C.toNNReal f (Icc a R) from this.continuousOn
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.coe_toNNReal _ hC.le]
  rcases le_total x y with hxy|hyx
  · rw [abs_sub_comm,abs_sub_comm x y]
    exact h₁ x hx y hy hxy
  exact h₁ y hy x hx hyx

end GsqgSingular.Riesz
