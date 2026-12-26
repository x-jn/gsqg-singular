/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszMovingPencil

@[expose] public section

/-!
# Recovering a simple mode at a prescribed positive parameter
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Profile Bump density floorK gap d)
open Band.Hilbert (Bilin Symm shift invForm invVec)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {α R ε a k l t c μ : ℝ} {n : ℕ} {φ : ℝ → ℝ}

def AtRate (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : ℝ → Space ν → Space ν → Prop) (μ : ℝ) : Prop :=
  ∃ x y, ⟪Band.e ν,x⟫_ℝ = 1 ∧ P μ x y ∧
    ∀ d u v, 0 < d → u ≠ 0 → P d u v →
      d = μ ∧ u = ⟪Band.e ν,u⟫_ℝ • x ∧ v = ⟪Band.e ν,u⟫_ℝ • y

theorem MovingBlock.root (M : MovingBlock ν α c n k) {g r : ℝ}
    (hg : 0 < g) (hr : 0 < r)
    (hgap : ∀ x, r * ‖x‖^2 ≤ M.A x x + g * ⟪Band.e ν,x⟫_ℝ^2)
    (hμ : 0 < μ) (hz : ray (M.pencil (μ^2)) = 0) :
    AtRate ν (periodicWeak ν α (movingLength n k) k) μ := by
  have hgap' (x : Space ν) :
      r * ‖x‖^2 ≤ M.pencil (μ^2) x x + g * ⟪Band.e ν,x⟫_ℝ^2 :=
    (hgap x).trans (add_le_add (M.inv_range (sq_nonneg μ) x).1 le_rfl)
  obtain ⟨v,hv,he,hu⟩ := ray_null (basis_nonzero ν) (M.symm _) hz hg hr hgap'
  refine ⟨v,μ • invVec M.coercive v,hv,(M.level _ _ _).mpr ⟨rfl,he⟩,?_⟩
  intro a x y ha hx hm
  have hv' : v ≠ 0 := fun h => by simp [h] at hv
  have hn (x : Space ν) : 0 ≤ M.pencil (μ^2) x x := by
    have h := ray_test (M.pencil (μ^2)) x
    rw [hz,zero_mul] at h
    exact h
  obtain ⟨hy,hx'⟩ := (M.level _ _ _).mp hm
  have ht : a^2 = μ^2 := Band.Hilbert.pencil_unique M.A_symm
    (Band.Hilbert.invForm_symm M.K_symm M.coercive)
    (Band.Hilbert.invForm_coercive M.coercive) hr hgap hv' he hn (sq_nonneg a) hx hx'
  have ha' : a = μ := by nlinarith only [ha,hμ,ht]
  rw [ht] at hx'
  have hx'' := (hu x).mp (hx' x)
  refine ⟨ha',hx'',?_⟩
  rw [hy,ha']
  conv_lhs => rw [hx'']
  unfold invVec
  rw [map_smul,smul_comm]

theorem moving_gap (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hn : 5*R < n) (hk : k ∈ Ioc 0 R)
    (M : MovingBlock (density φ) α c n k) (x : Space (density φ)) :
    (d (α-1)-2*movingPrice α R n) * ‖x‖^2 ≤
      M.A x x + gap (α-1) R * ⟪Band.e (density φ),x⟫_ℝ^2 := by
  have h := moving_small ha hu s p hk.1 hk.2 hn (by norm_num : |(2:ℝ)-1| ≤ 1)
  have he := (abs_le.mp (h.extra_diag x)).1
  have h₀ := Band.D_gap s p.profile (Lp.memLp x) ⟨hk.1.le,hk.2⟩ (le_refl 0)
  rw [Band.variance,Band.mean_space,Band.mass_space,Band.D] at h₀
  rw [M.A_eq,movingForm_diag s p.profile,movingExtra]
  linarith only [h₀,mul_le_mul_of_nonneg_right s.gap_large (sq_nonneg ‖x‖),he]

theorem MovingBlock.simple (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hn : 5*R < n) (hk : k ∈ Ioc 0 R)
    (M : MovingBlock (density φ) α c n k) (hsmall : 2*movingPrice α R n < d (α-1))
    (hμ : 0 < μ) (hz : ray (M.pencil (μ^2)) = 0) :
    AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) μ :=
  M.root s.gap_pos (sub_pos.mpr hsmall) (moving_gap ha hu s p hn hk M) hμ hz

end GsqgSingular.Riesz
