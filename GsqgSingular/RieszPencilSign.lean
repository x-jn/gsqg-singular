/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszMovingEigen

@[expose] public section

/-!
# Detection of a growing pair by the sign of the corrected form
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Bump Scales density d gap)
open Band.Hilbert (Bilin Symm shift invForm invVec)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {α R ε a k L c μ g r : ℝ} {n : ℕ} {φ : ℝ → ℝ}

def Growing (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : ℝ → Space ν → Space ν → Prop) : Prop :=
  ∃ a x y, 0 < a ∧ x ≠ 0 ∧ P a x y

theorem simple_growing {P : ℝ → Space ν → Space ν → Prop} (H : SimpleGrowth ν P) :
    Growing ν P := by
  obtain ⟨a,x,y,ha,hx,h,_⟩ := H
  exact ⟨a,x,y,ha,fun hh => by simp [hh] at hx,h⟩

namespace MovingBlock

variable (M : MovingBlock ν α c n k)

theorem negative_of_growth (h : Growing ν (periodicWeak ν α (movingLength n k) k)) :
    ray M.A < 0 := by
  obtain ⟨a,x,y,ha,hx,hm⟩ := h
  have he := ((M.level _ _ _).mp hm).2 x
  rw [pencil,Band.Hilbert.shift_apply] at he
  apply lt_of_mul_lt_mul_right _ (sq_nonneg ‖x‖)
  rw [zero_mul]
  have hh := mul_pos (sq_pos_of_pos ha)
    (Band.Hilbert.coercive_pos (Band.Hilbert.invForm_coercive M.coercive) hx)
  exact (ray_test M.A x).trans_lt (by linarith only [he,hh])

theorem growth_of_negative (hg : 0 < g) (hr : 0 < r)
    (hgap : ∀ x, r * ‖x‖^2 ≤ M.A x x + g * ⟪Band.e ν,x⟫_ℝ^2)
    (h : ray M.A < 0) : SimpleGrowth ν (periodicWeak ν α (movingLength n k) k) := by
  have hneg : ∃ x, M.A x x < 0 := by
    by_contra! he
    exact h.not_ge (le_ray (basis_nonzero ν) (fun x => by simpa only [zero_mul] using he x))
  obtain ⟨t,v,ht,hv,hn,hz,_⟩ := Band.Hilbert.pencil_minimum M.A_symm
    (Band.Hilbert.invForm_symm M.K_symm M.coercive) (Band.Hilbert.invForm_coercive M.coercive)
    hneg hg hr hgap
  have hv' : v ≠ 0 := fun h => by simp [h] at hv
  have hz' : ray (M.pencil t) = 0 := by
    refine le_antisymm ?_ (le_ray (basis_nonzero ν) (fun x => by simpa only [zero_mul,pencil] using hn x))
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hv'))
    rw [zero_mul]
    exact (ray_test (M.pencil t) v).trans_eq (hz v)
  have ht' := sqrt_pos.mpr ht
  obtain ⟨x,y,hx,hm,hu⟩ := M.root hg hr hgap ht' (by rw [sq_sqrt ht.le,hz'])
  exact ⟨_,x,y,ht',hx,hm,hu⟩

theorem pencil_nonnegative (hr : 0 < r)
    (hgap : ∀ x, r * ‖x‖^2 ≤ M.A x x + g * ⟪Band.e ν,x⟫_ℝ^2)
    (hat : AtRate ν (periodicWeak ν α (movingLength n k) k) μ)
    (x : Space ν) : 0 ≤ M.pencil (μ^2) x x := by
  obtain ⟨v,w,hv,hm,_⟩ := hat
  have hz := ((M.level _ _ _).mp hm).2
  let y := x - ⟪Band.e ν,x⟫_ℝ • v
  have hh : ⟪Band.e ν,y⟫_ℝ = 0 := by
    unfold y; rw [inner_sub_right,real_inner_smul_right,hv,mul_one,sub_self]
  have hl := hgap y
  rw [hh,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hl
  have h₁ := (mul_nonneg hr.le (sq_nonneg _)).trans (hl.trans (M.inv_range (sq_nonneg μ) y).1)
  unfold y at h₁
  rwa [Band.Hilbert.sub_sq _ (M.symm _),hz x,hz v,mul_zero,mul_zero,sub_zero,add_zero] at h₁

end MovingBlock

theorem periodic_simple (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hn : 5*R < n) (hk : k ∈ Ioc 0 R)
    (M : MovingBlock (density φ) α c n k) (hsmall : 2*movingPrice α R n < d (α-1)) :
    Growing (density φ) (periodicWeak (density φ) α (movingLength n k) k) ↔ ray M.A < 0 ∧
    SimpleGrowth (density φ) (periodicWeak (density φ) α (movingLength n k) k) :=
  ⟨fun h => ⟨M.negative_of_growth h,M.growth_of_negative s.gap_pos (sub_pos.mpr hsmall)
    (moving_gap ha hu s p hn hk M) (M.negative_of_growth h)⟩, fun h => simple_growing h.2⟩

theorem periodic_bottom (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hn : 5*R < n) (hk : k ∈ Ioc 0 R)
    (M : MovingBlock (density φ) α c n k) :
    |ray M.A - Band.m (density φ) (α-1) k 0| ≤ 2*movingPrice α R n := by
  have he : M.pencil 0 = M.A := by
    ext x y
    rw [MovingBlock.pencil,Band.Hilbert.shift_apply,zero_mul,add_zero]
  have h := pencil_range ha hu s p hn hk M (le_refl 0)
  rw [he,zero_div,add_zero] at h
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

end GsqgSingular.Riesz
