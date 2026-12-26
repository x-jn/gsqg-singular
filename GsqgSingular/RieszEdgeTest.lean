/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszLineCompare

@[expose] public section

/-!
# A two-sided estimate for the shifted root at the line threshold

On the unstable side the squared rate is compared with the line
level. On the stable side both the squared rate and the distance
from the threshold are bounded by the size of the image correction.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Profile Bump density floorK d m kc Response tauSq derivativeLow)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {α q R ε a k t c r : ℝ} {n : ℕ} {φ : ℝ → ℝ}

def errorFactor (q R a : ℝ) := shiftPrice (floorK q R a/2)
theorem errorFactor_pos (q R a : ℝ) : 0 < errorFactor q R a := shiftPrice_pos _

theorem line_test_left (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (h₀ : 0 < a) (hn : 5*R < n) (hk : k ∈ Icc a R)
    (M : MovingBlock (density φ) α (floorK (α-1) R a/2) n k) (ht : t ∈ Icc 0 1)
    (hz : ray (M.pencil t) = 0) (hb : k ≤ kc (density φ) (α-1) 0)
    (hr : ∀ {x y : Space (density φ)}, Response (density φ) (α-1) k 0 x y →
      r*‖x‖^2 ≤ ⟪x,y⟫_ℝ) :
    |t - tauSq (density φ) (α-1) k 0| * r ≤ errorFactor (α-1) R a * movingPrice α R n := by
  let τ := tauSq (density φ) (α-1) k 0
  let u := errorFactor (α-1) R a * movingPrice α R n
  have hk' := h₀.trans_le hk.1
  have htest {x y : Space (density φ)} (hy : Response (density φ) (α-1) k 0 x y) :
      |M.pencil t x x - (Band.D (density φ) (α-1) k 0 x + t*⟪x,y⟫_ℝ)| ≤ u*‖x‖^2 :=
    line_compare ha hu s p h₀ hn hk M ht hy
  obtain ⟨v,w,hl⟩ := (Band.tauSq_closed s p.profile hk' le_rfl hb).2.2.2
  change |t-τ| * r ≤ u
  rcases le_total t τ with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    have hn' := ray_test (M.pencil t) v
    rw [hz,zero_mul] at hn'
    have he := (abs_le.mp (htest hl.response)).2
    rw [hl.diag s p.profile] at he
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hl.nonzero))
    unfold τ at *
    linarith only [hn',he,mul_le_mul_of_nonneg_left (hr hl.response) (sub_nonneg.mpr h)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  suffices (t-τ)*r-u ≤ ray (M.pencil t) by linarith only [this,hz]
  apply le_ray (basis_nonzero _)
  intro x
  obtain ⟨y,hy⟩ := Band.response_exists s p.profile hk' hk.2 le_rfl x
  have he := (abs_le.mp (htest hy)).1
  have hw := hl.test s p.profile hk'.le le_rfl hy
  unfold τ at *
  linarith only [hw,he,mul_le_mul_of_nonneg_left (hr hy) (sub_nonneg.mpr h)]

theorem above_slope (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ≤ R) (hb : kc ν q 0 ≤ k) :
    derivativeLow q R * (k - kc ν q 0) ≤ m ν q k 0 := by
  have hc := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  have h₀ := (Band.frequency_power s hc le_rfl hb hk).1
  have hm := (Band.m_frequency s p (Band.shear_range s p ⟨le_rfl,(Band.Bstar_pos s p).le⟩)
    hc.le hb hk).1
  rw [Band.kc_root s p ⟨le_rfl,(Band.Bstar_pos s p).le⟩, sub_zero] at hm
  rw [derivativeLow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₀ (Band.slope_pos s.exponent R).le).trans hm

theorem line_test_right (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (h₀ : 0 < a) (hn : 5*R < n) (hk : k ∈ Icc a R)
    (M : MovingBlock (density φ) α (floorK (α-1) R a/2) n k) (ht : t ∈ Icc 0 1)
    (hz : ray (M.pencil t) = 0) (hb : kc (density φ) (α-1) 0 ≤ k)
    (hr : ∀ {x y : Space (density φ)}, Response (density φ) (α-1) k 0 x y →
      r*‖x‖^2 ≤ ⟪x,y⟫_ℝ) :
    derivativeLow (α-1) R * (k - kc (density φ) (α-1) 0) + t*r ≤
      errorFactor (α-1) R a * movingPrice α R n := by
  have hk' := h₀.trans_le hk.1
  rw [← sub_nonpos]
  refine le_trans ?_ hz.le
  apply le_ray (basis_nonzero _)
  intro x
  obtain ⟨y,hy⟩ := Band.response_exists s p.profile hk' hk.2 le_rfl x
  have he := (abs_le.mp (line_compare ha hu s p h₀ hn hk M ht hy)).1
  have hw := Band.m_test s p.profile hk'.le (le_refl 0) (Lp.memLp x)
  rw [Band.mass_space] at hw
  have hl := mul_le_mul_of_nonneg_right (above_slope s p.profile hk.2 hb) (sq_nonneg ‖x‖)
  unfold errorFactor
  linarith only [he,hw,hl,mul_le_mul_of_nonneg_left (hr hy) ht.1]

end GsqgSingular.Riesz
