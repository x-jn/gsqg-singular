/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszMovingContinuous

@[expose] public section

/-!
# Choosing the period with the integer and the small rate independent
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump density floorK d m kc)

variable {α R ε a k l t c μ : ℝ} {n : ℕ} {φ : ℝ → ℝ}

theorem moving_root (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (h₀ : 0 < a) (hab : a < R) (hn : 5*R < n)
    (hK : 2*movingPrice α R n ≤ floorK (α-1) R a/2)
    (h₁ : m (density φ) (α-1) a 0 + 2*movingPrice α R n + t/(floorK (α-1) R a/2) < 0)
    (h₂ : 2*movingPrice α R n < m (density φ) (α-1) R 0) (ht : 0 ≤ t) :
    ∃ k ∈ Ioo a R, ∃ M : MovingBlock (density φ) α (floorK (α-1) R a/2) n k,
      ray (M.pencil t) = 0 := by
  obtain ⟨f,hf,h⟩ := moving_path ha hu s p h₀ hn hK ht
  have hl : f a < 0 := by
    obtain ⟨M,he⟩ := h a ⟨le_rfl,hab.le⟩
    rw [he]
    exact (pencil_range ha hu s p hn ⟨h₀,hab.le⟩ M ht).2.trans_lt h₁
  have hr : 0 < f R := by
    obtain ⟨M,he⟩ := h R ⟨hab.le,le_rfl⟩
    rw [he]
    exact (sub_pos.mpr h₂).trans_le (pencil_range ha hu s p hn ⟨s.Rpos,le_rfl⟩ M ht).1
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc hab.le hf ⟨hl.le,hr.le⟩
  obtain ⟨M,he'⟩ := h k hk
  have h₃ : a < k := lt_of_le_of_ne hk.1 (fun h => hl.ne (h ▸ he : f a = 0))
  have h₄ : k < R := lt_of_le_of_ne hk.2 (fun h => hr.ne' (h ▸ he : f R = 0))
  exact ⟨k,⟨h₃,h₄⟩,M,he'.symm.trans he⟩

theorem moving_prescribed (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (h₀ : 0 < a) (hab : a < kc (density φ) (α-1) 0) :
    ∃ μ₀ ∈ Ioc (0:ℝ) 1, ∀ᶠ n : ℕ in atTop, 5*R < n ∧
      2*movingPrice α R n ≤ floorK (α-1) R a / 2 ∧ movingPrice α R n ≤ 1 ∧
      ∀ μ ∈ Ioo 0 μ₀, ∃ k ∈ Ioo a R,
        (∃ M : MovingBlock (density φ) α (floorK (α-1) R a/2) n k,
          ray (M.pencil (μ^2)) = 0) ∧
        AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) μ := by
  let c := floorK (α-1) R a / 2
  let b := -m (density φ) (α-1) a 0 / 2
  have hc : 0 < c := half_pos (Band.floorK_pos s h₀)
  have hb : 0 < b := half_pos (neg_pos.mpr (Band.m_below s p.profile le_rfl h₀.le hab))
  have hd := Band.d_pos s.exponent
  have hr := Band.m_high_pos s p.profile (le_refl R) (le_refl 0)
  have ht := (movingPrice_limit ha R).const_mul 2
  rw [mul_zero] at ht
  refine ⟨min 1 (√(b*c)),⟨lt_min zero_lt_one (sqrt_pos.mpr (mul_pos hb hc)),min_le_left _ _⟩,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (5*R)),
    ht.eventually (gt_mem_nhds hc),ht.eventually (gt_mem_nhds hb),
    ht.eventually (gt_mem_nhds hr),ht.eventually (gt_mem_nhds hd),
    (movingPrice_limit ha R).eventually (gt_mem_nhds zero_lt_one)]
    with n hn hK h₁ h₂ h₃ h₄
  refine ⟨hn,le_of_lt hK,le_of_lt h₄,?_⟩
  intro μ hμ
  have hm := lt_of_lt_of_le hμ.2 (min_le_right _ _)
  have ht : μ^2 / c < b := by
    rw [div_lt_iff₀ hc,← sq_sqrt (mul_pos hb hc).le]
    exact pow_lt_pow_left₀ hm hμ.1.le (by norm_num)
  have hk : m (density φ) (α-1) a 0 + 2*movingPrice α R n + μ^2/c < 0 := by
    change 2*movingPrice α R n < b at h₁
    unfold b at h₁ ht
    linarith only [h₁,ht]
  have hR := hab.trans (Band.kc_lt s p.profile le_rfl)
  obtain ⟨k,hk',M,hM⟩ := moving_root ha hu s p h₀ hR hn (le_of_lt hK) hk h₂ (sq_nonneg μ)
  exact ⟨k,hk',⟨M,hM⟩,M.simple ha hu s p hn ⟨h₀.trans hk'.1,hk'.2.le⟩ h₃ hμ.1 hM⟩

end GsqgSingular.Riesz
