/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphRate
public import GsqgSingular.MovingProfileNorm

@[expose] public section

/-!
# Late estimates of the prescribed graph
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set Filter
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph.Prepared
open Causal EarlyEnergy StripTimes

variable {ε H l B R lo hi D Q Bt : ℝ} {m a : ℕ}
    {p : Tuning} {P : Profile p.α ε m}
    (h : Prepared P p.C H B lo hi R a l) (d : FrameData p H lo hi l)
    (ht : 0 < d.T) {X : ℝ → PreparedOld.Input p.α B l} (hX : ContinuousOn X (Icc 0 d.T))
    (hR : 0 ≤ R) (ha : m ≤ a)
include hR ha


theorem graphNorm_le (hm : 4 ≤ m)
    (hQ : 2^m * sizeScale l ≤ Q) (hI : 2^m * sizeScale l ≤ epsilon l ^ 2)
    (hD : 0 ≤ D) (hJ : 2^m * sizeScale l ≤ D * epsilon l ^ 2)
    (S f : ℝ) (v : ℝ → ℝ) :
    MovingProfile.graphNorm ε D l d.S d.T S f Q v d.lam (h.sheet d ht hX) := by
  intro t ht'
  have hi' : t ∈ Icc 0 d.T := Icc_subset_Icc_left d.time.1 ht'
  have hb := h.sheet_size d ht hX hR ha hi'
  have hv := hb.truncate (show 1 ≤ m by omega)
  refine ⟨h.sheet_thin d ht hX t,h.sheet_odd d ht hX hi',
    (hb.truncate hm).enlarge hQ,fun _ => hv.enlarge hI,fun _ => hv.enlarge (hJ.trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (MovingProfile.amplitude_pos (zero_lt_one.trans_le h.large) _ _).le) hD


theorem graphNorm (hm : 4 ≤ m) (hQ : 1 ≤ Q) (hD : 1 ≤ D)
    (hI : 2^m * sizeScale l ≤ epsilon l ^ 2) (S f : ℝ) (v : ℝ → ℝ) :
    MovingProfile.graphNorm ε D l d.S d.T S f Q v d.lam (h.sheet d ht hX) :=
  h.graphNorm_le d ht hX hR ha hm (h.toReady.derivative_bound.trans hQ) hI
    (zero_le_one.trans hD) (hI.trans (le_mul_of_one_le_left (sq_nonneg _) hD)) S f v

theorem graphJets_le (hs : d.S < d.T) (hm : 9 ≤ m) (hQ : 2^m * sizeScale l ≤ Q)
    (hBt : 2^(m+1) * (q l ^ (m+6) * sizeScale l) ≤ Bt) :
    MovingProfile.graphJets ε Q Bt d.S d.T d.lam (h.sheet d ht hX) := by
  intro t ht'
  have hi' : t ∈ Icc 0 d.T := Icc_subset_Icc_left d.time.1 ht'
  exact ⟨h.sheet_thin d ht hX t,((h.sheet_size d ht hX hR ha hi').truncate hm).enlarge hQ,
    (h.window_rate d ht hX hs hR ha (n := 7) (by omega) ht').enlarge hBt⟩


theorem graphJets (hs : d.S < d.T) (hm : 9 ≤ m) (hQ : 1 ≤ Q) :
    ∃ Bt : ℝ, 0 ≤ Bt ∧ MovingProfile.graphJets ε Q Bt d.S d.T d.lam (h.sheet d ht hX) := by
  have hp := q_pos l
  have he := size_pos l
  exact ⟨2^(m+1) * (q l ^ (m+6) * sizeScale l),by positivity,
    h.graphJets_le d ht hX hR ha hs hm (h.toReady.derivative_bound.trans hQ) le_rfl⟩

omit hR ha in
theorem late_control (m : ℕ) (hD : 0 < D) (hQ : 0 < Q) (hBt : 0 < Bt) :
    ∀ᶠ l in atTop, 2^m * sizeScale l ≤ Q ∧
      2^m * sizeScale l ≤ epsilon l ^ 2 ∧
      2^m * sizeScale l ≤ D * epsilon l ^ 2 ∧
      2^(m+1) * (q l ^ (m+6) * sizeScale l) ≤ Bt := by
  filter_upwards [close_small 1 m,close_small D⁻¹ m,rate_small m 0,
    (epsilon_little_o 0 (show (0:ℝ)<2 by norm_num)).def (lt_min hQ hBt)]
    with l hv hw hr he
  have hi := hv.2
  have hj := hw.2
  rw [one_mul] at hi
  rw [inv_mul_le_iff₀ hD] at hj
  rw [Real.rpow_zero,div_one] at hr
  rw [Real.rpow_zero,one_mul,Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),
    norm_one,mul_one] at he
  exact ⟨hi.trans (he.trans (min_le_left _ _)),hi,hj,
    hr.trans (he.trans (min_le_right _ _))⟩

end GsqgSingular.SlowGraph.Prepared
