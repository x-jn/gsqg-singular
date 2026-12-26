/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszFixedCross
public import GsqgSingular.RieszStabilized

@[expose] public section

/-!
# A genuine continuous root at fixed period classifies the lattice
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Profile Bump Space density kc d m derivativeLow)

variable {α ε R a k c u g L : ℝ} {φ : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def widthPrice (α R : ℝ) := 2*fixedPrice α / derivativeLow (α-1) R

theorem widthPrice_pos (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε) :
    0 < widthPrice α R :=
  div_pos (mul_pos (by norm_num) (fixedPrice_pos ha hu)) (Band.derivativeLow_pos s)

theorem Edge.width [IsProbabilityMeasure (density φ)] (he : Edge (density φ) α a R L c)
    (H : FixedImages α a R L) (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ)
    (hL : 10*π < L) (ha' : 0 < a) :
    |c-kc (density φ) (α-1) 0| ≤ widthPrice α R * L^(-(α+1)) := by
  have ht := H.bottom_diff ha hu s p hL ha' he.1.1.le
  rw [he.2.1,zero_sub,abs_neg] at ht
  have hd := Band.derivativeLow_pos s
  rw [widthPrice,div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ (derivativeLow _ _),mul_assoc 2]
  rcases le_total c (kc (density φ) (α-1) 0) with hh|hh
  · rw [abs_of_nonpos (sub_nonpos.mpr hh),neg_sub]
    exact (below_slope s p.profile (ha'.trans he.1.1) hh).trans ((neg_le_abs _).trans ht)
  rw [abs_of_nonneg (sub_nonneg.mpr hh)]
  exact (above_slope s p.profile he.1.2.le hh).trans ((le_abs_self _).trans ht)

theorem fixedCost_limit (ha : 1 < α) : Tendsto (fixedCost α) atTop (𝓝 0) := by
  unfold fixedCost
  simpa only [mul_zero] using
    (tendsto_rpow_neg_atTop (show 0 < α+1 by linarith)).const_mul (fixedPrice α)

theorem fixed_edge (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (ha' : 0 < a) (hb : a < kc (density φ) (α-1) 0) :
    ∀ᶠ L : ℝ in atTop, ∃ c : ℝ, Edge (density φ) α a R L c := by
  have hR := hb.trans (Band.kc_lt s p.profile le_rfl)
  have hh := (fixedCost_limit ha).const_mul 2
  have hx := (tendsto_rpow_neg_atTop (show 0 < α+3 by linarith)).const_mul 4
  rw [mul_zero] at hh hx
  have hl := neg_pos.mpr (Band.m_below s p.profile le_rfl ha'.le hb)
  have hr := Band.m_high_pos s p.profile (le_refl R) (le_refl 0)
  filter_upwards [fixed_images ha hu ha' s.Rpos,eventually_gt_atTop (10*π),
    hh.eventually (gt_mem_nhds (Band.d_pos s.exponent)),
    hh.eventually (gt_mem_nhds hl),hh.eventually (gt_mem_nhds hr),
    hx.eventually (gt_mem_nhds (Band.derivativeLow_pos s))] with L H hL hd h₁ h₂ h₃
  apply H.edge ha hu s p hL (le_of_lt hd) h₃ ha' hR
  · exact sub_lt_iff_lt_add.mp ((abs_le.mp
      (H.bottom_diff ha hu s p hL ha' le_rfl)).2.trans_lt h₁) |>.trans_eq (neg_add_cancel _)
  have ht := (abs_le.mp (H.bottom_diff ha hu s p hL ha' hR.le)).1
  linarith only [ht,h₂]

theorem Stabilized.edge_test {n : ℕ} {H : Operators ν α L k}
    (hs : Stabilized H g u) (hc : 0 < u) (hg : 0 < g) (hL : movingLength n k = L) :
    Growing ν (periodicWeak ν α L k) ↔ fixedBottom ν α L k < 0 := by
  subst L
  let M : MovingBlock ν α u n k :=
    ⟨H.A,H.K,H.A_symm,H.K_symm,H.A_eq,H.K_eq,hc,hs.1⟩
  rw [fixedBottom_moving M]
  exact ⟨M.negative_of_growth,fun h => simple_growing (M.growth_of_negative hg hc hs.2 h)⟩

theorem edge_lattice (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (ha' : 0 < a) (hb : a < kc (density φ) (α-1) 0) :
    ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π →
    ∀ c : ℝ, Edge (density φ) α a R L c →
    ∀ n : ℕ, 0 < n → (Growing (density φ) (periodicWeak (density φ) α L (δ*n)) ↔
      δ*n < c) := by
  obtain ⟨_,_,_,_,h₀⟩ := interior_rates ha hu s p ha' hb
  have ht := (imageCost_limit ha).const_mul 2
  rw [mul_zero] at ht
  have hd := Band.d_pos s.exponent
  filter_upwards [h₀,stabilized_lattice ha hu s p,ht.eventually (gt_mem_nhds hd),
    eventually_gt_atTop (10*π)] with L hlow hstab hc hL
  intro δ hδ hper c he n hn
  have hk : 0 < δ*(n:ℝ) := by positivity
  rcases le_total (δ*n) a with hl|hl
  · have hh := hlow δ hδ hper (n:ℤ)
    rw [Int.cast_natCast] at hh
    exact iff_of_true (simple_growing (hh ⟨hk,hl⟩).1) (hl.trans_lt he.1.1)
  rcases le_total (δ*n) R with hr|hr
  · have hi := operators_exist ha hu s p hL hδ hper (by positivity : (n:ℤ) ≠ 0)
    have hj := hstab δ hδ hper (n:ℤ)
    rw [Int.cast_natCast] at hi hj
    obtain ⟨H⟩ := hi
    obtain ⟨u,h₁,h₂⟩ := hj hk H
    have h₃ : movingLength n (δ*n) = L := by
      rw [movingLength,div_eq_iff hk.ne',← hper]
      ring
    exact (h₂.edge_test h₁ s.gap_pos h₃).trans (he.2.2 _ ⟨hl,hr⟩).1
  have h := periodic_high (n:=(n:ℤ)) ha hu s p hL hδ hper (le_of_lt hc)
    (by rw [Int.cast_natCast]; exact hr)
  rw [Int.cast_natCast] at h
  exact iff_of_false (h.stable hd) (he.1.2.le.trans hr).not_gt

end GsqgSingular.Riesz
