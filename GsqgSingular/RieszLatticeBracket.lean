/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszHighGap
public import GsqgSingular.RieszPrescribed

@[expose] public section

/-!
# Bracketing the periodic edge at an integer horizontal mode

In the middle frequency range the image error is smaller than one grid
spacing. This permits an exact count of the unstable integer blocks
without differentiating the periodized kernel at fixed period.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Bump Scales Profile density d kc m derivativeLow floorK)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {q α R ε a b k δ L w : ℝ} {n : ℕ} {φ : ℝ → ℝ}

theorem below_slope (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hb : k ≤ kc ν q 0) :
    derivativeLow q R * (kc ν q 0-k) ≤ -m ν q k 0 := by
  have hr := (Band.kc_lt s p (le_refl 0)).le
  have h₀ := (Band.frequency_power s hk le_rfl hb hr).1
  have hm := (Band.m_frequency s p (Band.shear_range s p ⟨le_rfl,(Band.Bstar_pos s p).le⟩)
    hk.le hb hr).1
  rw [Band.kc_root s p ⟨le_rfl,(Band.Bstar_pos s p).le⟩,zero_sub] at hm
  rw [derivativeLow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₀ (Band.slope_pos s.exponent R).le).trans hm

def Bracket (ν : Measure ℝ) [IsProbabilityMeasure ν] (α L k b w : ℝ) : Prop :=
  let P := periodicWeak ν α L k
  (k < b-w → Growing ν P) ∧ (Growing ν P → k < b+w ∧ SimpleGrowth ν P)

theorem middle_bracket (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (h₀ : 0 < a) (hn : 5*R < n) (hk : k ∈ Icc a R) (hw : 0 ≤ w)
    (hd : 2*movingPrice α R n < d (α-1))
    (hK : 2*movingPrice α R n ≤ floorK (α-1) R a/2)
    (he : 2*movingPrice α R n ≤ derivativeLow (α-1) R*w) :
    Bracket (density φ) α (movingLength n k) k (kc (density φ) (α-1) 0) w := by
  obtain ⟨M⟩ := movingBlock_exists ha hu s p h₀ hn hK hk
  have hh : k ∈ Ioc 0 R := ⟨h₀.trans_le hk.1,hk.2⟩
  have hm := abs_le.mp (periodic_bottom ha hu s p hn hh M)
  have hs := periodic_simple ha hu s p hn hh M hd
  have hc := Band.derivativeLow_pos s
  constructor
  · intro hb
    have hlow := below_slope s p.profile hh.1 (by linarith only [hb,hw])
    have hgap := mul_lt_mul_of_pos_left (show w < kc (density φ) (α-1) 0 - k
      by linarith only [hb]) hc
    have hneg : ray M.A < 0 := by linarith only [hm.2,hlow,hgap,he]
    exact simple_growing (M.growth_of_negative s.gap_pos (sub_pos.mpr hd)
      (moving_gap ha hu s p hn hh M) hneg)
  intro hg
  obtain ⟨hneg,hsimple⟩ := hs.mp hg
  refine ⟨?_,hsimple⟩
  by_contra! hb
  have hhigh := above_slope s p.profile hk.2 (by linarith only [hb,hw])
  have hgap := mul_le_mul_of_nonneg_left (show w ≤ k - kc (density φ) (α-1) 0
    by linarith only [hb]) hc.le
  linarith only [hm.1,hhigh,hgap,he,hneg]

theorem near_price (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε) (h₀ : 0 < a) :
    ∃ C > 0, ∀ {n : ℕ} {δ : ℝ}, 0 < n → 0 < δ → a ≤ δ*n →
      2 * movingPrice α R n ≤ derivativeLow (α-1) R * (C * δ^(α+1)) := by
  obtain ⟨B,hB,h⟩ := movingPrice_power ha hu s.Rpos
  have hd := Band.derivativeLow_pos s
  refine ⟨2*B / derivativeLow (α-1) R * a^(-(α+1)),by positivity,?_⟩
  intro n δ hn hδ hk
  have hi := rpow_le_rpow_of_nonpos h₀ hk (show -(α+1) ≤ 0 by linarith)
  rw [mul_rpow hδ.le (Nat.cast_nonneg n)] at hi
  have hj : (n:ℝ)^(-(α+1)) ≤ a^(-(α+1)) * δ^(α+1) := by
    rw [← div_le_iff₀ (rpow_pos_of_pos hδ _),div_eq_inv_mul,
      ← rpow_neg hδ.le]
    exact hi
  have he := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2*B by positivity)
  refine (mul_le_mul_of_nonneg_left (h n hn) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  refine he.trans_eq ?_
  field_simp

theorem near_lattice (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)] (h₀ : 0 < a) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π →
      ∀ n : ℕ, δ*n ∈ Icc a R →
      Bracket (density φ) α L (δ*n) (kc (density φ) (α-1) 0) (C*δ^(α+1)) := by
  obtain ⟨C,hC,h⟩ := near_price ha hu s h₀
  have ht := (movingPrice_limit ha R).const_mul 2
  rw [mul_zero] at ht
  have hd := ht.eventually (gt_mem_nhds (Band.d_pos s.exponent))
  have hK := ht.eventually (gt_mem_nhds (half_pos (Band.floorK_pos s h₀)))
  have hn := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (5*R))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.and (hK.and hn))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (2*π*N/a)] with L hL
  intro δ hδ hper n hk
  have hL' : 0 < L := lt_of_le_of_lt (by positivity) hL
  have hn' : (N:ℝ) < n := by
    apply lt_of_mul_lt_mul_left _ two_pi_pos.le
    have ht' := (div_lt_iff₀ h₀).mp hL
    linarith only [ht',mul_le_mul_of_nonneg_left hk.1 hL'.le,congrArg (· * (n:ℝ)) hper]
  have hn₀ : N < n := by exact_mod_cast hn'
  obtain ⟨h₁,h₂,h₃⟩ := hN n hn₀.le
  have hk' := h₀.trans_le hk.1
  have he : movingLength n (δ*n) = L := by
    rw [movingLength,div_eq_iff hk'.ne',← hper]
    ring
  have hg := middle_bracket ha hu s p h₀ h₃ hk (by positivity) h₁ (le_of_lt h₂)
    (h (Nat.zero_lt_of_lt hn₀) hδ hk.1)
  rwa [he] at hg

end GsqgSingular.Riesz
