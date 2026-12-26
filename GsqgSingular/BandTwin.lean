/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandLong

@[expose] public section

/-!
# Exactly two positive frequencies for a small phase rate

The roots refer directly to modes of the original weighted strip
operators. The smaller one is comparable to the phase rate, and
the larger one's gap to the threshold is comparable to its square.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε k h δ B μ : ℝ}

theorem tauSq_stable (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hb : kc ν q B ≤ k) : tauSq ν q k B = 0 := by
  by_cases he : ∃ t, ∃ x y, Level ν q k B t x y
  · obtain ⟨t,x,y,hl⟩ := he
    rw [← hl.eq_tauSq s p hk hB]
    exact hl.nonneg.eq_or_lt.elim Eq.symm fun ht =>
      (hb.not_gt (mode_in_band s p hk hB (sqrt_pos.mpr ht) hl.nonzero
        (hl.mode s p (sq_sqrt ht.le)))).elim
  rw [tauSq, dite_eq_right he]

theorem tauSq_mode_iff (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hμ : 0 < μ) :
    tauSq ν q k B = μ ^ 2 ↔ ∃ x y : Space ν, x ≠ 0 ∧ Mode ν q k B μ x y := by
  constructor
  · intro he
    have hb : k < kc ν q B := lt_of_not_ge fun h =>
      (sq_pos_of_pos hμ).ne ((tauSq_stable s p hk hB h).symm.trans he)
    obtain ⟨x,y,hl⟩ := (tauSq_band s p hk hB hb).2.2.2
    exact ⟨x,_,hl.nonzero,hl.mode s p he.symm⟩
  · rintro ⟨x,y,hx,hm⟩
    obtain ⟨a,v,w,ha,hv,he,_,_,hu⟩ := growing_mode s p hk hB (mode_in_band s p hk hB hμ hx hm)
    rw [(hu μ x y hμ hx hm).1]
    exact ((he.level s p ha hv).eq_tauSq s p hk hB).symm

theorem smaller_wave (s : Scales q R ε) (p : Profile ε ν) (hd : Long q R δ)
    (hb : δ < kc ν q 0) (hμ : 0 < μ) (hm : μ ^ 2 < tauSq ν q δ 0) :
    ∃ k ∈ Ioo 0 δ, tauSq ν q k 0 = μ ^ 2 ∧
      (∀ h ∈ Ioc 0 δ, tauSq ν q h 0 = μ ^ 2 → h = k) ∧
      longFloor q R * k ^ 2 ≤ μ ^ 2 ∧ μ ^ 2 ≤ 4 * d q * oddHigh q * k ^ 2 := by
  have he : ∃ x ∈ Ioo 0 δ, tauSq ν q x 0 < μ ^ 2 := by
    have hc : Continuous (fun x : ℝ => 4 * d q * oddHigh q * x ^ 2) := by fun_prop
    have h₁ : ∀ᶠ x in 𝓝[>] (0:ℝ), 4 * d q * oddHigh q * x ^ 2 < μ ^ 2 :=
      hc.continuousWithinAt.eventually (gt_mem_nhds (by
        simp only [zero_pow (by decide : 2 ≠ 0),mul_zero]
        exact sq_pos_of_pos hμ))
    have h₂ : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 δ ∧ tauSq ν q x 0 < μ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds hd.pos),h₁] with x hx hx' h₁'
      have hxδ : x < δ := hx'
      exact ⟨⟨hx,hxδ⟩,(long_rates s p hd hx hxδ.le (hxδ.trans hb).le).2.trans_lt h₁'⟩
    exact h₂.exists
  obtain ⟨a,ha,hl⟩ := he
  have hc : ContinuousOn (fun k => tauSq ν q k 0) (Icc a δ) :=
    (tauSq_continuous s p ha.1 le_rfl).mono (Icc_subset_Icc_right hb.le)
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc ha.2.le hc ⟨hl.le,hm.le⟩
  change tauSq ν q k 0 = μ ^ 2 at he
  have hp := ha.1.trans_le hk.1
  have hkd : k < δ := lt_of_le_of_ne hk.2 fun e => hm.ne (by rw [← he,e])
  have hr := long_rates s p hd hp hk.2 (hk.2.trans hb.le)
  rw [he] at hr
  refine ⟨k,⟨hp,hkd⟩,he,?_,hr⟩
  intro h hh hh'
  rcases lt_trichotomy k h with lt | rfl | gt
  · exact ((tauSq_rises s p hd hp lt hh.2 (hh.2.trans hb.le)).ne
      (he.trans hh'.symm)).elim
  · rfl
  exact ((tauSq_rises s p hd hh.1 gt hk.2 (hk.2.trans hb.le)).ne
    (hh'.trans he.symm)).elim

/-- Exactly two positive roots, stated against every L² test in the
complex quadrature equations. No frequency outside this pair has a
mode with the prescribed positive phase growth rate. -/
theorem two_frequencies (s : Scales q R ε) (p : Profile ε ν) :
    let k₀ := kc ν q 0
    ∃ μ₀ c₁ C₁ c₂ C₂ : ℝ, 0 < μ₀ ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∀ μ ∈ Ioo 0 μ₀, ∃ l r : ℝ, 0 < l ∧ l < 3/4 * k₀ ∧ 3/4 * k₀ < r ∧ r < k₀ ∧
        c₁ * l ^ 2 ≤ μ ^ 2 ∧ μ ^ 2 ≤ C₁ * l ^ 2 ∧
        c₂ * (k₀ - r) ≤ μ ^ 2 ∧ μ ^ 2 ≤ C₂ * (k₀ - r) ∧
        ∀ k > 0, (∃ x y : Space ν, x ≠ 0 ∧ Mode ν q k 0 μ x y) ↔ k = l ∨ k = r := by
  intro k₀
  have hk : 0 < k₀ := kc_pos s p le_rfl (Bstar_pos s p)
  obtain ⟨δ,hδ,hd⟩ := long_exists s (by positivity : 0 < 3/4 * k₀)
  have hb : δ < kc ν q 0 := hδ.trans (show 3 / 4 * k₀ < k₀ by linarith)
  obtain ⟨μ₀,c,C,hμ₀,hc,hC,hw⟩ := selected_wave s p
  have hp := lt_min (tauSq_band s p hd.pos le_rfl hb).1 (edgeWindow_pos s hd.pos)
  have hh := d_pos s.exponent
  have ho := oddHigh_pos s
  refine ⟨min μ₀ (√(min (tauSq ν q δ 0) (edgeWindow q R δ))),_,4 * d q * oddHigh q,c,C,
    lt_min hμ₀ (sqrt_pos.mpr hp),longFloor_pos s,by positivity,hc,hC,fun μ hμ => ?_⟩
  obtain ⟨hμ₁,hμ₂⟩ := lt_min_iff.mp hμ.2
  have h := (pow_lt_pow_left₀ hμ₂ hμ.1.le (by decide : 2 ≠ 0)).trans_eq (sq_sqrt hp.le)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨l,hl,el,ul,dl⟩ := smaller_wave s p hd hb hμ.1 h₁
  obtain ⟨r,hr,er,_,dr,dr',_⟩ := hw μ ⟨hμ.1,hμ₁⟩
  have hdr : δ ≤ r := (hδ.trans hr.1).le
  refine ⟨l,r,hl.1,hl.2.trans hδ,hr.1,hr.2,dl.1,dl.2,dr,dr',fun k hk' => ?_⟩
  rw [← tauSq_mode_iff s p hk' le_rfl hμ.1]
  refine ⟨fun he => ?_,fun he => he.elim (fun e => by rw [e,el]) (fun e => by rw [e,er])⟩
  rcases le_total k δ with hkd | hdk
  · exact Or.inl (ul k ⟨hk',hkd⟩ he)
  right
  have hkr : k ≤ kc ν q 0 := le_of_not_gt fun hgt =>
    (sq_pos_of_pos hμ.1).ne ((tauSq_stable s p hk' le_rfl hgt.le).symm.trans he)
  rcases lt_trichotomy k r with lt | rfl | gt
  · exact ((tauSq_falls s p hd.pos hdk lt hr.2.le le_rfl (he.trans_le h₂.le)).ne
      (er.trans he.symm)).elim
  · rfl
  exact ((tauSq_falls s p hd.pos hdr gt hkr le_rfl (er.trans_le h₂.le)).ne
    (he.trans er.symm)).elim

end GsqgSingular.Band
