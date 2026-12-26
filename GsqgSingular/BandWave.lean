/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandRates
public import GsqgSingular.BandEvolution

@[expose] public section

/-!
# Selection of the larger slow wave

Every sufficiently small prescribed positive phase rate gives
exactly one frequency above a fixed interior point of the band.
Its distance from the cutoff has two-sided quadratic bounds.
-/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {q R ε k h δ B t u μ : ℝ}

def edgeLower (q R δ : ℝ) := derivativeLow q R * floorK q R δ
def edgeUpper (q R δ B : ℝ) := 4 * L q 1 0 * (q * δ ^ (q-1)) * Khi q R B

theorem edgeLower_pos (s : Scales q R ε) (hδ : 0 < δ) : 0 < edgeLower q R δ :=
  mul_pos (derivativeLow_pos s) (floorK_pos s hδ)

theorem edgeUpper_pos (s : Scales q R ε) (hδ : 0 < δ) (hB : 0 ≤ B) :
    0 < edgeUpper q R δ B := by
  have hq := s.exponent.1
  have hl := L_pos s.exponent zero_lt_one 0
  have hi := Khi_pos s s.Rpos hB
  unfold edgeUpper
  positivity

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem tauSq_distance (s : Scales q R ε) (p : Profile ε ν) (hδ : 0 < δ)
    (hk : δ ≤ k) (hB : 0 ≤ B) (hb : k ≤ kc ν q B) :
    edgeLower q R δ * (kc ν q B - k) ≤ tauSq ν q k B ∧
    tauSq ν q k B ≤ edgeUpper q R δ B * (kc ν q B - k) := by
  have hk' := hδ.trans_le hk
  have hr := (kc_lt s p hB).le
  have hs : B < Bstar ν q :=
    lt_of_not_ge fun h => (hk'.trans_le hb).ne' (kc_zero s p h)
  have hbr : B ∈ Icc 0 (Bstar ν q) := ⟨hB,hs.le⟩
  have hm := m_frequency s p (shear_range s p hbr) hk'.le hb hr
  rw [kc_root s p hbr, zero_sub] at hm
  have hq := frequency_power s hδ hk hb hr
  have ht := tauSq_closed s p hk' hB hb
  have h₁ : derivativeLow q R * (kc ν q B - k) ≤ -m ν q k B := by
    rw [derivativeLow,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hq.1 (slope_pos s.exponent R).le).trans hm.1
  have h₂ := hm.2.trans (mul_le_mul_of_nonneg_left hq.2
    (mul_nonneg (by norm_num) (L_nonneg s.exponent 1 0)))
  have hf : floorK q R δ ≤ Klo q R k B := le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hk 2) (oddLow_pos s.exponent s.Rpos).le)
    (le_add_of_nonneg_left (by positivity))
  have hn := (mul_nonneg (derivativeLow_pos s).le (sub_nonneg.mpr hb)).trans h₁
  refine ⟨le_trans ?_ ht.2.1, ht.2.2.1.trans ?_⟩
  · rw [edgeLower,mul_right_comm]
    exact mul_le_mul h₁ hf (floorK_pos s hδ).le hn
  have h₃ := mul_le_mul h₂ (Khi_mono s hk'.le (hb.trans hr) B) (Khi_pos s hk' hB).le
    (hn.trans h₂)
  unfold edgeUpper
  linarith only [h₃]

theorem selected_frequency (s : Scales q R ε) (p : Profile ε ν)
    (hB : 0 ≤ B) (hδ : 0 < δ) (hb : δ < kc ν q B)
    (hμ : 0 < μ) (h₁ : μ ^ 2 < tauSq ν q δ B) (h₂ : μ ^ 2 ≤ edgeWindow q R δ) :
    ∃ k ∈ Ioo δ (kc ν q B), tauSq ν q k B = μ ^ 2 ∧
      (∀ h ∈ Icc δ (kc ν q B), tauSq ν q h B = μ ^ 2 → h = k) ∧
      edgeLower q R δ * (kc ν q B - k) ≤ μ ^ 2 ∧
      μ ^ 2 ≤ edgeUpper q R δ B * (kc ν q B - k) ∧
      ∃ x y : Space ν, x ≠ 0 ∧ Mode ν q k B μ x y ∧
        Frozen ν q k B (exponential k μ x) (exponential k μ y) := by
  have hs : B < Bstar ν q := lt_of_not_ge fun h => (hδ.trans hb).ne' (kc_zero s p h)
  have hz := (tauSq_edge s p hB hs).1
  have h₀ : tauSq ν q (kc ν q B) B < μ ^ 2 := hz.trans_lt (sq_pos_of_pos hμ)
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc' hb.le (tauSq_continuous s p hδ hB)
    ⟨h₀.le,h₁.le⟩
  change tauSq ν q k B = μ ^ 2 at he
  have hl : δ < k := lt_of_le_of_ne hk.1 fun e => (show _ ≠ _ from h₁.ne)
    (by rw [← he, e])
  have hr : k < kc ν q B := lt_of_le_of_ne hk.2 fun e => h₀.ne (by rw [← he, e])
  have hd := tauSq_distance s p hδ hk.1 hB hk.2
  rw [he] at hd
  obtain ⟨x,y,hy⟩ := (tauSq_closed s p (hδ.trans hl) hB hk.2).2.2.2
  have hm := hy.mode s p he.symm
  refine ⟨k,⟨hl,hr⟩,he,?_,hd.1,hd.2,x,_,hy.nonzero,hm,hm.evolves s p⟩
  intro h hh hh'
  rcases lt_trichotomy k h with lt | rfl | gt
  · exact ((tauSq_falls s p hδ hk.1 lt hh.2 hB (he.trans_le h₂)).ne
      (hh'.trans he.symm)).elim
  · rfl
  exact ((tauSq_falls s p hδ hh.1 gt hk.2 hB (hh'.trans_le h₂)).ne
    (he.trans hh'.symm)).elim

/-- The upper root used to prescribe the stretching-wave clock. -/
theorem selected_wave (s : Scales q R ε) (p : Profile ε ν) :
    let k₀ := kc ν q 0
    ∃ μ₀ c C : ℝ, 0 < μ₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ μ ∈ Ioo 0 μ₀, ∃ k ∈ Ioo (3/4*k₀) k₀, tauSq ν q k 0 = μ ^ 2 ∧
        (∀ h ∈ Icc (3/4*k₀) k₀, tauSq ν q h 0 = μ ^ 2 → h = k) ∧
        c * (k₀ - k) ≤ μ ^ 2 ∧ μ ^ 2 ≤ C * (k₀ - k) ∧
        ∃ x y : Space ν, x ≠ 0 ∧ Mode ν q k 0 μ x y ∧
          Frozen ν q k 0 (exponential k μ x) (exponential k μ y) := by
  intro k₀
  have hk : 0 < k₀ := kc_pos s p le_rfl (Bstar_pos s p)
  let δ := 3/4*k₀
  have hδ : 0 < δ := by unfold δ; positivity
  have hb : δ < kc ν q 0 := by change δ < k₀; unfold δ; linarith
  have hp := lt_min (tauSq_band s p hδ le_rfl hb).1 (edgeWindow_pos s hδ)
  refine ⟨√(min (tauSq ν q δ 0) (edgeWindow q R δ)),_,_,sqrt_pos.mpr hp,
    edgeLower_pos s hδ,edgeUpper_pos s hδ (le_refl 0),fun μ hμ => ?_⟩
  have h := (pow_lt_pow_left₀ hμ.2 hμ.1.le (by decide : 2 ≠ 0)).trans_eq (sq_sqrt hp.le)
  exact selected_frequency s p le_rfl hδ hb hμ.1 (lt_min_iff.mp h).1 (lt_min_iff.mp h).2.le

end GsqgSingular.Band
