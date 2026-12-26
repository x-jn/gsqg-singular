/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandClip
public import GsqgSingular.MonotoneBandWeights

@[expose] public section

/-!
# Positive pointwise bounds for the growing and threshold vectors

The comparison principle turns the bounds on the coupled right-hand
sides into lower bounds. All statements are independent of a choice
of representatives in L². The final normalization is by the pairing.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {q R ε k B t : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {x y : Space ν}

theorem Level.even_bounds (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : B ∈ Icc 0 (4 * d q)) :
    ∀ᵐ u ∂ν, x u ∈ Icc (1/8 : ℝ) 2 := by
  have hb := hl.clip_bounds s p hk hr hB
  have hu : (1/8:ℝ) • e ν ≤ x := by
    refine liftK_compare s p hk hr hB.1 ⟨s.gap_pos.le,le_rfl⟩ ?_
    rw [map_smul]
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_smul (1/8:ℝ) (liftK s p k B (gap q R) (e ν)),
      liftK_e_ae s p ⟨hk.le,hr⟩ hB.1 (gap q R),p.strip,hb,hl.even_lift_ae s p,
      hl.reflected_small s p hk hr hB.1] with u hs he hi hc hf hg
    rw [hs,Pi.smul_apply,smul_eq_mul,he,hf]
    linarith only [s.fourteen,gamma_gap_bound s p ⟨hk.le,hr⟩ hB hi,
      (abs_le.mp hg).1,(abs_le.mp hc.2).2,d_pos s.exponent]
  filter_upwards [hb,(Lp.coeFn_le _ _).mpr hu,Lp.coeFn_smul (1/8:ℝ) (e ν),e_ae ν]
    with u h he hs hi
  rw [hs,Pi.smul_apply,smul_eq_mul,hi,mul_one] at he
  exact ⟨he,(le_abs_self _).trans h.1⟩

theorem Level.odd_bounds (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : B ∈ Icc 0 (4 * d q)) :
    ∀ᵐ u ∂ν, y u ∈ Icc ((1/8) / Khi q k B) (2 / Klo q R k B) := by
  let a := (1/8) / Khi q k B
  let b := 2 / Klo q R k B
  have ha := Khi_pos s hk hB.1
  have hb := Klo_pos s hk hB.1
  have h₀ := hl.even_bounds s p hk hr hB
  have h₁ : a • e ν ≤ y := by
    refine liftK_compare s p hk hr hB.1 ⟨le_rfl,s.gap_pos.le⟩ ?_
    rw [map_smul,liftK_zero s p k B,hl.odd_equation s p]
    have he := liftK_e_ae s p ⟨hk.le,hr⟩ hB.1 0
    rw [liftK_zero] at he
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [h₀,he,p.strip,Lp.coeFn_smul a (formOp s p k B 0 (e ν))]
      with u h hg hs hw
    rw [hw,Pi.smul_apply,smul_eq_mul,hg,add_zero]
    have hh := (bandGamma_bounds s p ⟨hk.le,hr⟩ hB.1 hs).2.trans (min_le_left _ _)
    refine (mul_le_mul_of_nonneg_left hh (by unfold a; positivity : 0 ≤ a)).trans ?_
    rw [show a * Khi q k B = 1/8 from div_mul_cancel₀ _ ha.ne']
    exact h.1
  have h₂ : y ≤ b • e ν := by
    refine liftK_compare s p hk hr hB.1 ⟨le_rfl,s.gap_pos.le⟩ ?_
    rw [map_smul,liftK_zero s p k B,hl.odd_equation s p]
    have he := liftK_e_ae s p ⟨hk.le,hr⟩ hB.1 0
    rw [liftK_zero] at he
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [h₀,he,p.strip,Lp.coeFn_smul b (formOp s p k B 0 (e ν))]
      with u h hg hs hw
    rw [hw,Pi.smul_apply,smul_eq_mul,hg,add_zero]
    have hh := (bandGamma_bounds s p ⟨hk.le,hr⟩ hB.1 hs).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by unfold b; positivity : 0 ≤ b))
    rw [show b * Klo q R k B = 2 from div_mul_cancel₀ _ hb.ne']
    exact h.2
  filter_upwards [(Lp.coeFn_le _ _).mpr h₁,(Lp.coeFn_le _ _).mpr h₂,
    Lp.coeFn_smul a (e ν),Lp.coeFn_smul b (e ν),e_ae ν] with u hu hv h₃ h₄ he
  rw [h₃,Pi.smul_apply,smul_eq_mul,he,mul_one] at hu
  rw [h₄,Pi.smul_apply,smul_eq_mul,he,mul_one] at hv
  exact ⟨hu,hv⟩

def scaleFloor (q R : ℝ) := √(omegaLow q R / 2)
def scaleCeil (q R : ℝ) := √(2 * omegaHigh q R)

theorem scaleFloor_pos (s : Scales q R ε) : 0 < scaleFloor q R :=
  sqrt_pos.mpr (half_pos (omegaLow_pos s))

theorem scaleCeil_pos (s : Scales q R ε) : 0 < scaleCeil q R :=
  sqrt_pos.mpr (mul_pos zero_lt_two (omegaHigh_pos s))

theorem phaseScale_pos (s : Scales q R ε) (p : Profile ε ν)
    {z : ℝ × ℝ} (hz : z ∈ activeBand ν q) : 0 < phaseScale s p z :=
  inv_pos.mpr (sqrt_pos.mpr (levelVector_pairing_pos s p hz))

theorem phaseScale_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    phaseScale s p (k,B) ∈ Icc (scaleFloor q R * √(omegaBand q k B))
      (scaleCeil q R * √(omegaBand q k B)) := by
  have hz : (k,B) ∈ activeBand ν q := ⟨hk,hB,hc⟩
  have hp := phaseScale_pos s p hz
  obtain ⟨hl,hu,_⟩ := phase_mass_bounds s p hk hB hc
  rw [phaseXi,norm_smul,mul_pow,Real.norm_of_nonneg hp.le] at hl hu
  obtain ⟨h₁,h₂,_⟩ := (levelVector_spec s p hz).variance s p hk
    (hc.trans (kc_lt s p hB).le) hB
  have hw := omegaBand_pos s hk hB
  have hf := omegaLow_pos s
  have he := omegaHigh_pos s
  constructor
  · apply le_of_sq_le_sq _ hp.le
    rw [mul_pow,scaleFloor,sq_sqrt (half_pos hf).le,sq_sqrt hw.le]
    linarith only [hl,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (phaseScale s p (k,B)))]
  apply le_of_sq_le_sq _ (mul_nonneg (scaleCeil_pos s).le (sqrt_nonneg _))
  rw [mul_pow,scaleCeil,sq_sqrt (by positivity),sq_sqrt hw.le]
  linarith only [hu,mul_le_mul_of_nonneg_left h₁ (sq_nonneg (phaseScale s p (k,B)))]

theorem phaseXi_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    ∀ᵐ u ∂ν, phaseXi s p (k,B) u ∈ Icc (scaleFloor q R * √(omegaBand q k B) * (1/8))
      (scaleCeil q R * √(omegaBand q k B) * 2) := by
  have hz : (k,B) ∈ activeBand ν q := ⟨hk,hB,hc⟩
  have ha := phaseScale_bounds s p hk hB hc
  have hx := (levelVector_spec s p hz).even_bounds s p hk
    (hc.trans (kc_lt s p hB).le) (shear_active s p hk hB hc)
  filter_upwards [hx,Lp.coeFn_smul (phaseScale s p (k,B)) (levelVector s p (k,B))]
    with u hu hs
  rw [phaseXi,hs,Pi.smul_apply,smul_eq_mul]
  exact ⟨mul_le_mul ha.1 hu.1 (by norm_num) (phaseScale_pos s p hz).le,
    mul_le_mul ha.2 hu.2 (by linarith [hu.1])
      (mul_nonneg (scaleCeil_pos s).le (sqrt_nonneg _))⟩

theorem phaseEta_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    ∀ᵐ u ∂ν, phaseEta s p (k,B) u ∈
      Icc (scaleFloor q R * (1/8) / omegaHigh q R / √(omegaBand q k B))
        (scaleCeil q R * 2 / omegaLow q R / √(omegaBand q k B)) := by
  have hz : (k,B) ∈ activeBand ν q := ⟨hk,hB,hc⟩
  have hr := hc.trans (kc_lt s p hB).le
  have ha := phaseScale_bounds s p hk hB hc
  have hx := (levelVector_spec s p hz).odd_bounds s p hk hr (shear_active s p hk hB hc)
  have hl := omegaLow_pos s
  have hh := omegaHigh_pos s
  have hw := omegaBand_pos s hk hB
  have hs := sqrt_pos.mpr hw
  have hk₁ := Klo_pos s hk hB
  have hk₂ := Khi_pos s hk hB
  filter_upwards [hx,Lp.coeFn_smul (phaseScale s p (k,B)) (responseVector s p (k,B))]
    with u hu he
  rw [phaseEta,he,Pi.smul_apply,smul_eq_mul]
  have h₁ := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/8) hk₂
    (Khi_le_omegaHigh s ⟨hk.le,hr⟩ hB)).trans hu.1
  have h₂ := hu.2.trans (div_le_div_of_nonneg_left zero_le_two (mul_pos hl hw)
    (omegaLow_le_Klo s k hB))
  constructor
  · refine le_trans ?_ (mul_le_mul ha.1 h₁ (by positivity) (phaseScale_pos s p hz).le)
    apply le_of_eq
    field_simp
    ring_nf
    simp only [sq_sqrt hw.le]
  refine (mul_le_mul ha.2 h₂ ((by positivity : 0 < (1/8) / (omegaHigh q R * omegaBand q k B)).le.trans
    h₁) (mul_nonneg (scaleCeil_pos s).le hs.le)).trans ?_
  apply le_of_eq
  field_simp
  ring_nf
  simp only [sq_sqrt hw.le]

end GsqgSingular.Band
