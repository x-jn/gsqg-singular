/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandTaylor
public import GsqgSingular.BandRemainder
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# The slope at the upper edge and the selected frequency

The derivative from the unstable side is computed directly from the
first heat coefficient and the critical K-resolvent. A quadratic error
in the squared phase rate yields a quartic error for the selected wave.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε k B μ δ c : ℝ} {v w z : Space ν}

def edgeSlope (ν : Measure ℝ) (q c : ℝ) (v z : Space ν) :=
  (2 * formCoeff ν q c 2 1 v / c) / ⟪v,z⟫_ℝ

theorem edgeSlope_pos (s : Scales q R ε) (p : Profile ε ν) (hc : 0 < c) (hB : 0 ≤ B)
    (he : Level ν q c B 0 v z) : 0 < edgeSlope ν q c v z := by
  have hp := he.response.positive s p hc hB he.nonzero
  have hm : 0 < mass ν v := by rw [mass_space]; exact sq_pos_of_pos (norm_pos_iff.mpr he.nonzero)
  have := firstCoeff_pos s p (Lp.memLp v) hc hm
  unfold edgeSlope
  positivity

private theorem level_pair_error (s : Scales q R ε) (p : Profile ε ν) (hδ : 0 < δ)
    (hk : δ ≤ k) (hB : 0 ≤ B) (hb : k ≤ kc ν q B)
    (he : Level ν q (kc ν q B) B 0 v z) (hw : Response ν q k B v w) :
    |tauSq ν q k B * (⟪v,w⟫_ℝ - ⟪v,z⟫_ℝ)| ≤
      (2 * R * variation q R δ * edgeUpper q R δ B) * (kc ν q B - k) ^ 2 := by
  have hk' := hδ.trans_le hk
  have hc := hk'.trans_le hb
  have hr := (kc_lt s p hB).le
  have h₀ := (tauSq_closed s p hk' hB hb).1
  have h₁ := (tauSq_distance s p hδ hk hB hb).2
  have h₂ := hw.step_upper he.response s p hδ hk hb hr hB (he.variance s p hc hr hB).2.1
  have h₃ : kc ν q B ^ 2 - k ^ 2 ≤ 2 * R * (kc ν q B - k) := by
    linarith only [mul_le_mul_of_nonneg_right
      (show kc ν q B + k ≤ 2 * R by linarith) (sub_nonneg.mpr hb)]
  rw [abs_mul,abs_of_nonneg h₀]
  have h₄ := mul_le_mul h₁ (h₂.trans (mul_le_mul_of_nonneg_left h₃ (variation_pos s hδ).le))
    (abs_nonneg _) (h₀.trans h₁)
  linarith only [h₄]

/-- A quantitative left Taylor expansion, for all frequencies between
the chosen positive lower endpoint and the cutoff. -/
theorem tauSq_edge_expansion (s : Scales q R ε) (p : Profile ε ν) (hδ : 0 < δ)
    (hB : 0 ≤ B) (hb : δ ≤ kc ν q B) (he : Level ν q (kc ν q B) B 0 v z) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ Icc δ (kc ν q B),
      |tauSq ν q k B - edgeSlope ν q (kc ν q B) v z * (kc ν q B - k)| ≤
        C * (kc ν q B - k) ^ 2 := by
  let c := kc ν q B
  let F := formCoeff ν q c 2 1 v
  let A := edgeTest q R δ B ^ 2 / d q
  let N := (F + 4 * (D ν q c B v - D ν q 0 B v)) / c ^ 2
  let M := 2 * R * variation q R δ * edgeUpper q R δ B
  let C := (A + N + M) / ⟪v,z⟫_ℝ
  have hc := hδ.trans_le hb
  have hi := he.response.positive s p hc hB he.nonzero
  refine ⟨1 + |C|,by positivity,fun k hk => ?_⟩
  obtain ⟨w,hw⟩ := response_exists s p (hδ.trans_le hk.1) (hk.2.trans (kc_lt s p hB).le) hB v
  have h₁ := abs_le.mp (level_residual s p hδ hk.1 hB hk.2 he hw)
  have h₂ := abs_le.mp (D_taylor s p (Lp.memLp v) hc B ⟨hδ.le.trans hk.1,hk.2⟩)
  have h₃ := abs_le.mp (level_pair_error s p hδ hk.1 hB hk.2 he hw)
  have h₀ : D ν q (kc ν q B) B v = 0 := by rw [he.diag s p,neg_zero,zero_mul]
  have h₄ : |tauSq ν q k B * ⟪v,z⟫_ℝ - (2 * F / c) * (c-k)| ≤
      (A + N + M) * (c-k) ^ 2 := by
    unfold A N M F c
    rw [abs_le]
    constructor <;> linarith only [h₀,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  have h₅ : tauSq ν q k B - edgeSlope ν q (kc ν q B) v z * (kc ν q B-k) =
      (tauSq ν q k B * ⟪v,z⟫_ℝ - (2 * F / c) * (c-k)) / ⟪v,z⟫_ℝ := by
    unfold edgeSlope F c
    field_simp
  rw [h₅,abs_div,abs_of_pos hi]
  refine (div_le_div_of_nonneg_right h₄ hi.le).trans ?_
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_left zero_le_one)) (sq_nonneg _)

private theorem left_derivative {f : ℝ → ℝ} {a C : ℝ}
    (hδ : δ < c) (hz : f c = 0)
    (h : ∀ k ∈ Icc δ c, |f k - a * (c-k)| ≤ C * (c-k) ^ 2) :
    HasDerivWithinAt f (-a) (Iic c) c := by
  rw [hasDerivWithinAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun k => C * (c-k)) (𝓝[Iic c \ {c}] c) (𝓝 0) := by
    have hc : Continuous (fun k => C * (c-k)) := by fun_prop
    simpa only [sub_self,mul_zero] using
      (hc.continuousWithinAt (x := c) (s := Iic c \ {c})).tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hδ)] with k hk hk'
  have hkc : k < c := lt_of_le_of_ne hk.1 hk.2
  have hp := sub_pos.mpr hkc
  have he : _root_.slope f c k - -a = (f k - a * (c-k)) / (k-c) := by
    rw [slope_def_field,hz]
    have hn := sub_ne_zero.mpr hkc.ne
    field_simp
    ring
  rw [Real.norm_eq_abs,he,abs_div,abs_sub_comm k c,abs_of_pos hp,div_le_iff₀ hp]
  rw [mul_assoc,← sq]
  exact h k ⟨(mem_Ioi.mp hk').le,hkc.le⟩

/-- The slope at the cutoff is nonzero from the unstable side. -/
theorem tauSq_left_derivative (s : Scales q R ε) (p : Profile ε ν)
    (hB : 0 ≤ B) (hb : B < Bstar ν q) (he : Level ν q (kc ν q B) B 0 v z) :
    0 < edgeSlope ν q (kc ν q B) v z ∧
    HasDerivWithinAt (fun k => tauSq ν q k B) (-edgeSlope ν q (kc ν q B) v z)
      (Iic (kc ν q B)) (kc ν q B) := by
  have hc := kc_pos s p hB hb
  have hδ := half_lt_self hc
  obtain ⟨C,_,hC⟩ := tauSq_edge_expansion s p (half_pos hc) hB hδ.le he
  exact ⟨edgeSlope_pos s p hc hB he,left_derivative hδ (tauSq_edge s p hB hb).1 hC⟩

private theorem invert_quadratic {a C l : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hl : 0 < l) (hk : k ≤ c) (h₁ : l * (c-k) ≤ μ ^ 2)
    (h₂ : |μ ^ 2 - a * (c-k)| ≤ C * (c-k) ^ 2) :
    |k - (c - μ ^ 2 / a)| ≤ (C / (a * l ^ 2)) * μ ^ 4 := by
  have h₃ := pow_le_pow_left₀ (mul_nonneg hl.le (sub_nonneg.mpr hk)) h₁ 2
  have he : k - (c - μ ^ 2 / a) = (μ ^ 2 - a * (c-k)) / a := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos ha]
  refine (div_le_div_of_nonneg_right h₂ ha.le).trans ?_
  field_simp
  linarith only [h₃]

/-- A uniform O(μ⁴) remainder at the larger selected frequency.
The coefficient is the reciprocal of the left-hand slope magnitude. -/
theorem selected_quartic (s : Scales q R ε) (p : Profile ε ν) :
    let k₀ := kc ν q 0
    ∃ μ₀ a C : ℝ, 0 < μ₀ ∧ 0 < a ∧ 0 < C ∧
      HasDerivWithinAt (fun k => tauSq ν q k 0) (-a) (Iic k₀) k₀ ∧
      ∀ μ ∈ Ioo 0 μ₀, ∃ k ∈ Ioo (3/4*k₀) k₀, tauSq ν q k 0 = μ ^ 2 ∧
        (∀ h ∈ Icc (3/4*k₀) k₀, tauSq ν q h 0 = μ ^ 2 → h = k) ∧
        |k - (k₀ - μ ^ 2 / a)| ≤ C * μ ^ 4 ∧
        ∃ x y : Space ν, x ≠ 0 ∧ Mode ν q k 0 μ x y ∧
          Frozen ν q k 0 (exponential k μ x) (exponential k μ y) := by
  intro k₀
  have hB := Bstar_pos s p
  have hk : 0 < k₀ := kc_pos s p le_rfl hB
  have hδ : 0 < 3/4 * k₀ := by positivity
  have hb : 3/4 * k₀ ≤ kc ν q 0 := by change 3/4*k₀ ≤ k₀; linarith
  obtain ⟨v,z,he⟩ := (tauSq_edge s p le_rfl hB).2
  obtain ⟨ha,hD⟩ := tauSq_left_derivative s p le_rfl hB he
  obtain ⟨M,hM,hT⟩ := tauSq_edge_expansion s p hδ le_rfl hb he
  obtain ⟨μ₀,l,L,hμ₀,hl,_,hw⟩ := selected_wave s p
  refine ⟨μ₀,_,M / (edgeSlope ν q (kc ν q 0) v z * l ^ 2),hμ₀,ha,by positivity,hD,?_⟩
  intro μ hμ
  obtain ⟨k,hk',ht,hu,hd,_,hg⟩ := hw μ hμ
  refine ⟨k,hk',ht,hu,invert_quadratic ha hM hl hk'.2.le hd ?_,hg⟩
  rw [← ht]
  exact hT k ⟨hk'.1.le,hk'.2.le⟩

end GsqgSingular.Band
