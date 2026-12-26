/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothEulerian
public import GsqgSingular.BandSmoothMatrix
public import GsqgSingular.BandSmoothParameter
public import GsqgSingular.BandSmoothCanonical
public import GsqgSingular.BandSmoothNegative
public import GsqgSingular.BandSmoothWaveInverse

@[expose] public section

/-!
# Tuned smooth growing wave and vertical inverse

For every exponent in the singular range we obtain a smooth compact
strip, smooth scalar growth, and the pointwise graph inverses at all
nonresonant wave shifts. The constants at every vertical order are
chosen before the small phase speed. All statements refer to the
frozen problem on the vertical line.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace GsqgSingular.Band
open Horizontal.VerticalJet Hyperplane

theorem smooth_tuned_wave {ε q R : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    (s : Scales q R ε) (h : Bump ε φ) :
    ∃ μ₀ > 0, ∃ c > 0, ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ μ ∈ Ioo 0 μ₀, ∃ k, Tuned (density φ) q R μ k ∧
        sigma (density φ) q k 0 = k*μ ∧ tauSq (density φ) q k 0 = μ^2 ∧
        ∃ f, SmoothWave ε φ q k μ f ∧ (∀ z ∈ I ε, c ≤ (f z).re) ∧
          (∀ z ∈ domain ε, Integrable (graphRow q k f z) (both (density φ)) ∧
            graphAction (density φ) q k 0 f z = ((k*μ:ℝ):ℂ) * f z) ∧
          potential q k (scalarWave φ f) 0 = (centerMass φ q k f:ℂ) ∧
          centerMass φ q k f ∈ Icc (2 * (G q R 2 * c)) (2 * base q (3/4)) ∧
          ∀ m, JetBound ε f m (C m) ∧ JetBound ε (imaginary f) m (μ*C m) ∧
            ∀ n j : ℝ, (|j| = 1 ∧ 2 ≤ n) ∨ (2 ≤ |j| ∧ 1 ≤ n) →
              JetInverse ε φ q (k*j) (n*(k*μ)) m (C m * resolventWeight k μ n j) := by
  obtain ⟨μ₀,hμ₀,hw⟩ := tuned_wave s h.profile
  obtain ⟨c,hc,A,ha⟩ := smooth_high_pointwise s h
  choose D hD hd using smooth_wave_inverse s h
  refine ⟨μ₀,hμ₀,c,hc,fun m => max (A m) (D m),
    fun m => (hD m).trans_le (le_max_right _ _),?_⟩
  intro μ hμ
  obtain ⟨k,v,ht,hs,x,y,hx,hm⟩ := hw μ hμ
  obtain ⟨f,hf,hl,hj,hp,h₁,h₂⟩ := ha k μ v.lower hμ.1 ht
  refine ⟨k,v,hs,ht,f,hf,hl,hp,h₁,h₂,?_⟩
  intro m
  obtain ⟨hu,hi⟩ := hj m
  refine ⟨hu.weaken (le_max_left _ _),hi.weaken
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hμ.1.le),?_⟩
  intro n j hnj
  have hn : 1 ≤ n := by rcases hnj with h|h <;> linarith [h.2]
  have hn₀ := zero_lt_one.trans_le hn
  have hk := v.pos s h.profile
  have hμ₁ := hμ.1
  refine (hd m v hx hm hnj).weaken (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
  unfold resolventWeight
  split <;> positivity

theorem smooth_linear_result {α : ℝ} (hα : α ∈ Ioo (1:ℝ) 2) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ), Scales (α-1) R ε ∧ Bump ε φ ∧
      ContDiff ℝ ∞ (b φ) ∧ HasCompactSupport (b φ) ∧
      ∃ μ₀ > 0, ∃ c > 0, ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ μ ∈ Ioo 0 μ₀, ∃ k > 0, ∃ f, SmoothWave ε φ (α-1) k μ f ∧
        (∀ z ∈ I ε, c ≤ (f z).re) ∧ 0 < centerMass φ (α-1) k f ∧
        potential (α-1) k (scalarWave φ f) 0 = (centerMass φ (α-1) k f:ℂ) ∧
        (∀ m, JetBound ε f m (C m) ∧ JetBound ε (imaginary f) m (μ*C m) ∧
          ∀ n j : ℝ, (|j| = 1 ∧ 2 ≤ n) ∨ (2 ≤ |j| ∧ 1 ≤ n) →
            JetInverse ε φ (α-1) (k*j) (n*(k*μ)) m (C m * resolventWeight k μ n j)) ∧
        let g := scalarWave φ f
        let u := scalarFlow k μ g
        ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        SymbolMode (α-1) k 0 μ (b φ) (U (density φ) (α-1)) g (potential (α-1) k g) ∧
        ScalarEvolution (α-1) k 0 (b φ) u ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
        ∀ t z : ℝ, Integrable (scalarRow (α-1) k (b φ) (u t) z) ∧
          HasDerivAt (fun r => u r z) (scalarAction (α-1) k 0 (b φ) (u t) z) t := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hα.1],by linarith [hα.2]⟩
  obtain ⟨R,ε,hε,hs⟩ := scales_exist hq
  obtain ⟨φ,h⟩ := bump_exists hε
  have s := hs ε hε le_rfl
  have hp := h.probability
  obtain ⟨μ₀,hμ₀,c,hc,C,hC,hw⟩ := smooth_tuned_wave s h
  refine ⟨R,ε,φ,s,h,h.b_smooth,h.b_compact s.thin,μ₀,hμ₀,c,hc,C,hC,?_⟩
  intro μ hμ
  obtain ⟨k,v,_,_,f,hf,hl,_,he,hb,hj⟩ := hw μ hμ
  have hG := positive_G hq R (by norm_num : (0:ℝ) < 2)
  have hk := v.pos s h.profile
  obtain ⟨hg,hsu⟩ := h.scalarWave_smooth hf.smooth
  exact ⟨k,hk,f,hf,hl,(mul_pos zero_lt_two (mul_pos hG hc)).trans_le hb.1,he,hj,
    hg,hsu,hf.mode.symbol s h hk,(hf.mode.scalar s h).evolves hk hμ.1,
    hf.mode.classical s h hf.smooth⟩

end GsqgSingular.Band
