/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandComparison
public import GsqgSingular.MonotoneBandIsolated
public import GsqgSingular.MonotoneBandMaximum
public import GsqgSingular.MonotoneBandPointContinuous
public import GsqgSingular.MonotoneBandWindow
public import GsqgSingular.BandSymbol
public import GsqgSingular.BandTwin

@[expose] public section

/-!
# A common smooth profile and maximal frozen growth

Fix any lower exponent strictly above one. One smooth strip works for
all exponents up to two, with a common positive lower bound on its
critical frequency. Its fastest growing positive real mode at zero
shear is attained, with rate comparable to 2 − α. This statement
concerns the linearized strip on the vertical line.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped ContDiff
namespace GsqgSingular.Band

theorem smooth_maximal_growth_uniform {α₀ : ℝ} (hα₀ : α₀ ∈ Ioo (1:ℝ) 2) :
    ∃ (R ε δ c C : ℝ) (φ : ℝ → ℝ), 0 < ε ∧ 0 < δ ∧ 0 < c ∧ 0 < C ∧
      Bump ε φ ∧ IsProbabilityMeasure (density φ) ∧ Profile ε (density φ) ∧
      ContDiff ℝ ∞ (b φ) ∧ HasCompactSupport (b φ) ∧ Function.Even (b φ) ∧
      ∀ α ∈ Ico α₀ 2, Scales (α-1) R ε ∧ δ < kc (density φ) (α-1) 0 ∧
      ∃ k ∈ Ioo 0 (kc (density φ) (α-1) 0), ∃ a > 0,
        k*a ∈ Icc (c*(2-α)) (C*(2-α)) ∧
        (∀ h > 0, ∀ r > 0, ∀ u v : Space (density φ), u ≠ 0 →
          Mode (density φ) (α-1) h 0 r u v → h*r ≤ k*a) ∧
        ∃ x y : Space (density φ), x ≠ 0 ∧ Mode (density φ) (α-1) k 0 a x y ∧
          ScalarMode (α-1) k 0 a (b φ) (scalarWave φ (parity x y)) ∧
          SymbolMode (α-1) k 0 a (b φ) (U (density φ) (α-1))
            (scalarWave φ (parity x y)) (potential (α-1) k (scalarWave φ (parity x y))) ∧
          ScalarEvolution (α-1) k 0 (b φ) (scalarFlow k a (scalarWave φ (parity x y))) ∧
          Frozen (density φ) (α-1) k 0 (exponential k a x) (exponential k a y) ∧
          Tendsto (fun t => ‖exponential k a x t‖) atTop atTop := by
  have hq₀ : α₀-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hα₀.1],by linarith [hα₀.2]⟩
  obtain ⟨R,ε,δ,c,C,hε,hδ,hc,hC,hw⟩ := sigma_uniform_maximum hq₀
  obtain ⟨φ,hφ⟩ := bump_exists hε
  have hp := hφ.probability
  have hs := (hw _ ⟨le_rfl,hq₀.2⟩ ε ⟨hε,le_rfl⟩).1
  refine ⟨R,ε,δ,c,C,φ,hε,hδ,hc,hC,hφ,hp,hφ.profile,hφ.b_smooth,hφ.b_compact hs.thin,
    b_even φ,?_⟩
  intro α hα
  have hq : α-1 ∈ Ico (α₀-1) 1 := ⟨by linarith [hα.1],by linarith [hα.2]⟩
  obtain ⟨s,h⟩ := hw _ hq ε ⟨hε,le_rfl⟩
  obtain ⟨hd,hl,k,hk,hu,hm⟩ := h _ hφ.profile
  rw [show 1-(α-1) = 2-α by ring] at hl hu
  let a := √(tauSq (density φ) (α-1) k 0)
  have ht := (tauSq_band s hφ.profile hk.1 le_rfl hk.2).1
  have ha : 0 < a := sqrt_pos.mpr ht
  obtain ⟨x,y,hx,hxy⟩ := (tauSq_mode_iff s hφ.profile hk.1 le_rfl ha).mp
    (sq_sqrt ht.le).symm
  have hscalar := hxy.scalar s hφ hx
  refine ⟨s,hd,k,hk,a,ha,⟨hl.trans (hm δ hδ.le),hu⟩,?_,x,y,hx,hxy,hscalar,
    (hxy.graph s hφ.profile hx).symbol s hφ hk.1,hscalar.evolves hk.1 ha,
    hxy.evolves s hφ.profile,exponential_unbounded hk.1 ha hx⟩
  intro f hf r hr u v hn hr'
  have he := (tauSq_mode_iff s hφ.profile hf le_rfl hr).mpr ⟨u,v,hn,hr'⟩
  have hi := hm f hf.le
  rw [sigma,he,sqrt_sq hr.le] at hi
  exact hi

end GsqgSingular.Band
