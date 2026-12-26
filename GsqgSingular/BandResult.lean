/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandCenter
public import GsqgSingular.BandHigh
public import GsqgSingular.BandJordan
public import GsqgSingular.BandNormalization
public import GsqgSingular.BandSymbol
public import GsqgSingular.BandSharp
public import GsqgSingular.BandSigma

@[expose] public section

/-!
# Selected wave of a smooth frozen strip for 1 < α < 2

The strip sits on the line in the vertical coordinate. Its frequency
is a positive real number. Growth here concerns the linearization at
a straight strip. No nonlinear or finite-time conclusion is implicit.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace ContDiff
namespace GsqgSingular.Band

theorem smooth_selected_growth {α : ℝ} (hα : α ∈ Ioo (1:ℝ) 2) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ), Scales (α-1) R ε ∧ Bump ε φ ∧
      IsProbabilityMeasure (density φ) ∧ Profile ε (density φ) ∧
      ContDiff ℝ ∞ (b φ) ∧ HasCompactSupport (b φ) ∧ Function.Even (b φ) ∧
      (∀ z, HasDerivAt (b φ) (-(Real.sign z) * (evenBump φ z) ^ 2) z) ∧
      (∀ z : ℝ, |z| ≤ 1 - ε → b φ z = 1) ∧
      0 < beta (density φ) (α-1) ∧
      HasDerivAt (U (density φ) (α-1)) (beta (density φ) (α-1)) 0 ∧
      0 < Bstar (density φ) (α-1) ∧
      let k₀ := kc (density φ) (α-1) 0
      0 < k₀ ∧ ∃ μ₀ a C : ℝ, 0 < μ₀ ∧ 0 < a ∧ 0 < C ∧
      ∀ μ ∈ Ioo 0 μ₀, ∃ k ∈ Ioo (3/4*k₀) k₀,
        |k - (k₀ - μ ^ 2 / a)| ≤ C * μ ^ 4 ∧
        (∀ h ∈ Icc (3/4*k₀) k₀, ∀ u v : Space (density φ), u ≠ 0 →
          Mode (density φ) (α-1) h 0 μ u v → h = k) ∧
        ∃ x y : Space (density φ), x ≠ 0 ∧
          DirectMode (density φ) (α-1) k 0 μ x y ∧
          GraphMode (density φ) (α-1) k 0 μ (parity x y) ∧
          ScalarMode (α-1) k 0 μ (b φ) (scalarWave φ (parity x y)) ∧
          SymbolMode (α-1) k 0 μ (b φ) (U (density φ) (α-1))
            (scalarWave φ (parity x y)) (potential (α-1) k (scalarWave φ (parity x y))) ∧
          ScalarEvolution (α-1) k 0 (b φ) (scalarFlow k μ (scalarWave φ (parity x y))) ∧
          Frozen (density φ) (α-1) k 0 (exponential k μ x) (exponential k μ y) ∧
          Tendsto (fun t => ‖exponential k μ x t‖) atTop atTop := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  obtain ⟨R,ε,hε,hs⟩ := scales_exist hq
  obtain ⟨φ,hφ⟩ := bump_exists hε
  have s := hs ε hε le_rfl
  have hp := hφ.probability
  have p := hφ.profile
  have hB := Bstar_pos s p
  have hk₀ := kc_pos s p le_rfl hB
  obtain ⟨μ₀,a,C,hμ₀,ha,hC,_,hw⟩ := selected_quartic s p
  refine ⟨R,ε,φ,s,hφ,hp,p,hφ.b_smooth,hφ.b_compact s.thin,b_even φ,hφ.b_sign s.thin,
    fun _ => hφ.plateau s.thin,beta_pos s p,(beta_integral s p).2,hB,hk₀,μ₀,a,C,hμ₀,ha,hC,?_⟩
  intro μ hμ
  obtain ⟨k,hk,_,hu,hq',x,y,hx,hm,he⟩ := hw μ hμ
  have h₀ : 0 < 3/4 * kc (density φ) (α-1) 0 := by positivity
  refine ⟨k,hk,hq',?_,x,y,hx,hm.direct s p,hm.graph s p hx,hm.scalar s hφ hx,
    (hm.graph s p hx).symbol s hφ (h₀.trans hk.1),
    (hm.scalar s hφ hx).evolves (h₀.trans hk.1) hμ.1,he,
    exponential_unbounded (h₀.trans hk.1) hμ.1 hx⟩
  intro h hh u v huv hmu
  exact hu h hh ((tauSq_mode_iff s p (h₀.trans_le hh.1) le_rfl hμ.1).mpr ⟨u,v,huv,hmu⟩)

/-- A nontrivial Eulerian mode and its evolution on the full vertical
line for every frequency and shear in the open instability band. -/
theorem smooth_scalar_growth {α : ℝ} (hα : α ∈ Ioo (1:ℝ) 2) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ), Scales (α-1) R ε ∧ Bump ε φ ∧
      ContDiff ℝ ∞ (b φ) ∧ HasCompactSupport (b φ) ∧ Function.Even (b φ) ∧
      (∀ z : ℝ, |z| ≤ 1 - ε → b φ z = 1) ∧
      0 < Bstar (density φ) (α-1) ∧
      ∀ B ∈ Ico 0 (Bstar (density φ) (α-1)),
        0 < kc (density φ) (α-1) B ∧
        ∀ k ∈ Ioo 0 (kc (density φ) (α-1) B),
          ∃ (a : ℝ) (g : ℝ → ℂ), 0 < a ∧
            ScalarMode (α-1) k B a (b φ) g ∧
            SymbolMode (α-1) k B a (b φ) (U (density φ) (α-1)) g (potential (α-1) k g) ∧
            ScalarEvolution (α-1) k B (b φ) (scalarFlow k a g) := by
  obtain ⟨R,ε,φ,s,hφ,hp,p,hd,hc,he,_,h₀,_,_,hB,_⟩ := smooth_selected_growth hα
  refine ⟨R,ε,φ,s,hφ,hd,hc,he,h₀,hB,fun B hb => ⟨kc_pos s p hb.1 hb.2,?_⟩⟩
  intro k hk
  obtain ⟨a,x,y,ha,hx,hm⟩ := (mode_exists_iff s p hk.1 hb.1).mpr hk.2
  have hs := hm.scalar s hφ hx
  exact ⟨a,_,ha,hs,(hm.graph s p hx).symbol s hφ hk.1,hs.evolves hk.1 ha⟩

end GsqgSingular.Band
