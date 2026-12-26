/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelWaveTail
public import GsqgSingular.BandSmooth
public import GsqgSingular.BandSharp

@[expose] public section

/-!
# Actual growing directions of the nonlinear graph on the upper branch

For every exponent in the open range the mode is selected together
with its smooth representative. At amplitude r ≤ δ μ the velocity of
the graph has the sign of its growing linearization on the positive
strip at zero phase. This is an instantaneous assertion about the
graph field of the full plane kernel on a horizontally periodic input.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace GsqgSingular.GraphKernel
open Horizontal.VerticalJet

variable {α ε R : ℝ} {φ : ℝ → ℝ}

/-- All constants, including the allowable amplitude divided by μ,
are fixed before prescribing μ or selecting the wave. -/
def Selected (α ε : ℝ) (φ : ℝ → ℝ) : Prop :=
  let k₀ := Band.kc (Band.density φ) (α-1) 0
  ∃ hp : IsProbabilityMeasure (Band.density φ), 0 < k₀ ∧ ∃ a B c μ₀ A C δ ζ : ℝ, ∃ D : ℕ → ℝ,
    0 < a ∧ 0 < B ∧ 0 < c ∧ 0 < μ₀ ∧ 0 < A ∧ 0 < C ∧ 0 < δ ∧ 0 < ζ ∧
    A * waveCost k₀ D 1 ≤ 1/32 ∧
    ∀ μ ∈ Ioo 0 μ₀, ∃ σ ∈ Ioo (3/4*k₀) k₀,
      @Band.tauSq (Band.density φ) hp (α-1) σ 0 = μ^2 ∧
      |σ - (k₀ - μ^2/a)| ≤ B*μ^4 ∧
      ∃ g : ℝ → ℂ, Band.SmoothWave ε φ (α-1) σ μ g ∧
        (∀ m, Band.JetBound ε g m (D m)) ∧ (∀ y ∈ Band.I ε, c ≤ (g y).re) ∧
        ContDiff ℝ ∞ (firstWave g) ∧
        (∀ x : ℝ, ∀ y ∈ domain ε, firstWave g (-x,-y) = -firstWave g (x,y)) ∧
        Variation α ε σ μ A C φ g ∧
        ∀ r ∈ Ioc 0 (δ*μ), r ≤ A ∧
          (∀ y ∈ domain ε,
            Function.Periodic (fun X => firstVelocity α σ φ g r (X,y)) (2*Real.pi/σ)) ∧
          ∀ y ∈ Band.I ε, firstVelocity α σ φ g r (0,y) ≤ -(ζ*μ*r)

theorem selected_branch (s : Band.Scales (α-1) R ε) (h : Band.Bump ε φ) :
    Selected α ε φ := by
  have ha : 1 < α := by linarith [s.exponent.1]
  have hb : α < 2 := by linarith [s.exponent.2]
  have hp := h.probability
  let k₀ := Band.kc (Band.density φ) (α-1) 0
  have hk : 0 < k₀ := Band.kc_pos s h.profile le_rfl (Band.Bstar_pos s h.profile)
  obtain ⟨μ₀,a,B,hμ₀,ha',hB,_,hw⟩ := Band.selected_quartic s h.profile
  obtain ⟨c,hc,D,hd⟩ := Band.smooth_high_wave s h
  obtain ⟨A,C,hA,hC,hradius,hv⟩ := uniform_variation ha hb h s.pos s.thin hk.le (D 1)
  let ζ := c*(3/4*k₀)
  have hζ : 0 < ζ := by unfold ζ; positivity
  let δ := min (A/μ₀) (ζ/C)
  have hδ : 0 < δ := lt_min (div_pos hA hμ₀) (div_pos hζ hC)
  refine ⟨hp,hk,a,B,c,μ₀,A,C,δ,ζ,D,ha',hB,hc,hμ₀,hA,hC,hδ,hζ,hradius,?_⟩
  intro μ hμ
  obtain ⟨σ,hσ,ht,_,he,_⟩ := hw μ hμ
  have hσ₀ : 0 < σ := (show 0 < 3/4*k₀ by positivity).trans hσ.1
  obtain ⟨g,hg,hg',hj⟩ := hd σ μ hσ.1.le hμ.1 ht
  have hu := hv σ ⟨hσ₀.le,hσ.2.le⟩ μ g hg (hj 1)
  refine ⟨σ,hσ,ht,he,g,hg,hj,hg',firstWave_smooth hg.smooth,
    fun x y hy => firstWave_odd x y (hg.symmetry y hy),hu,?_⟩
  intro r hr
  have hrA : r ≤ A := hr.2.trans ((mul_le_mul_of_nonneg_left hμ.2.le hδ.le).trans
    ((le_div_iff₀ hμ₀).mp (min_le_left _ _)))
  have hb' : C*r ≤ ζ*μ := by
    calc
      C*r ≤ C*(δ*μ) := mul_le_mul_of_nonneg_left hr.2 hC.le
      _ = δ*C*μ := by ring
      _ ≤ ζ*μ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).mp (min_le_right _ _)) hμ.1.le
  have hz : ζ*μ ≤ c*σ*μ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hσ.1.le hc.le) hμ.1.le
  refine ⟨hrA,fun y hy => hu.periodic (mul_div_cancel₀ _ hσ₀.ne')
    ((abs_of_pos hr.1).trans_le hrA) hy,?_⟩
  intro y hy
  exact (hu.negative hσ₀.le hμ.1.le hr.1.le hrA (hb'.trans hz) hy (hg' y hy)).trans
    (neg_le_neg (mul_le_mul_of_nonneg_right hz hr.1.le))

/-- In particular, the hypotheses on a smooth growing mode can all be
satisfied simultaneously for every exponent under consideration. -/
theorem selected_exists (ha : 1 < α) (hb : α < 2) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ), Band.Scales (α-1) R ε ∧ Band.Bump ε φ ∧ Selected α ε φ := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨R,ε,hε,hs⟩ := Band.scales_exist hq
  obtain ⟨φ,hφ⟩ := Band.bump_exists hε
  exact ⟨R,ε,φ,hs ε hε le_rfl,hφ,selected_branch (hs ε hε le_rfl) hφ⟩

end GsqgSingular.GraphKernel
