/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileScales
public import GsqgSingular.GraphLevelResponse
public import GsqgSingular.GraphKernelLinear

@[expose] public section

/-!
# First-strip period and response data

The vertical profile and its multiplier constants are chosen before
the integer period. The nonlinear response then uses exactly this
kernel data on every allowed first lattice.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter GraphLevel GraphLevel.ErrorMode FirstScale Horizontal
open scoped Real Topology

variable {α e R δ P L b f : ℝ} {N : ℕ} {φ : ℝ → ℝ}

/-- Kernel data shared by all scales, with no frequency cutoff. -/
def plane (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (h : Band.Bump e φ) : KernelData e 5 :=
  ⟨α,GraphKernel.greenConstant α,(GraphKernel.signed_profileJet h 5).choose,
    fun _ => 1,fun y => (signedDensity φ y:ℂ),ha,hu,
    (GraphKernel.greenConstant_pos ha hu).le,s.pos,s.thin,by decide,measurable_const,
    fun _ => by simp,(GraphKernel.signed_profileJet h 5).choose_spec⟩

def onTorus (s : Band.Scales (α-1) R e) (h : Band.Bump e φ)
    (H : Period α P δ) : Family e 5 := ⟨plane H.ha H.hb s h,P,δ,H⟩

def width (α L f : ℝ) := f / (waveCount α L:ℝ)

def height (α L f : ℝ) := 2*π*(waveCount α L:ℝ)/f

theorem period_identity (α L : ℝ) (hf : 0 < f) :
    f * height α L f = 2*π*waveCount α L := by
  rw [height,mul_div_cancel₀ _ hf.ne']

theorem torus_limit (ha : 1 < α) (hu : α < 2) (hi : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ f : ℝ, 0 < f → f ≤ hi →
      let L := Scales.L b 0
      0 < waveCount α L ∧ width α L f ≤ 1 ∧
      Period α (height α L f) (width α L f) := by
  filter_upwards [scale_limit ha hu hi (ge_mem_nhds
    (show (0:ℝ) < 1/64 by norm_num))] with b hs
  intro f hf hf' L
  obtain ⟨hN,hδ,hd,ht⟩ := hs f hf hf'
  have he := period_eq hN (period_identity α L hf) rfl
  refine ⟨hN,hd,ha,hu,hδ,?_,he⟩
  apply lt_of_mul_lt_mul_left _ hδ.le
  rw [he]
  change width α L f ≤ 1/64 at ht
  change width α L f * 64 < _
  linarith [Real.pi_gt_three]

theorem response (s : Band.Scales (α-1) R e) (h : Band.Bump e φ)
    (H : Period α P δ) {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] (hN : 0 < N) (W : Weights X) (hw : ∀ t, W.w t ≤ 1) :
    Nonempty ((onTorus s h H).TorusResponse W (Mixed.first N hN)) :=
  (onTorus s h H).response_exists W (first_sum N hN) hw

end GsqgSingular.FirstProfile
