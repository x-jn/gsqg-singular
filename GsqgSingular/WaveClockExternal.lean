/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelScale

@[expose] public section

/-!
# The exterior stream in first-strip coordinates

For smooth exterior data, the cell formula in Section st:periodic
is the pullback of the Fourier potential with factor δ⁻². The normalizing
amplitude cancels. Integrability on the reflected cell is proved first
and does not require support away from the observation point.
-/

noncomputable section
namespace GsqgSingular.FirstScale

open Set MeasureTheory GsqgSingular.GraphLevel
open scoped Real ContDiff

variable {P α δ : ℝ} {G θ : Field}

/-- External stream in graph variables. -/
def exteriorStream (α δ : ℝ) (θ : Field) : Field :=
  fun z => (δ^2)⁻¹ * Synthesis.potential α θ (δ • z)

theorem exterior_physical (α : ℝ) (hδ : 0 < δ) (θ : Field) :
    Synthesis.potential α θ = physical (δ^2) δ (exteriorStream α δ θ) := by
  funext z
  rw [physical,exteriorStream,smul_inv_smul₀ hδ.ne',mul_inv_cancel_left₀ (by positivity)]

theorem exterior_smooth (ha : α ≤ 2) (hθ : SmoothPeriodic θ) (δ : ℝ) :
    ContDiff ℝ ∞ (exteriorStream α δ θ) :=
  contDiff_const.mul ((Synthesis.potential_regular ha hθ).1.comp (contDiff_id.const_smul δ))

theorem exterior_vertical (ha : α ≤ 2) (hθ : SmoothPeriodic θ) (hs : δ * P = 2*π)
    (r : ℝ) : Function.Periodic (fun v => exteriorStream α δ θ (r,v)) P := by
  intro v
  have he : δ • (r,v+P) = δ • (r,v) + lattice (0,1) := by
    ext <;> simp [lattice,mul_add,hs]
  simp only [exteriorStream,he]
  exact congrArg ((δ^2)⁻¹ * ·) ((Synthesis.potential_regular ha hθ).2 _ _)

theorem cell_integrable (hG : TorusKernel α G) (a : ℝ) (hδ : 0 < δ)
    {w : Field} (hw : Continuous w) (P : ℝ) (z : Point) :
    IntegrableOn (cellIntegrand (scaledKernel a δ G) w z) (periodCell P) := by
  let φ := verticalReflection z.2
  let K := Function.uncurry (scaledKernel a δ G)
  have hp : IsCompact (periodCell P) := isCompact_Icc.prod isCompact_Icc
  have hc : Continuous φ := continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have hs := hp.image hc
  have hi : IntegrableOn K (φ '' periodCell P) :=
    (hG.scaled_locally a hδ).integrableOn_isCompact hs
  have hr := (verticalReflection_preserves z.2).integrable_comp_of_integrable
    (hi.integrable_indicator hs.measurableSet)
  have hk : IntegrableOn (K ∘ φ) (periodCell P) := by
    refine hr.integrableOn.congr_fun ?_ (measurable_periodCell P)
    intro q hq
    exact indicator_of_mem (mem_image_of_mem φ hq) K
  have hu : Continuous (fun q : Point => w (z.1-q.1,q.2)) :=
    hw.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  exact hk.mul_continuousOn hu.continuousOn hp

/-- This is δ⁻ᵅ Gᵖᵉʳ ∗ θ(δ·) for a = δᵅ. -/
theorem exterior_cell (hG : TorusKernel α G) (hP : 0 < P)
    (hδ : 0 < δ) (hs : δ * P = 2*π) (hθ : SmoothPeriodic θ)
    {a : ℝ} (ha : a ≠ 0) (z : Point) :
    let w : Field := fun q => θ (δ • q)
    let K := scaledKernel a δ G
    IntegrableOn (cellIntegrand K w z) (periodCell P) ∧
      exteriorStream α δ θ z = a⁻¹ * cellPotential P K w z := by
  intro w K
  have hw : Continuous w := hθ.1.continuous.comp (continuous_id.const_smul δ)
  refine ⟨cell_integrable hG a hδ hw P z,?_⟩
  have hper (x : ℝ) : Function.Periodic (fun y => w (x,y)) P := by
    intro y
    have he : δ • (x,y+P) = δ • (x,y) + lattice (0,1) := by
      ext <;> simp [lattice,mul_add,hs]
    simp only [w,he]
    exact hθ.2 _ _
  have he : physical 1 δ w = θ := by
    funext x
    simp only [physical,w,smul_inv_smul₀ hδ.ne',one_mul]
  have hf : SmoothPeriodic (physical 1 δ w) := he.symm ▸ hθ
  have hv := hG.physical_potential hδ hP hs hper hw hf (δ • z)
    (cell_integrable hG 1 hδ hw P _)
  rw [he,inv_smul_smul₀ hδ.ne'] at hv
  have hk : cellPotential P K w z = a * cellPotential P (scaledKernel 1 δ G) w z := by
    unfold cellPotential
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (measurable_periodCell P)
    intro q _
    simp only [cellIntegrand,K,scaledKernel,one_mul,mul_assoc]
  rw [exteriorStream,hv,hk,inv_mul_cancel_left₀ (by positivity),inv_mul_cancel_left₀ ha]

end GsqgSingular.FirstScale
