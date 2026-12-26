/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalField
public import GsqgSingular.CarrierPrincipalMatch

@[expose] public section

/-!
# The initial primitive of a nonzero principal motion is nonzero

Two real horizontal evaluations recover both components of the complex
jet. This argument avoids any use of a representative at a distinguished
height of a Hilbert class.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.LateProfile.Initial
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator
open GraphLevel GraphLevel.ErrorMode

open Hyperplane LateGraph
open GsqgSingular.LateProfile.Lattice (Realizes)
open Band (Scales density)
open Carrier.Principal (primitive ell ell_realizes)

variable {α ε R a E L r₀ : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    {w : StripProfile α ε φ}

theorem phase_pair {z : ℂ} (h : ∀ x : ℝ, 2 * (GraphKernel.phase x * z).re = 0) : z = 0 := by
  have hz : GraphKernel.phase 0 = 1 := by simp [GraphKernel.phase]
  have hm : GraphKernel.phase (-Real.pi/2) = -Complex.I := by
    rw [GraphKernel.phase]
    push_cast
    exact Complex.exp_neg_pi_div_two_mul_I
  have h₁ := h 0
  have h₂ := h (-Real.pi/2)
  rw [hz,one_mul] at h₁
  rw [hm,Complex.mul_re] at h₂
  norm_num at h₂
  apply Complex.ext
  · rw [Complex.zero_re]
    linarith only [h₁]
  rw [Complex.zero_im]
  linarith only [h₂]

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {t : T}
    {u : C(T,Jet (domain ε) M)} {f : Field}

theorem signal (h : Realizes (primitive G K W w.width w.thin u) t f)
    (hu : w.embed M (u t) ≠ 0) : ∃ z : Point, z.2 ∈ domain ε ∧ f z ≠ 0 := by
  by_contra! hn
  let v := (-Complex.I) • u
  have he := ell_realizes w.width w.thin G K W v t
  have hv : w.embed M (v t) = 0 := by
    apply Lp.ext
    filter_upwards [w.embed_ae (v t),w.ae_domain,Lp.coeFn_zero ℂ 2 (Band.both (density φ))]
      with y hy hd hz
    rw [hy,hz]
    apply phase_pair
    intro x
    exact (he (x,y) hd).symm.trans ((h (x,y) hd).trans (hn (x,y) hd))
  have hne : (-Complex.I) • w.embed M (u t) ≠ 0 :=
    smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu
  apply hne
  rw [← map_smul]
  exact hv

variable [IsProbabilityMeasure (density φ)] {σ : Scales (α-1) R ε}
    {D : Motion L E}
    {X : ℝ → FullGraph (density φ)}
    {P : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
    {g : FullGraph (density φ)}

theorem principal_initial_ne
    (hx : D.schedule.GraphPrincipal σ w.bump.profile zero_le_one P Y g r₀ X)
    (hr : r₀ ≠ 0) (hg : g ≠ 0) : X D.s ≠ 0 := by
  have hA := D.schedule.graphField_continuousOn σ w.bump.profile zero_le_one
  have hs := left_mem_Icc.mpr D.negative.le
  have hu := (D.schedule.graphSolution_iff σ w.bump.profile 1).mp hx.solution
  have hz : D.schedule.graphForcing 1 (0 : ℝ → FullGraph (density φ)) = 0 := by
    funext r
    simp only [Schedule.graphForcing,Pi.zero_apply,smul_zero]
  rw [hz] at hu
  have he := solves_unique hA intervalIntegrable_const hs hu (flow_solves hA hs (X D.s))
    (right_mem_Icc.mpr D.negative.le)
  intro h
  have h₀ : X 0 = 0 := he.trans (by rw [h,map_zero])
  have hT := hx.terminal
  rw [h₀,map_zero] at hT
  exact smul_ne_zero hr hg hT.symm

end GsqgSingular.LateProfile.Initial
