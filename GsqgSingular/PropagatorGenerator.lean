module

public import GsqgSingular.PropagatorOperator
public import GsqgSingular.GraphKernelFrozen

@[expose] public section

/-! # The physical graph generator on the vertical Banach space

This realization uses the signed frequency k in the prefactor and |k|
inside the Green block. The multiplication part is by the real-valued
shear U(y)+B y. Norm continuity on the whole parameter plane includes
the degenerate frequency zero.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Horizontal Horizontal.VerticalJet
open GraphKernel (generator)

variable {ε α Q : ℝ} {φ : ℝ → ℝ} {M : ℕ} (w : StripProfile α ε φ)

include w in
theorem shear_regular (M : ℕ) :
    ContDiffOn ℝ M (fun y => (Band.U (Band.density φ) (α-1) y:ℂ)) (domain ε) := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet w.bump M
  apply (block_regular w.lower w.upper 0 hQ.regular hQ.bound hQ.support w.thin).congr
  intro y hy
  exact (GraphKernel.shear_identity w.lower w.upper w.bump
    (fun t ht => w.width_bound hy ht)).symm

def shearJet (M : ℕ) : Jet (domain ε) M :=
  ofContDiffOn _ _ (domain_geometry w.width w.thin).2 _ (w.shear_regular M)

def heightJet (M : ℕ) : Jet (domain ε) M :=
  ofContDiffOn _ M (domain_geometry w.width w.thin).2
    Complex.ofRealCLM Complex.ofRealCLM.contDiff.contDiffOn

def velocity (M : ℕ) (B : ℝ) := w.shearJet M + (B:ℂ) • w.heightJet M

theorem velocity_apply (M : ℕ) (B : ℝ) (y : domain ε) :
    coord _ M 0 (w.velocity M B) y = (↑(Band.U (Band.density φ) (α-1) y + B*y):ℂ) := by
  rw [velocity,shearJet,heightJet,map_add,map_smul,add_apply,
    smul_apply,coord_ofContDiffOn,coord_ofContDiffOn,Fin.val_zero,
    iteratedDerivWithin_zero,iteratedDerivWithin_zero,smul_eq_mul]
  push_cast
  rfl

theorem continuous_velocity (M : ℕ) : Continuous (w.velocity M) :=
  continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

theorem velocity_norm_le (M : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ‖w.velocity M B‖ ≤ (‖w.shearJet M‖ + ‖w.heightJet M‖) * (1+B) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hB]
  nlinarith [norm_nonneg (w.heightJet M),mul_nonneg hB (norm_nonneg (w.shearJet M))]

def generatorCLM (M : ℕ) (k B : ℝ) : Jet (domain ε) M →L[ℂ] Jet (domain ε) M :=
  (Complex.I*k) • (w.kernel M k - prodCLM _ M (w.velocity M B))

theorem generatorCLM_zero (M : ℕ) (B : ℝ) : w.generatorCLM M 0 B = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  simp [generatorCLM,smul_apply]

theorem generatorCLM_apply (k B : ℝ) (u : Jet (domain ε) M) (y : domain ε) :
    coord _ M 0 (w.generatorCLM M k B u) y =
      generator α φ k (value 0 u) y - Complex.I*k*((B*y:ℝ):ℂ)*value 0 u y := by
  have hu : value 0 u y = coord _ M 0 u y := by
    rw [value,Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le M)]
    rfl
  rw [generatorCLM,smul_apply,sub_apply,
    map_smul,map_sub,smul_apply,sub_apply,w.kernel_apply,
    kernelJet_apply,coord_zero_prod,mul_apply,w.velocity_apply,smul_eq_mul]
  rw [generator,GraphKernel.frozen,hu]
  unfold profileProduct signedProfile
  push_cast
  ring

theorem continuous_generatorCLM (M : ℕ) :
    Continuous (fun z : ℝ × ℝ => w.generatorCLM M z.1 z.2) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).smul
    (((w.continuous_kernel M).comp continuous_fst).sub
      ((prodCLM _ M).continuous.comp ((w.continuous_velocity M).comp continuous_snd)))

/-- The real-linear version used by the general ODE and the energy embedding. -/
def graphMatrix (M : ℕ) (z : ℝ × ℝ) :
    Jet (domain ε) M →L[ℝ] Jet (domain ε) M :=
  (w.generatorCLM M z.1 z.2).restrictScalars ℝ

theorem continuous_graphMatrix (M : ℕ) : Continuous (w.graphMatrix M) := by
  exact (ContinuousLinearMap.restrictScalarsL ℂ (Jet (domain ε) M) (Jet (domain ε) M) ℝ ℝ).continuous.comp
    (w.continuous_generatorCLM M)

end GsqgSingular.Propagator.StripProfile
