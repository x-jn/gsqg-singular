module

public import GsqgSingular.PropagatorCut
public import GsqgSingular.PropagatorModulus

@[expose] public section

/-! # Bounded operators for the integral part of the graph equation

The parameter modulus is estimated simultaneously over the unit ball
of jets. It controls the operator norm on the closed graph space.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter Horizontal Horizontal.VerticalJet
open GraphKernel (ProfileJet blockIntegral blockDensity)
open scoped Topology

structure StripProfile (α ε : ℝ) (φ : ℝ → ℝ) : Prop where
  lower : 1 < α
  upper : α < 2
  bump : Band.Bump ε φ
  width : 0 < ε
  thin : ε ≤ 1/10

namespace StripProfile

variable {ε α Q : ℝ} {φ : ℝ → ℝ} {M j : ℕ} (w : StripProfile α ε φ)

include w in
theorem range : α-1 ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr w.lower,by linarith only [w.upper]⟩

include w in
theorem width_bound {y t : ℝ} (hy : y ∈ domain ε) (ht : t ∈ domain ε) : |y-t| ≤ 3 := by
  rcases hy with hy | hy <;> rcases ht with ht | ht <;>
    exact abs_le.mpr ⟨by linarith only [w.thin,hy.1,ht.2],by linarith only [w.thin,hy.2,ht.1]⟩

include w in
theorem row_integrable (k : ℝ) (u : Jet (domain ε) M) {y : ℝ} (hy : y ∈ domain ε) :
    Integrable (blockDensity α k y (profileProduct (signedProfile φ) u)) := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet w.bump M
  have hb := profileProduct_bound hQ w.width w.thin u 0 (Nat.zero_le M)
  rw [iteratedDeriv_zero] at hb
  refine (GraphKernel.source_transform w.lower w.upper k
    (profileProduct_regular hQ w.width w.thin u).1.continuous.measurable hb ?_).1
  intro t ht
  exact w.width_bound hy (by_contra fun h => ht (profileProduct_support hQ u _ h))

def kernelLinear (M : ℕ) (k : ℝ) : Jet (domain ε) M →ₗ[ℂ] Jet (domain ε) M where
  toFun := kernelJet w.lower w.upper w.bump w.width w.thin k
  map_add' u v := by
    obtain ⟨hl,hd⟩ := domain_geometry w.width w.thin
    apply coord_zero_injective _ M hl hd
    apply ContinuousMap.ext
    intro y
    rw [map_add,add_apply,kernelJet_apply,kernelJet_apply,kernelJet_apply]
    unfold blockIntegral
    rw [← integral_add (w.row_integrable k u y.property) (w.row_integrable k v y.property)]
    simp only [blockDensity,profileProduct,value,map_add,rep_add,Pi.add_apply,mul_add]
  map_smul' c u := by
    obtain ⟨hl,hd⟩ := domain_geometry w.width w.thin
    apply coord_zero_injective _ M hl hd
    apply ContinuousMap.ext
    intro y
    rw [map_smul,smul_apply,RingHom.id_apply,kernelJet_apply,kernelJet_apply]
    unfold blockIntegral
    rw [← integral_smul]
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    simp only [blockDensity,profileProduct,value,map_smul,rep_smul,Pi.smul_apply,smul_eq_mul]
    ring

theorem kernelLinear_coord (hp : ProfileJet ε M (signedProfile φ) Q) (k : ℝ)
    (u : Jet (domain ε) M) (i : Fin (M+1)) (y : domain ε) :
    coord _ M i (w.kernelLinear M k u) y =
      green (α-1) |k| 3 (iteratedDeriv i.val (profileProduct (signedProfile φ) u)) y := by
  have hreg := profileProduct_regular hp w.width w.thin u
  have hb := profileProduct_bound hp w.width w.thin u
  have hb₀ := hb 0 (Nat.zero_le M)
  rw [iteratedDeriv_zero] at hb₀
  have he := block_eqOn_green w.lower w.upper k hreg.1.continuous hb₀
    (profileProduct_support hp u) w.thin
  have hg := green_regular w.range |k| (by norm_num : (0:ℝ) ≤ 3) hreg.1 hb
  have hi : i.val ≤ M := Nat.le_of_lt_succ i.isLt
  have hgi : ContDiffAt ℝ i.val
      (green (α-1) |k| 3 (profileProduct (signedProfile φ) u)) y :=
    (hg.1.of_le (Nat.cast_le.mpr hi)).contDiffAt
  change coord _ M i (kernelJet w.lower w.upper w.bump w.width w.thin k u) y = _
  rw [kernelJet,coord_ofContDiffOn,iteratedDerivWithin_congr he y.property,
    iteratedDerivWithin_eq_iteratedDeriv (domain_geometry w.width w.thin).2 hgi y.property,
    hg.2 i.val hi]

private theorem rowBound_le (hQ : 0 ≤ Q) (u : Jet (domain ε) M) (hj : j ≤ M) :
    rowBound Q u j ≤ 2^M * Q * ‖u‖ := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2^M * Q)
  calc
    _ ≤ ∑ i ∈ Finset.range (M+1), ‖component _ M i u‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hj)) (fun _ _ _ => norm_nonneg _)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => ‖component _ M i u‖),norm_eq_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [component_val]

private theorem jet_le {b : ℝ} (hb : 0 ≤ b) (u : Jet (domain ε) M)
    (h : ∀ i : Fin (M+1), ∀ y : domain ε, ‖coord _ M i u y‖ ≤ b) :
    ‖u‖ ≤ ((M:ℝ)+1) * b := by
  rw [norm_eq_sum]
  refine (Finset.sum_le_sum (g := fun _ => b)
    (fun i _ => (ContinuousMap.norm_le _ hb).mpr (h i))).trans_eq ?_
  simp

theorem kernelLinear_bound (hp : ProfileJet ε M (signedProfile φ) Q) (k : ℝ)
    (u : Jet (domain ε) M) :
    ‖w.kernelLinear M k u‖ ≤ ((M:ℝ)+1) * (greenMass (α-1) * (2^M * Q)) * ‖u‖ := by
  have hQ := (hp.profile (Nat.zero_le M)).nonneg
  have hc := greenMass_nonneg w.range
  rw [mul_assoc,mul_assoc]
  refine jet_le (by positivity) _ ?_
  intro i y
  rw [w.kernelLinear_coord hp]
  have hi := Nat.le_of_lt_succ i.isLt
  exact green_bound w.range _ _
    ((profileProduct_regular hp w.width w.thin u).1.continuous_iteratedDeriv i.val
      (Nat.cast_le.mpr hi))
    (fun z => (profileProduct_bound hp w.width w.thin u _ hi z).trans (rowBound_le hQ u hi))

theorem kernelLinear_diff (hp : ProfileJet ε M (signedProfile φ) Q) (k l : ℝ)
    (u : Jet (domain ε) M) :
    ‖w.kernelLinear M k u - w.kernelLinear M l u‖ ≤
      ((M:ℝ)+1) * (6 * greenModulus (α-1) k l * (2^M * Q)) * ‖u‖ := by
  have hQ := (hp.profile (Nat.zero_le M)).nonneg
  have hc := greenModulus_nonneg w.range k l
  rw [mul_assoc,mul_assoc (6 * greenModulus _ _ _)]
  refine jet_le (by positivity) _ ?_
  intro i y
  rw [map_sub,sub_apply,w.kernelLinear_coord hp,w.kernelLinear_coord hp]
  have hi := Nat.le_of_lt_succ i.isLt
  exact green_diff_bound w.range _ _ _
    ((profileProduct_regular hp w.width w.thin u).1.continuous_iteratedDeriv i.val
      (Nat.cast_le.mpr hi))
    (fun z => (profileProduct_bound hp w.width w.thin u _ hi z).trans (rowBound_le hQ u hi))

def kernel (M : ℕ) (k : ℝ) : Jet (domain ε) M →L[ℂ] Jet (domain ε) M :=
  let hp := GraphKernel.signed_profileJet w.bump M
  (w.kernelLinear M k).mkContinuous _ (w.kernelLinear_bound hp.choose_spec k)

theorem kernel_apply (k : ℝ) (u : Jet (domain ε) M) :
    w.kernel M k u = kernelJet w.lower w.upper w.bump w.width w.thin k u := rfl

theorem kernel_diff (hp : ProfileJet ε M (signedProfile φ) Q) (k l : ℝ) :
    ‖w.kernel M k - w.kernel M l‖ ≤
      ((M:ℝ)+1) * (6 * greenModulus (α-1) k l * (2^M * Q)) := by
  have hQ := (hp.profile (Nat.zero_le M)).nonneg
  have hc := greenModulus_nonneg w.range k l
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (w.kernelLinear_diff hp k l)

private theorem clm_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : ℝ → E →L[ℂ] E) (g : ℝ → ℝ → ℝ) (h : ∀ k l, ‖A k-A l‖ ≤ g k l)
    (hg : ∀ l, Tendsto (fun k => g k l) (𝓝 l) (𝓝 0)) : Continuous A := by
  refine continuous_iff_continuousAt.mpr fun l => ?_
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (fun k => norm_nonneg (A k-A l)) (fun k => h k l) (hg l))

theorem continuous_kernel (M : ℕ) : Continuous (w.kernel M) := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet w.bump M
  refine clm_continuous (w.kernel M) (fun k l =>
    ((M:ℝ)+1) * (6 * greenModulus (α-1) k l * (2^M * Q))) (w.kernel_diff hQ) ?_
  intro l
  have ht := (((greenModulus_tendsto w.range l).const_mul 6).mul_const (2^M * Q)).const_mul
    ((M:ℝ)+1)
  simpa only [mul_zero,zero_mul] using ht

end StripProfile
end GsqgSingular.Propagator
