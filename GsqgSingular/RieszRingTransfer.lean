/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRingInclusion
public import GsqgSingular.RieszGraphTransfer

@[expose] public section

/-!
# The scalar and graph shifts have the same obstruction to invertibility

The diagonal is inverted on the ambient vertical space. Its inverse
preserves the image of multiplication by the signed strip density.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open Band (Scales Bump density both)
open GraphLevel (signedDensity)
open Hyperplane (FullGraph)

variable {α L δ k R ε : ℝ} {φ : ℝ → ℝ} {n : ℤ}
  {S : RingSpace L →L[ℂ] RingSpace L}
  {J : FullGraph (density φ) →ₗ[ℂ] RingSpace L} {z : ℂ}

def scalarDiagonal (φ : ℝ → ℝ) (α L k : ℝ) (z : ℂ) (t : ℝ) :=
  z + Complex.I * (k:ℂ) * shear φ α L t

theorem scalarDiagonal_ne (hz : z.re ≠ 0) (φ : ℝ → ℝ) (α L k t : ℝ) :
    scalarDiagonal φ α L k z t ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp [scalarDiagonal,Complex.mul_re,Complex.mul_im] at he
  exact hz he

theorem scalarDiagonal_inverse (ha : 1 < α) (hu : α < 2)
    (hL : 10 < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Bump ε φ)
    (hz : z.re ≠ 0) (k : ℝ) :
    Continuous (fun t => (scalarDiagonal φ α L k z t)⁻¹) ∧
      ∀ t, ‖(scalarDiagonal φ α L k z t)⁻¹‖ ≤ |z.re|⁻¹ := by
  have hc := (shear_smooth ha hu hL hδ hper he p).continuous
  refine ⟨(continuous_const.add (continuous_const.mul
    (Complex.continuous_ofReal.comp hc))).inv₀ (scalarDiagonal_ne hz _ _ _ _),fun t => ?_⟩
  have h := Complex.abs_re_le_norm (scalarDiagonal φ α L k z t)
  rw [show (scalarDiagonal φ α L k z t).re = z.re by
    simp [scalarDiagonal,Complex.mul_re,Complex.mul_im]] at h
  rw [norm_inv]
  exact inv_anti₀ (abs_pos.mpr hz) h

theorem Inclusion.mul (h : Inclusion φ L J) (he : ε ≤ 1/10) (p : Bump ε φ)
    {b : ℝ → ℂ} (hb : Continuous b) {M : ℝ} (hM : ∀ x, ‖b x‖ ≤ M)
    (f : FullGraph (density φ)) :
    ∃ y, (J y : ℝ → ℂ) =ᵐ[ringMeasure L] fun t => b t * J f t := by
  have hf : MemLp (fun x => b x * f x) 2 (both (density φ)) :=
    (Lp.memLp f).of_le_mul (hb.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
      (c:=M) (Eventually.of_forall fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  let g := hf.toLp _
  have hg : (g : ℝ → ℂ) =ᵐ[both (density φ)] fun t => b t * f t := hf.coeFn_toLp
  refine ⟨g,?_⟩
  filter_upwards [h g,h f,graph_ring_ae he p L hg] with t h₁ h₂ h₃
  rw [h₁,h₂,graphProduct,graphProduct]
  by_cases ht : signedDensity φ t = 0
  · simp [ht]
  rw [h₃ ht,mul_left_comm]

theorem ScalarRepresentation.shift (h : ScalarRepresentation φ α L k S)
    (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (he : ε ≤ 1/10) (p : Bump ε φ)
    (hk : 0 < k) (hj : Inclusion φ L J) (z : ℂ) (f : RingSpace L) :
    ∃ x, (spectralShift S z f : ℝ → ℂ) =ᵐ[ringMeasure L]
      fun t => scalarDiagonal φ α L k z t * f t - J x t := by
  have hi := (profileMode_L2 ha hu (by linarith : 0 < L) hk (Lp.memLp f)).1
  obtain ⟨x,hx⟩ := hj.image hL he p (hi.const_mul (Complex.I * k))
  refine ⟨x,?_⟩
  rw [spectralShift_apply]
  filter_upwards [hx,h f,Lp.coeFn_smul z f,Lp.coeFn_sub (z • f) (S f)]
    with t h₁ h₂ h₃ h₄
  rw [h₄,Pi.sub_apply,h₃,Pi.smul_apply,smul_eq_mul,h₁,h₂,graphProduct,scalarDiagonal]
  ring

theorem ScalarRepresentation.quotient (h : ScalarRepresentation φ α L k S)
    (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ) (hper : δ*L = 2*π)
    (he : ε ≤ 1/10) (p : Bump ε φ) (hk : 0 < k)
    (hj : Inclusion φ L J) (hz : z.re ≠ 0) :
    (∀ f, ∃ g y, spectralShift S z g = f + J y) ∧
    (∀ g y, spectralShift S z g = J y → ∃ x, g = J x) := by
  obtain ⟨hc,hb⟩ := scalarDiagonal_inverse ha hu hL hδ hper he p hz k
  obtain ⟨T,hT⟩ := ring_mul_exists hc L
  constructor
  · intro f
    obtain ⟨x,hx⟩ := h.shift ha hu hL he p hk hj z (T f)
    refine ⟨T f,-x,?_⟩
    rw [map_neg,← sub_eq_add_neg]
    apply Lp.ext
    filter_upwards [hT f,hx,Lp.coeFn_sub f (J x)] with t h₁ h₂ h₃
    rw [h₂,h₁,h₃,Pi.sub_apply,mul_inv_cancel_left₀ (scalarDiagonal_ne hz _ _ _ _ _)]
  intro g y hg
  obtain ⟨x,hx⟩ := h.shift ha hu hL he p hk hj z g
  obtain ⟨w,hw⟩ := hj.mul he p hc hb (y+x)
  rw [hg] at hx
  refine ⟨w,?_⟩
  apply Lp.ext
  rw [map_add] at hw
  filter_upwards [hx,hw,Lp.coeFn_add (J y) (J x)] with t h₁ h₂ h₃
  rw [h₂,h₃,Pi.add_apply,h₁,sub_add_cancel,inv_mul_cancel_left₀ (scalarDiagonal_ne hz _ _ _ _ _)]

theorem ScalarRepresentation.intertwine (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hk : 0 < δ*n)
    (hj : Inclusion φ L J) (H : Operators (density φ) α L (δ*n))
    (h : ScalarRepresentation φ α L (δ*n) S) (f : FullGraph (density φ)) :
    S (J f) = J (H.complex s p.profile f) := by
  have hh : ∀ᵐ t ∂both (density φ),
      (H.complex s p.profile f) t = graphAction (density φ) α L (δ*n) f t :=
    (H.full_ae ha hu s p hL hδ hper hk f).mono (fun _ ht => ht.2)
  apply Lp.ext
  filter_upwards [h (J f),hj f,hj (H.complex s p.profile f),graph_ring_ae s.thin p L hh]
    with t h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,graphProduct,graphProduct]
  by_cases ht : signedDensity φ t = 0
  · simp [ht]
  have hid : profileMode α L (δ*n) (J f) t =
      ∫ y, foldedRow α L (δ*n) f t y ∂both (density φ) :=
    (profileMode_congr (hj f) _ _ t).trans
      (graphPotential_row (by linarith [two_le_pi]) s.thin p _ _ f t)
  rw [h₄ ht,hid,graphAction,shear]
  ring

theorem ScalarRepresentation.transfer (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hk : 0 < δ*n)
    (hj : Inclusion φ L J) (H : Operators (density φ) α L (δ*n))
    (h : ScalarRepresentation φ α L (δ*n) S) (hz : z.re ≠ 0) :
    Transfer J (H.complex s p.profile) S z := by
  have hL' : 10 < L := by linarith [two_le_pi]
  obtain ⟨h₁,h₂⟩ := h.quotient ha hu hL' hδ hper s.thin p hk hj hz
  exact ⟨hj.injective hL' s.thin p,h.intertwine ha hu s p hL hδ hper hk hj H,h₁,h₂⟩

end GsqgSingular.Riesz
