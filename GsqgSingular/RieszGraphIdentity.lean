/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszScalarLift

@[expose] public section

/-!
# From the periodic L² mode to the pointwise graph equation

Continuity of the angular potential and its vertical velocity promotes
the two real components of the almost everywhere relation. All
statements are about the actual paired strips.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped ContDiff Topology ComplexConjugate
namespace GsqgSingular.Riesz
open Band (Scales Space Bump density both parity)
open GraphLevel (signedDensity)

variable {α δ L k a ε R : ℝ} {φ : ℝ → ℝ} {n : ℤ} {f e : ℝ → ℂ}

theorem graphProduct_smooth (p : Bump ε φ) (hc : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (graphProduct φ e) :=
  (Complex.ofRealCLM.contDiff.comp (GraphLevel.signedDensity_smooth p)).mul hc

theorem signed_active (he : ε ≤ 1/10) (p : Bump ε φ) {z : ℝ} (hz : signedDensity φ z ≠ 0) :
    z ∈ Horizontal.VerticalJet.domain ε := by
  have h : Band.evenBump φ z ≠ 0 := by
    intro h
    exact hz (by rw [GraphLevel.signedDensity_eq p he,h]; ring)
  have hw := abs_lt.mp ((p.even_active he z).mp h)
  rcases le_total z 0 with h₁|h₁
  · rw [abs_of_nonpos h₁] at hw
    exact Or.inl ⟨by linarith [hw.2],by linarith [hw.1]⟩
  rw [abs_of_nonneg h₁] at hw
  exact Or.inr ⟨by linarith [hw.1],by linarith [hw.2]⟩

theorem profileMode_continuous (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : n ≠ 0)
    (hp : Function.Periodic f L) (hc : ContDiff ℝ ∞ f) :
    Continuous (profileMode α L (δ*n) f) := by
  obtain ⟨hr,hi⟩ := modeParts_smooth ha hu hL hδ hper hn hp hc
  have hI : Continuous (fun _ : ℝ => Complex.I) := continuous_const
  convert (Complex.continuous_ofReal.comp hr.continuous).add
    ((Complex.continuous_ofReal.comp hi.continuous).mul hI) using 1
  funext z
  exact (Complex.re_add_im _).symm

theorem graphPotential_row (hL : 10 < L) (he : ε ≤ 1/10) (p : Bump ε φ)
    (α k : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    graphPotential φ α L k f t = ∫ z, foldedRow α L k f t z ∂both (density φ) := by
  rw [foldedRow_scalar he p,scalarWave_eq p,graphPotential,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  intro z hz
  have h : 5/4 ≤ |z| := by
    by_contra! h
    exact hz (abs_le.mp (by linarith : |z| ≤ L/2))
  rw [graphProduct_zero he p f z h,mul_zero]

theorem foldedGraph.pointwise (H : foldedGraph (density φ) α L (δ*n) a f)
    (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : n ≠ 0) (s : Scales (α-1) R ε) (p : Bump ε φ)
    (he : e =ᵐ[both (density φ)] f) (hc : ContDiff ℝ ∞ e) :
    graphIdentity φ α L (δ*n) (δ*n*a) e := by
  let k := δ*n
  have hv : Continuous (graphPotential φ α L k e) := by
    rw [show graphPotential φ α L k e = profileMode α L k (graphDensity φ L e) from
      funext (graphPotential_eq hL s.thin p α k e)]
    exact profileMode_continuous ha hu (by linarith) hδ hper hn
      (graphDensity_periodic _ _ _) (graphDensity_smooth hL s.thin p (graphProduct_smooth p hc))
  have hd : Continuous (divider φ α L a) :=
    (Complex.continuous_ofReal.comp (shear_smooth ha hu hL hδ hper s.thin p).continuous).sub
      continuous_const
  have hh : graphPotential φ α L k e =ᵐ[both (density φ)] fun t => divider φ α L a t * e t := by
    filter_upwards [he,H.2.2] with t ht hw
    rw [graphPotential_row hL s.thin p,ht]
    refine Eq.trans ?_ hw.2
    refine integral_congr_ae ?_
    filter_upwards [he] with z hz
    rw [foldedRow,foldedRow,hz]
  have ht := p.both_eq_of_ae s.pos hv.continuousOn (hd.mul hc.continuous).continuousOn hh
  intro z hz
  have h : graphPotential φ α L (δ*n) e z = divider φ α L a z * e z :=
    ht (signed_active s.thin p hz)
  rw [h,divider]
  push_cast
  linear_combination (δ:ℂ)*(n:ℂ)*(a:ℂ)*e z * Complex.I_sq

theorem parity_reflect {x y : Space (density φ)} (s : Scales (α-1) R ε)
    (p : Bump ε φ) (he : e =ᵐ[both (density φ)] parity x y) (hc : ContDiff ℝ ∞ e) :
    ∀ z, signedDensity φ z ≠ 0 → e (-z) = -conj (e z) := by
  have ht := he
  rw [← Band.both_reflect (density φ)] at ht
  have hm := (MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff.mp ht
  have hh : (fun t => e (-t)) =ᵐ[both (density φ)] fun t => -conj (e t) := by
    filter_upwards [he,hm] with t h h'
    change e (-t) = parity x y (-t) at h'
    rw [h',h,Band.parity_neg]
  intro z hz
  exact p.both_eq_of_ae s.pos (hc.continuous.comp continuous_neg).continuousOn
    (Complex.continuous_conj.comp hc.continuous).neg.continuousOn hh (signed_active s.thin p hz)

theorem parity_witness {x y : Space (density φ)} (s : Scales (α-1) R ε)
    (p : Bump ε φ) (hx : x ≠ 0) (he : e =ᵐ[both (density φ)] parity x y) :
    ∃ z ∈ Band.I ε, (graphProduct φ e z).re ≠ 0 := by
  have he' := (ae_add_measure_iff.mp he).1
  have hφ : ∀ᵐ z ∂both (density φ), Band.evenBump φ z ≠ 0 :=
    (p.graph_ae s.thin).mpr (Eventually.of_forall fun _ h => h)
  have ht := (ae_add_measure_iff.mp hφ).1
  by_contra! h
  apply hx
  apply Lp.ext
  filter_upwards [he',ht,p.profile.strip,Lp.coeFn_zero ℝ 2 (density φ)] with z hz hw hi h₀
  have hp : 0 < z := by linarith [(s.point hi).1]
  have hn : φ z ≠ 0 := by
    rw [Band.evenBump,p.left_zero s.thin (neg_nonpos.mpr hp.le),add_zero] at hw
    exact hw
  have hd : signedDensity φ z ≠ 0 := by
    rw [signedDensity,p.left_zero s.thin (neg_nonpos.mpr hp.le)]
    simpa using pow_ne_zero 2 hn
  have hl := h z hi
  rw [graphProduct,hz,Band.parity_pos x y hp,Complex.re_ofReal_mul,Complex.add_re,
    Complex.ofReal_re,Complex.I_mul_re,Complex.ofReal_im,neg_zero,add_zero] at hl
  rw [h₀]
  exact (mul_eq_zero.mp hl).resolve_left hd

end GsqgSingular.Riesz
