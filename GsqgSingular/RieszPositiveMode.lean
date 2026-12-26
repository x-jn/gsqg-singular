/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszUniformSign
public import GsqgSingular.RieszTorus

@[expose] public section

/-!
# Positive real part and O(μ) imaginary part for the actual selected mode

The normalization is the positive-strip mean of the real component.
This gives bounds above and below independent of the selected
frequency and integer.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology ComplexConjugate ContDiff
namespace GsqgSingular.Riesz
open Band (Space Bump Scales density d floorK)
open GraphLevel (signedDensity)

variable {α δ k L a R ε μ : ℝ} {n : ℕ} {φ : ℝ → ℝ} {e : ℝ → ℂ}

def upperFloor (q R : ℝ) := rankCost q/2/rowCeiling q R
def upperCap (q : ℝ) := 2*rankCost q/(d q/4)
def upperImag (q R a : ℝ) := upperCap q/(floorK q R a/2)

theorem upperFloor_pos (s : Scales (α-1) R ε) : 0 < upperFloor (α-1) R :=
  div_pos (half_pos (rankCost_pos s.exponent)) (rowCeiling_pos s.exponent R)

theorem upperCap_pos (s : Scales (α-1) R ε) : 0 < upperCap (α-1) :=
  div_pos (mul_pos (by norm_num) (rankCost_pos s.exponent))
    (div_pos (Band.d_pos s.exponent) (by norm_num))

theorem upperImag_pos (s : Scales (α-1) R ε) (h₀ : 0 < a) :
    0 < upperImag (α-1) R a :=
  div_pos (upperCap_pos s) (half_pos (Band.floorK_pos s h₀))

def UpperMode (φ : ℝ → ℝ) (α L δ a R ε μ : ℝ) (n : ℕ) (e : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ e ∧ (∀ y, signedDensity φ y ≠ 0 → e (-y) = -conj (e y)) ∧
    graphIdentity φ α L (δ*n) (δ*n*μ) e ∧
    (∫ z, (e z).re ∂density φ) = 1 ∧
    (∀ z ∈ Band.I ε, upperFloor (α-1) R ≤ (e z).re ∧
      |(e z).re| ≤ upperCap (α-1) ∧ |(e z).im| ≤ μ*upperImag (α-1) R a)

theorem positive_mode (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (h₀ : 0 < a) (hn : 5*R < n) (hk : k ∈ Icc a R)
    (hμ : 0 < μ) (hs : 4*μ^2 ≤ (floorK (α-1) R a/2)*(d (α-1)/4))
    (hd : 8*movingPrice α R n ≤ d (α-1)) (hK : 4*movingPrice α R n ≤ floorK (α-1) R a)
    (H : AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) μ) :
    ∃ e : ℝ → ℂ, UpperMode φ α (movingLength n k) (k/n) a R ε μ n e := by
  obtain ⟨x,y,hm,h,_⟩ := H
  have hx : x ≠ 0 := fun h => by simp [h] at hm
  have hk' := h₀.trans_le hk.1
  obtain ⟨hn',hδ,_,hL,hper,he⟩ := movingLength_facts hk' (by linarith [hk.2] : 5*k < n)
  have hL' : 10 < movingLength n k := by linarith [two_le_pi]
  have hz : (n:ℤ) ≠ 0 := by positivity
  have hw : periodicWeak (density φ) α (movingLength n k) (k/n*((n:ℤ):ℝ)) μ x y := by
    rw [he]
    exact h
  have hkk : 0 < k/n*((n:ℤ):ℝ) := by rw [he]; exact hk'
  have hr := hw.direct ha hu hL hδ hper hkk s p
  have hg := hr.graph ha hu hL hδ hper hz s p.profile hx
  obtain ⟨e,he',hc⟩ := hg.smooth_graph ha hu hL hδ hper hkk hμ s p
  have hp : ∀ᵐ z ∂density φ, e z = (x z:ℂ) + Complex.I * (y z:ℂ) := by
    filter_upwards [(ae_add_measure_iff.mp he').1,p.profile.strip] with z h hz
    rw [h,Band.parity_pos x y (by linarith [(s.point hz).1] : 0 < z)]
  have hx' : x =ᵐ[density φ] fun z => (e z).re := hp.mono fun z h => by simp [h]
  have hy' : y =ᵐ[density φ] fun z => (e z).im := hp.mono fun z h => by simp [h]
  refine ⟨e,hc,parity_reflect s p he' hc,?_,?_,?_⟩
  · simpa only [Int.cast_natCast] using hg.pointwise ha hu hL' hδ hper hz s p he' hc
  · rw [← integral_congr_ae hx']
    exact (Band.mean_space x).trans hm
  obtain ⟨h₁,h₂⟩ := periodic_rows s p.profile h₀ hk
    (moving_small ha hu s p hk' hk.2 hn (by norm_num))
    (moving_small ha hu s p hk' hk.2 hn (by norm_num)) hd hK
  rw [he] at hr
  exact upper_bounds s p hr (shear_smooth ha hu hL' hδ hper s.thin p).continuous
    (Complex.continuous_re.comp hc.continuous) (Complex.continuous_im.comp hc.continuous)
    hx' hy' ((Band.mean_space x).trans hm) hμ (half_pos (Band.floorK_pos s h₀))
    (div_pos (Band.d_pos s.exponent) (by norm_num)) (rowCeiling_pos s.exponent R)
    (rankCost_pos s.exponent) hs h₁ h₂

end GsqgSingular.Riesz
