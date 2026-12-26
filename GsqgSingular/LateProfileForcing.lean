/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileMargins
public import GsqgSingular.EarlyKernelGraph
public import GsqgSingular.PreparedYoungPhysical

@[expose] public section

/-!
# The actual finite-range kernel and the young potential
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.LateProfile.Forcing
open GraphLevel GraphLevel.Estimates Plane EarlyKernel
open PV.Convolution (taper taper_mem taper_smooth taper_zero)

variable {α d e r l χ β t : ℝ} {ϑ Ψb : Field} {b : Event → ℝ} {O : Point → Point}

theorem kernel (ha : 1 < α) (hu : α < 2) (d : ℝ) : StripKernel (Gd α d) :=
  cutoff_kernel ha hu taper_smooth.continuous.measurable
    (fun t => by rw [abs_of_nonneg (taper_mem t).1]; exact (taper_mem t).2) d _

theorem range (α : ℝ) (hd : 0 < d) : Plane.Range (Gd α d) d :=
  cutoff_range (fun _ h => taper_zero (by rwa [Real.norm_eq_abs])) hd α _

def stream (α d : ℝ) (Ψb ϑ : Field) := Ψb + PreparedYoung.potential α d ϑ

theorem supported (α : ℝ) (hd : 1 ≤ d) (hl : l ≠ 0)
    (hs : PreparedYoung.confined r ϑ)
    {R : ℝ} (hR : |l| * (d+r) ≤ R) :
    AgreeOuter e t l R b (stream α d Ψb ϑ) Ψb := by
  intro x hx y _
  have hh : d+r ≤ |x/l| := by
    rw [abs_div,le_div_iff₀' (abs_pos.mpr hl)]
    exact hR.trans hx.le
  rw [stream,Pi.add_apply,PreparedYoung.potential_zero (z := (x/l,y+b ((t,x),y))) α hd hs hh,
    add_zero]

theorem stream_diff (α : ℝ) (hd : 1 ≤ d) (hf : Integrable ϑ) {z : Point}
    (h : DifferentiableAt ℝ Ψb z) : DifferentiableAt ℝ (stream α d Ψb ϑ) z :=
  h.add ((PreparedYoung.potential_smooth α hd hf).differentiable (by simp) z)

theorem stream_drift (α : ℝ) (hd : 1 ≤ d) (hf : Integrable ϑ) {z : Point}
    (h : DifferentiableAt ℝ Ψb z)
    (ho : O z = (2*χ*z.1 + β*z.2,0) + Synthesis.rotatedGradient Ψb z) :
    (O + PreparedYoung.velocity α d ϑ) z =
      (2*χ*z.1 + β*z.2,0) + GraphLevel.hamiltonian
        (fderiv ℝ (stream α d Ψb ϑ) z) := by
  have hv := (PreparedYoung.potential_smooth α hd hf).differentiable (by simp) z
  rw [Pi.add_apply,ho,add_assoc,stream,fderiv_add h hv]
  congr 1
  apply Prod.ext
  · change -(fderiv ℝ Ψb z (0,1)) + -(fderiv ℝ (PreparedYoung.potential α d ϑ) z (0,1)) =
      -(fderiv ℝ Ψb z (0,1) + fderiv ℝ (PreparedYoung.potential α d ϑ) z (0,1))
    ring
  · rfl

theorem physical_kernel {I : Set ℝ} {p lam : ℝ → ℝ} {Z : Event → ℝ}
    (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (h : Admissible e I p Z) (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (ht : t ∈ I) :
    Kd α d (scalarPath p lam Z t) = GraphLevel.velocity (Gd α d) (scalarPath p lam Z t) :=
  Kd_eq_velocity ha hu hd (slice_smooth (h.W_C1 hi hl) ht)

theorem slope {I : Set ℝ} {p : ℝ → ℝ} {Z : Event → ℝ} {B : ℝ} {m : ℕ}
    (A : Admissible e I p Z) (ht : t ∈ I) (hl : l ≠ 0)
    (hm : 1 ≤ m) (hf : Bounded (domain e) m B (rescale Z t l)) :
    HorizontalBound I e Z t (B * |l⁻¹|) := by
  intro x y hy
  let z : Point := (x/l,y)
  let v : Point := (l⁻¹,0)
  let Q (q : Point) := ((t,l*q.1),q.2)
  have hz : z ∈ domain e := ⟨trivial,hy⟩
  have hq : Q z = ((t,x),y) := by simp [Q,z,mul_div_cancel₀ _ hl]
  have hv : ‖v‖ = |l⁻¹| := by simp [v,Prod.norm_def]
  have hmap : MapsTo Q (domain e) (shape I (bands e)) :=
    fun _ h => ⟨⟨ht,trivial⟩,h.2⟩
  have δ := hasFDerivWithinAt_id (𝕜 := ℝ) (s := domain e) z
  have hd := (A.smooth.differentiableOn one_ne_zero _ (hmap hz)).hasFDerivWithinAt.comp z
    (((hasFDerivAt_const t z).hasFDerivWithinAt.prodMk (δ.fst.const_smul l)).prodMk δ.snd) hmap
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands A.positive)
  have hh := hf.bound 1 hm z hz
  rw [norm_iteratedFDerivWithin_one _ (hu z hz)] at hh
  have hs := ((fderivWithin ℝ (rescale Z t l) (domain e) z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg v))
  rw [hv] at hs
  change ‖fderivWithin ℝ (Z ∘ Q) (domain e) z v‖ ≤ _ at hs
  rw [hd.fderivWithin (hu z hz)] at hs
  simpa [v,hq,hl] using hs

end GsqgSingular.LateProfile.Forcing
