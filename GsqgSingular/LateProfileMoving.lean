/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileTrack
public import GsqgSingular.StripMollify
public import GsqgSingular.EarlyProfileConcrete

@[expose] public section

/-!
# Physical observables of the late packet

The interior comparison only needs the center window. The time and
shape conclusions apply up to both endpoints of the late interval.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.LateProfile.Plane
open GraphLevel GraphLevel.Estimates

variable {e B P r t : ℝ} {m : ℕ} {φ lam : ℝ → ℝ}
    {Z b : Event → ℝ} {I : Set ℝ}

theorem center_jets {l D : ℝ} (b : Event → ℝ) (g : Field)
    (hroom : |l| * D < P)
    (h : ∀ k ≤ m, ∀ z ∈ domain e, |z.1| ≤ D →
      ‖iteratedFDerivWithin ℝ k (rescale Z t l - g) (domain e) z‖ ≤ B) :
    ∀ k ≤ m, ∀ z ∈ domain e, |z.1| ≤ D →
      ‖iteratedFDerivWithin ℝ k (rescale (copy P Z b) t l - g) (domain e) z‖ ≤ B := by
  intro k hk z hz hx
  have hw : |l*z.1| < P := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg l)).trans_lt hroom
  have hc : Continuous fun q : Point => |l*q.1| := (continuous_const.mul continuous_fst).abs
  have he : rescale (copy P Z b) t l - g =ᶠ[𝓝[domain e] z] rescale Z t l - g := by
    filter_upwards [(hc.continuousWithinAt (x := z) (s := domain e)).eventually
      (gt_mem_nhds hw)] with q hq
    exact congrArg (fun f => f - g q) (center (le_of_lt hq) Z b t q.2)
  rw [he.iteratedFDerivWithin_eq (he.self_of_nhdsWithin hz)]
  exact h k hk z hz hx

theorem regular_slice (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (A : Admissible e I (signedDensity φ) Z)
    (Ab : Admissible e I (signedDensity φ) b)
    (ho : Overlap e I r P Z b) (hr : r < P)
    (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hz : Thin e Z t) (hb : Thin e b t)
    (hz' : ∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y))
    (hb' : ∀ x, ∀ y ∈ bands e, b ((t,-x),-y) = -b ((t,x),y))
    (hB : 0 ≤ B)
    (hf : Bounded (domain e) 4 B (rescale Z t (lam t)))
    (hg : Bounded (domain e) 4 B (rescale b t (lam t))) :
    let U := scalarPath (signedDensity φ) lam (copy P Z b)
    StripMollify.Slice (U t) ∧ ContDiff ℝ (4:ℕ) (U t) := by
  intro U
  obtain ⟨C,_,hc⟩ := spatial_estimate h he he' 3 hB
  have H := admissible ho hr A Ab
  have hs : ContDiff ℝ (4:ℕ) (U t) :=
    (hc I (copy P Z b) lam t H ht (rescaled_bound ho hr ht hf hg)).1
  obtain ⟨hrange,heven,hplateau,hvanish⟩ :=
    shape_of_profile (lam := lam) H (normalized h he') hi ht (thin P hz hb) (odd P hz' hb')
  exact ⟨⟨hs.of_le (by norm_num),heven,hrange,
    fun z hx => hplateau z (hx.trans (by norm_num)),
    fun z hx => hvanish z ((by norm_num : (114:ℝ)/100 ≤ 23/20).trans hx)⟩,hs⟩

theorem moving_residual {α d ν M : ℝ} {χ β : ℝ → ℝ} {K Y : Point → Point}
    (A : Admissible e I (signedDensity φ) Z) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I) (ht : t ∈ I) (hM : 0 ≤ M)
    (h : GlobalEnergy.SupBound 1 m
      (defect I ν (EarlyProfile.affine χ β t + K + Y)
        (EarlyKernel.Kd α d (scalarPath (signedDensity φ) lam Z t))
        (scalarPath (signedDensity φ) lam Z) t) (Real.exp (-2000*M))) :
    let U := scalarPath (signedDensity φ) lam Z
    let F := fun z => derivWithin (fun s => U s z) I t
    ∀ z, HasDerivWithinAt (fun s => U s z) (F z) I t ∧
      |F z + fderiv ℝ (U t) z (EarlyProfile.affine χ β t z + (K+Y) z +
        ν • EarlyKernel.Kd α d (U t) z)| ≤ Real.exp (-250*M) := by
  intro U F z
  refine ⟨(scalar_deriv A hi hl ht z).differentiableWithinAt.hasDerivWithinAt,?_⟩
  rw [Pi.add_apply,← add_assoc (EarlyProfile.affine χ β t z) (K z) (Y z)]
  exact (h [] (Nat.zero_le m) z).trans (Real.exp_le_exp.mpr (by linarith))

end GsqgSingular.LateProfile.Plane
