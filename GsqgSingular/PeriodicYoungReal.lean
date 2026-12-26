/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungStream
public import GsqgSingular.PeriodicYoungMode

@[expose] public section

/-!
# The true horizontal Fourier integral on the two exterior bands

The source may be a cell representative only. The phase translation
therefore acts on the Green kernel, and never on the source.
-/

noncomputable section

open Set Real MeasureTheory Filter
open scoped Topology
namespace GsqgSingular.PeriodicYoung

variable {α δ s y : ℝ} {f : Field} {q : Point}

theorem on_source (hd : δ ≤ 1)
    (hs : ∀ᵐ q ∂volume.restrict cell, f q ≠ 0 → |q.2| ≤ δ/8) (α : ℝ) (x : Point) :
    raw α f x = ∫ q in source δ, f q * Riesz.periodicGreen α (x-q) := by
  rw [raw,← integral_indicator (source_measurable _)]
  have he {F : Field} : (∫ q in cell, (source δ).indicator F q) =
      ∫ q, (source δ).indicator F q := by
    rw [integral_indicator (source_measurable _),integral_indicator (source_measurable _),
      Measure.restrict_restrict (source_measurable _),inter_eq_left.mpr (source_subset hd)]
  rw [← he]
  refine integral_congr_ae ?_
  filter_upwards [hs,ae_restrict_mem measurableSet_Icc] with q hq hc
  by_cases hf : f q = 0
  · simp [indicator,hf]
  have hv := abs_le.mp (hq hf)
  rw [indicator_of_mem (show q ∈ source δ from ⟨⟨hc.1.1,hv.1⟩,⟨hc.2.1,hv.2⟩⟩)]

theorem real_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hs : |s| ≤ δ/8) (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) (x : ℝ) :
    ‖Riesz.periodicGreen α (x,δ*y-s)‖ ≤ Riesz.complexConstant α * δ^(-α) := by
  obtain ⟨z,hz,k,hk⟩ := Quotient.exists_cell (x,0)
  have he : (x,δ*y-s) = (z.1,δ*y-s) + lattice (k.1,0) := by
    apply Prod.ext
    · have h := congrArg Prod.fst hk
      exact h
    simp [lattice]
  have hx : |z.1| ≤ π := abs_le.mpr ⟨hz.1.1,hz.2.1⟩
  have hv : |δ*y-s| ≤ π := by
    have h := abs_sub (δ*y) s
    rw [abs_mul,abs_of_pos hδ] at h
    linarith [mul_le_mul_of_nonneg_left hy' hδ.le,two_le_pi]
  rw [he,Riesz.periodicGreen_periodic ha hb,← Complex.norm_real,← Riesz.complexGreen_real ha hb hx hv,
    Complex.ofReal_sub,Complex.ofReal_mul]
  exact Riesz.complexGreen_bound ha hb hδ hd (separated hδ hd hs (strip_real hδ hx)
    (target_subset (target_real hy hy')))

def joint (α δ : ℝ) (f : Field) (n : ℤ) (y x : ℝ) (q : Point) :=
  Riesz.wave n x * ((f q * Riesz.periodicGreen α (x-q.1,δ*y-q.2):ℝ):ℂ)

theorem joint_integrable (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f (source δ)) (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) (n : ℤ) :
    Integrable (Function.uncurry (joint α δ f n y))
      ((volume.restrict (Icc (-π) π)).prod (volume.restrict (source δ))) := by
  let μ := volume.restrict (Icc (-π) π)
  have hm : Measurable (fun z : ℝ × Point =>
      Riesz.periodicGreen α (z.1-z.2.1,δ*y-z.2.2)) :=
    (Riesz.periodicGreen_measurable ha hb).comp (by fun_prop)
  have hw : Measurable (fun z : ℝ × Point => Riesz.wave n z.1) := by unfold Riesz.wave; fun_prop
  refine ((hi.norm.comp_snd μ).mul_const (Riesz.complexConstant α * δ^(-α))).mono' ?_ ?_
  · exact hw.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((hi.comp_snd μ).aestronglyMeasurable.mul hm.aestronglyMeasurable))
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (source_measurable _))]
      with z hz
    rw [Function.uncurry,joint,norm_mul,Riesz.wave_norm,one_mul,Complex.norm_real,norm_mul]
    exact mul_le_mul_of_nonneg_left (real_bound ha hb hδ hd (source_vertical hz) hy hy' _)
      (norm_nonneg _)

theorem raw_slice (α y : ℝ) (hd : δ ≤ 1) (n : ℤ)
    (hs : ∀ᵐ q ∂volume.restrict cell, f q ≠ 0 → |q.2| ≤ δ/8) (x : ℝ) :
    Riesz.wave n x * (raw α f (x,δ*y):ℂ) = ∫ q in source δ, joint α δ f n y x q := by
  rw [on_source hd hs,← integral_complex_ofReal,← integral_const_mul]
  rfl

theorem integral_translate {F : ℝ → ℂ} (hp : Function.Periodic F (2*π)) (s : ℝ) :
    (∫ x in Icc (-π) π, F (x-s)) = ∫ x in Icc (-π) π, F x := by
  have hh : -π ≤ π := by linarith [pi_pos]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_comp_sub_right,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hh]
  have h := hp.intervalIntegral_add_eq (-π-s) (-π)
  rwa [show -π-s+2*π = π-s by ring,show -π+2*π = π by ring] at h

theorem joint_integral (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (f : Field) (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) (n : ℤ) (hq : q ∈ source δ) :
    (2*π)⁻¹ • (∫ x in Icc (-π) π, joint α δ f n y x q) = modeDensity α δ f n y q := by
  let F (x : ℝ) := Riesz.wave n x * (Riesz.periodicGreen α (x,δ*y-q.2):ℂ)
  have hp : Function.Periodic F (2*π) := by
    intro x
    have h₁ : Riesz.wave n (x+2*π) = Riesz.wave n x := by
      simpa using Riesz.wave_period (δ:=1) (L:=2*π) (one_mul _) n 1 x
    have h₂ : Riesz.periodicGreen α (x+2*π,δ*y-q.2) = Riesz.periodicGreen α (x,δ*y-q.2) := by
      simpa [lattice] using Riesz.periodicGreen_periodic ha hb (x,δ*y-q.2) (1,0)
    unfold F
    rw [h₁,h₂]
  have he (x : ℝ) : joint α δ f n y x q = (f q:ℂ)*Riesz.wave n q.1 * F (x-q.1) := by
    unfold F
    rw [joint,Complex.ofReal_mul,Riesz.wave_sub n x q.1]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_translate hp,modeDensity,lineKernel_real ha hb hδ hd n
    (source_vertical hq) hy hy',mul_smul_comm]

theorem horizontal_integrable (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f (source δ)) (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) (n : ℤ)
    (hs : ∀ᵐ q ∂volume.restrict cell, f q ≠ 0 → |q.2| ≤ δ/8) :
    IntegrableOn (fun x : ℝ => Riesz.wave n x * (raw α f (x,δ*y):ℂ)) (Icc (-π) π) := by
  simp_rw [raw_slice α y hd n hs]
  exact (joint_integrable ha hb hδ hd hi hy hy' n).integral_prod_left

theorem mode_eq (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f (source δ)) (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) (n : ℤ)
    (hs : ∀ᵐ q ∂volume.restrict cell, f q ≠ 0 → |q.2| ≤ δ/8) :
    mode α δ f n y = (δ^2)⁻¹ • (2*π)⁻¹ • ∫ x in Icc (-π) π,
      Riesz.wave n x * (raw α f (x,δ*y):ℂ) := by
  simp_rw [raw_slice α y hd n hs]
  rw [mode,integral_integral_swap (joint_integrable ha hb hδ hd hi hy hy' n)]
  congr 1
  rw [← integral_smul ((2*π)⁻¹:ℝ)]
  exact setIntegral_congr_fun (source_measurable _) fun q hq =>
    (joint_integral ha hb hδ hd f hy hy' n hq).symm

end GsqgSingular.PeriodicYoung
