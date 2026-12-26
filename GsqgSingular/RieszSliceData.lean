/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszSliceEquation
public import GsqgSingular.RieszScalarCount

@[expose] public section

/-!
# Projection of growing smooth scalar solutions into positive Fourier data
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open Band (Scales Bump density kc)

variable {α δ L ε h b c d D : ℝ} {f g : Field} {φ : ℝ → ℝ}
  {x y : ℕ → RingSpace L} {S : ℕ → RingSpace L →L[ℂ] RingSpace L}

def Projects (L δ : ℝ) (f : Field) (x : ℕ → RingSpace L) : Prop :=
  ∀ j : ℕ, (x j : ℝ → ℂ) =ᵐ[ringMeasure L] slice δ f ((j+1:ℕ):ℤ)

theorem Projects.unique (hx : Projects L δ f x) (hy : Projects L δ f y) : x = y :=
  funext fun j => Lp.ext ((hx j).trans (hy j).symm)

theorem Projects.zero (L δ : ℝ) : Projects L δ 0 0 := by
  intro j
  filter_upwards [Lp.coeFn_zero ℂ 2 (ringMeasure L)] with z hz
  simpa [slice] using hz

theorem Projects.add (hx : Projects L δ f x) (hy : Projects L δ g y)
    (hf : Continuous f) (hg : Continuous g) : Projects L δ (f+g) (x+y) := by
  intro j
  filter_upwards [Lp.coeFn_add (x j) (y j),hx j,hy j] with z he h₁ h₂
  rw [Pi.add_apply,he,Pi.add_apply,h₁,h₂,slice_add _ hf hg]

theorem Projects.smul (hx : Projects L δ f x) (a : ℝ) : Projects L δ (a • f) (a • x) := by
  intro j
  filter_upwards [Lp.coeFn_smul a (x j),hx j] with z he hz
  rw [Pi.smul_apply,he,Pi.smul_apply,hz,slice_smul,Complex.real_smul]

theorem Projects.injective (hx : Projects L δ f 0) (hf : Continuous f)
    (hp : Periodic f) (hδ : 0 < δ) (hL : 0 < L) (hper : δ*L = 2*π)
    (hz : slice δ f 0 = 0) : f = 0 := by
  refine slice_injective hf hp hδ hz fun j => ?_
  let n := ((j+1:ℕ):ℤ)
  have ht : slice δ f n =ᵐ[ringMeasure L] 0 :=
    (hx j).symm.trans (Lp.coeFn_zero ℂ 2 (ringMeasure L))
  have hu := Measure.eqOn_Icc_of_ae_eq volume (by linarith : -(L/2) ≠ L/2)
    ht (slice_continuous hf _ _).continuousOn continuous_const.continuousOn
  funext y
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ioc hL y (-(L/2))
  have hy : y-i • L ∈ segment L := ⟨hi.1.le,hi.2.trans_eq (by ring)⟩
  exact ((slice_periodic hp hper n).sub_zsmul_eq i).symm.trans (hu hy)

theorem projects_exist (hf : Continuous f) (L δ : ℝ) : ∃ x, Projects L δ f x := by
  have hi (j : ℕ) : MemLp (slice δ f ((j+1:ℕ):ℤ)) 2 (ringMeasure L) := by
    have hc := slice_continuous hf δ ((j+1:ℕ):ℤ)
    have hm : IsCompact (segment L) := isCompact_Icc
    obtain ⟨C,hC⟩ := hm.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Icc).mono hC)
  exact ⟨fun j => (hi j).toLp _,fun j => (hi j).coeFn_toLp⟩

theorem Projects.growing (hx : Projects L δ f x)
    (H : PhysicalEigen α (steadyScalar φ α L δ) (steadyVelocity φ α L δ) h f)
    (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Bump ε φ) (hh : 0 < h)
    (hs : positiveBlocks φ α L δ b c d D S) :
    x ∈ GrowingData S := by
  refine ⟨h,hh,fun j => ?_⟩
  let n := ((j+1:ℕ):ℤ)
  have h₁ := H.spectral ha hu hL hδ hper he p (by positivity : n ≠ 0)
  have h₂ := (hs j).1 (x j)
  rw [show ((j+1:ℕ):ℝ) = (n:ℝ) from (Int.cast_natCast _).symm] at h₂
  have hx' : (x j : ℝ → ℂ) =ᵐ[ringMeasure L] slice δ f n := hx j
  apply Lp.ext
  filter_upwards [h₂,hx',Lp.coeFn_smul (h:ℂ) (x j),
    ae_restrict_mem (measurableSet_Icc (a:=-(L/2)) (b:=L/2))] with t ht h₃ h₄ h₅
  have hy : |t| < L/2+1 := lt_of_le_of_lt (abs_le.mpr h₅) (by linarith)
  have h₆ : densityDerivative φ L t = GraphLevel.signedDensity φ t :=
    (central_fold hL (b'_supported he p) hy).trans (congrFun (derivative_eq_signed p) t)
  rw [ht,h₄,Pi.smul_apply,h₃,smul_eq_mul,h₁,h₆,profileMode_congr hx']
  ring

theorem fieldSpan_projects
    (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Bump ε φ)
    (hs : positiveBlocks φ α L δ b c d D S)
    (hf : f ∈ fieldSpan α (steadyScalar φ α L δ) (steadyVelocity φ α L δ)) :
    Continuous f ∧ Periodic f ∧ slice δ f 0 = 0 ∧
    ∃ x : growingSpan S, Projects L δ f x := by
  unfold fieldSpan at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨r,hr,H⟩ := h
    have hf := (H.stationary hu).1
    obtain ⟨x,hx⟩ := projects_exist hf.1.continuous L δ
    exact ⟨hf.1.continuous,hf.2,H.zero_slice hu hL hδ hper he p hr,
      ⟨x,Submodule.subset_span (hx.growing H ha hu hL hδ hper he p hr hs)⟩,hx⟩
  | zero =>
    exact ⟨continuous_const,fun _ _ => rfl,by funext; simp [slice],0,Projects.zero L δ⟩
  | add f g _ _ h₁ h₂ =>
    obtain ⟨hf,hp,hz,x,hx⟩ := h₁
    obtain ⟨hg,hq,hw,y,hy⟩ := h₂
    exact ⟨hf.add hg,fun z k => congrArg₂ (·+·) (hp z k) (hq z k),
      funext fun y => by rw [slice_add _ hf hg,hz,hw,Pi.zero_apply,zero_add],
      x+y,hx.add hy hf hg⟩
  | smul a f _ h =>
    obtain ⟨hf,hp,hz,x,hx⟩ := h
    exact ⟨hf.const_smul a,fun z k => congrArg (a • ·) (hp z k),
      funext fun y => by rw [slice_smul,hz,Pi.zero_apply,mul_zero],a • x,hx.smul a⟩

end GsqgSingular.Riesz
