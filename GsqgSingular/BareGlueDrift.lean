/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueCoordinate
public import GsqgSingular.BareGlueMaskTransport
public import GsqgSingular.EarlyKernelEnergy
public import GsqgSingular.EarlyEnergyAffine

@[expose] public section

/-!
# Incompressible part of the velocity used to transport the central error
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.BareGlue
open MovingFrame
open OldField (Solenoidal)
open EarlyKernel (Kd Kd_divergence Kd_regular)
open FourierDeriv (divergence)

variable {U V : Point → Point} {α d S w t : ℝ} {f : Field}
  {M : ℝ → Mat} {F : Frame S M} {u : Velocity}

theorem trace_formula (h : ContDiff ℝ 1 U) (x : Point) :
    divergence U x = (fderiv ℝ U x (1,0)).1 + (fderiv ℝ U x (0,1)).2 := by
  have hc := (h.differentiable one_ne_zero x).hasFDerivAt
  simp only [divergence,hc.fst.fderiv,hc.snd.fderiv]
  rfl

theorem div_plus (h : ContDiff ℝ 1 U) (k : ContDiff ℝ 1 V) (x : Point) :
    divergence (U+V) x = divergence U x + divergence V x := by
  rw [trace_formula (show ContDiff ℝ 1 (U+V) from h.add k),trace_formula h,trace_formula k,
    fderiv_add (h.differentiable one_ne_zero x) (k.differentiable one_ne_zero x)]
  simp only [show ∀ (L N : Mat) (x : Point), (L+N) x = L x + N x from fun _ _ _ => rfl,
    Prod.fst_add,Prod.snd_add]
  ring

theorem div_mul (h : ContDiff ℝ 1 U) (a : ℝ) (x : Point) :
    divergence (a • U) x = a * divergence U x := by
  rw [trace_formula (show ContDiff ℝ 1 (a • U) from contDiff_const.smul h),trace_formula h,
    fderiv_const_smul (h.differentiable one_ne_zero x)]
  simp only [show ∀ (L : Mat) (x : Point), (a • L) x = a • L x from fun _ _ => rfl,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_add]

theorem drift_smooth (χ b : ℝ) : ContDiff ℝ ∞ (drift χ b) :=
  ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).prodMk contDiff_const

theorem drift_div (χ b : ℝ) (x : Point) : divergence (drift χ b) x = 2*χ := by
  have h := congrFun (EarlyEnergy.affine_step (2*χ) b false) x
  rw [GlobalEnergy.step_apply,one_mul] at h
  change fderiv ℝ (EarlyEnergy.affine (2*χ) b) x (1,0) +
    fderiv ℝ (fun _ : Point => (0 : ℝ)) x (0,1) = _
  rw [fderiv_const_apply]
  simpa [GlobalEnergy.axis] using h

theorem residual_div (hu : Solenoidal (u t)) (hw : 0 < w) (ht : t ∈ Icc 0 S)
    (F : Frame S M) (x : Point) : divergence (F.residual w u t) x = 0 := by
  have hh : Solenoidal (F.residual w u t) :=
    hu.residual (F.trace t ht) (F.δ_pos hw ht) _
  rw [trace_formula (hh.smooth.of_le (by simp))]
  exact hh.trace x

theorem wind_smooth (F : Frame S M) (hu : ContDiff ℝ ∞ (u t)) (w : ℝ) :
    ContDiff ℝ ∞ (wind F w u t) :=
  (drift_smooth _ _).add (OldField.scaled_smooth hu _ _ _)

theorem wind_div (F : Frame S M) (hu : Solenoidal (u t)) (hw : 0 < w)
    (ht : t ∈ Icc 0 S) (x : Point) :
    divergence (wind F w u t) x = 2*chi (M t) (F.e t) := by
  have hs : ContDiff ℝ 1 (F.residual w u t) :=
    (OldField.scaled_smooth hu.smooth _ _ _).of_le (by simp)
  have hd : ContDiff ℝ 1 (F.drift t) := (drift_smooth _ _).of_le (by simp)
  rw [wind,div_plus hd hs,residual_div hu hw ht,add_zero]
  exact drift_div _ _ x

def carrying (α d ν : ℝ) (U : Point → Point) (f : Field) : Point → Point :=
  U + ν • Kd α d f

theorem carrying_regular (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hu : ContDiff ℝ 1 U) (hf : ContDiff ℝ 2 f) (ν : ℝ) :
    ContDiff ℝ 1 (carrying α d ν U f) :=
  hu.add (contDiff_const.smul (Kd_regular ha hb hd (n := 1) (by simpa using hf)))

theorem carrying_div (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hu : ContDiff ℝ 1 U) (hf : ContDiff ℝ 2 f) (ν : ℝ) (x : Point) :
    divergence (carrying α d ν U f) x = divergence U x := by
  have hk : ContDiff ℝ 1 (Kd α d f) := Kd_regular ha hb hd (n := 1) (by simpa using hf)
  rw [carrying,div_plus hu (show ContDiff ℝ 1 (ν • Kd α d f) from contDiff_const.smul hk),
    div_mul hk,Kd_divergence ha hb hd hf,Pi.zero_apply,mul_zero,add_zero]

end GsqgSingular.BareGlue

