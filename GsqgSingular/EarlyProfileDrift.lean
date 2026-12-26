/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileKernel
public import GsqgSingular.EarlyProfileFlow

@[expose] public section

/-!
# Admissible inputs to the regularized velocity

The constants depend on the fixed scale. In particular they include the
L¹ norms of the regularized kernel and its differential, which are not
used in the uniform energy estimates.
-/

noncomputable section
open Set Real
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile

structure Admissible (S : ℝ) (W : Path) : Prop where
  continuous : Continuous (fun z : Icc 0 S × Point => W z.1 z.2)
  range : ∀ t ∈ Icc 0 S, ∀ x, W t x ∈ Icc 0 1

/-- Raw data. The kernel and horizontal cutoff are fixed across a family. -/
structure Input where
  V : Velocity
  ν : ℝ → ℝ
  Wb : Path
  g : Field

/-- Primitive continuity and Lipschitz assumptions at one fixed scale. -/
structure Bounds (S : ℝ) (K N J G : ℝ≥0) (ξ : ℝ → ℝ) (k : Point → Point)
    (d : Input) : Prop where
  time : 0 ≤ S
  drift : Drift S K d.V
  amp : ContinuousOn d.ν (Icc 0 S)
  amp_le : ∀ t ∈ Icc 0 S, ‖d.ν t‖ ≤ (N : ℝ)
  cutoff : LipschitzWith J ξ
  cutoff_le : ∀ x, ‖ξ x‖ ≤ 1
  kernel : ContDiff ℝ ∞ k
  support : HasCompactSupport k
  background : Admissible S d.Wb
  terminal : LipschitzWith G d.g
  range : ∀ x, d.g x ∈ Icc 0 1

variable {S : ℝ} {K N J G : ℝ≥0} {ξ : ℝ → ℝ} {k : Point → Point} {d : Input}
  {W U : Path} {v : Velocity} {m : ℕ}

theorem Admissible.slice (h : Admissible S W) {s : ℝ} (hs : s ∈ Icc 0 S) :
    Continuous (W s) :=
  h.continuous.comp ((continuous_const (y := (⟨s,hs⟩ : Icc 0 S))).prodMk continuous_id)

theorem Admissible.diff_le (hw : Admissible S W) (hu : Admissible S U)
    {s : ℝ} (hs : s ∈ Icc 0 S) (x : Point) : ‖(W s - U s) x‖ ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := hw.range s hs x
  obtain ⟨h₃,h₄⟩ := hu.range s hs x
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Spatial.add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → Point → E} (hf : Spatial S m f) (hg : Spatial S m g) :
    Spatial S m (f + g) := by
  apply spatial_iff.mpr
  exact ((spatial_iff.mp hf).prod (spatial_iff.mp hg)).post_smooth
    (g := fun z : E × E => z.1 + z.2) (contDiff_fst.add contDiff_snd)

def rate (K N J : ℝ≥0) (k : Point → Point) : ℝ≥0 :=
  K + (N * mass (fderiv ℝ k) + N * J * mass k)

def strength (N : ℝ≥0) (k : Point → Point) : ℝ :=
  (N : ℝ) * (mass k : ℝ)

theorem strength_nonneg (N : ℝ≥0) (k : Point → Point) : 0 ≤ strength N k := by
  unfold strength
  positivity

namespace Bounds

theorem factor_bound (h : Bounds S K N J G ξ k d) {s : ℝ} (hs : s ∈ Icc 0 S) (x : Point) :
    ‖d.ν s * ξ x.1‖ ≤ (N : ℝ) := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h.cutoff_le _)).trans (h.amp_le s hs)

theorem factor_dist (h : Bounds S K N J G ξ k d) {s : ℝ} (hs : s ∈ Icc 0 S) (x y : Point) :
    ‖d.ν s * ξ x.1 - d.ν s * ξ y.1‖ ≤ (N : ℝ) * J * dist x y := by
  rw [← mul_sub, norm_mul, ← dist_eq_norm, mul_assoc]
  exact mul_le_mul (h.amp_le s hs) ((h.cutoff.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_left _ _)
      (NNReal.coe_nonneg J))) dist_nonneg (NNReal.coe_nonneg N)

theorem velocity_lip (h : Bounds S K N J G ξ k d) (hw : Admissible S W)
    {s : ℝ} (hs : s ∈ Icc 0 S) :
    LipschitzWith (rate K N J k) (velocity d.V d.ν ξ k d.Wb W s) := by
  let f := W s - d.Wb s
  let a (x : Point) := d.ν s * ξ x.1
  let u := smear k f
  have hf : Continuous f := (hw.slice hs).sub (h.background.slice hs)
  have hM := hw.diff_le h.background hs
  have hu : LipschitzWith (mass (fderiv ℝ k)) u := smear_lipschitz h.kernel h.support hf hM
  refine (h.drift.lip s hs).add (g := fun x => a x • u x) ?_
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_add, NNReal.coe_mul, add_mul]
  refine (dist_triangle _ (a x • u y) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm, mul_assoc]
    exact mul_le_mul (h.factor_bound hs x) (hu.dist_le_mul x y) dist_nonneg (NNReal.coe_nonneg N)
  · rw [dist_eq_norm, ← sub_smul, norm_smul, mul_right_comm]
    exact mul_le_mul (h.factor_dist hs x y)
      ((smear_bound h.kernel.continuous h.support hM y).trans (mul_one _).le)
      (norm_nonneg _) (by positivity)

theorem velocity_dist (h : Bounds S K N J G ξ k d)
    (hw : Admissible S W) (hu : Admissible S U)
    {s M : ℝ} (hs : s ∈ Icc 0 S) (he : ∀ y, dist (W s y) (U s y) ≤ M) (x : Point) :
    dist (velocity d.V d.ν ξ k d.Wb W s x) (velocity d.V d.ν ξ k d.Wb U s x) ≤
      strength N k * M := by
  unfold velocity strength
  rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm, mul_assoc]
  refine mul_le_mul (h.factor_bound hs x) ?_ dist_nonneg (NNReal.coe_nonneg N)
  refine smear_dist h.kernel.continuous h.support
    ((hw.slice hs).sub (h.background.slice hs)) ((hu.slice hs).sub (h.background.slice hs)) ?_ x
  intro y
  rw [Pi.sub_apply, Pi.sub_apply, dist_sub_right]
  exact he y

theorem velocity_drift (h : Bounds S K N J G ξ k d) (hw : Admissible S W) :
    Drift S (rate K N J k) (velocity d.V d.ν ξ k d.Wb W) := by
  refine ⟨?_, fun _ hs => h.velocity_lip hw hs⟩
  have hu : Continuous (fun z : Icc 0 S × Point => conv k (W z.1 - d.Wb z.1) z.2) :=
    smear_continuous h.kernel.continuous h.support
      (u := fun s : Icc 0 S => W s - d.Wb s) (hw.continuous.sub h.background.continuous)
      (fun s => hw.diff_le h.background s.property)
  have he : ContinuousOn (fun z : ℝ × Point => conv k (W z.1 - d.Wb z.1) z.2)
      (Icc 0 S ×ˢ (univ : Set Point)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hu.comp ((continuous_subtypeVal.fst.subtype_mk (fun z => z.property.1)).prodMk
      continuous_subtypeVal.snd)
  have hn : ContinuousOn (fun z : ℝ × Point => d.ν z.1) (Icc 0 S ×ˢ (univ : Set Point)) :=
    h.amp.comp continuousOn_fst (fun _ hmem => hmem.1)
  exact h.drift.continuous.add ((hn.mul
    (h.cutoff.continuous.comp continuous_snd.fst).continuousOn).smul he)

theorem spatial_response (h : Bounds S K N J G ξ k d) (hw : Admissible S W)
    (hξ : ContDiff ℝ m ξ) :
    Spatial S m (fun s x => (d.ν s * ξ x.1) • conv k (W s - d.Wb s) x) := by
  have hu := smear_jets h.kernel h.support (u := fun s : Icc 0 S => W s - d.Wb s)
    (hw.continuous.sub h.background.continuous) (fun s => hw.diff_le h.background s.property) m
  have hn : Continuous (fun s : Icc 0 S => d.ν s) :=
    h.amp.comp_continuous continuous_subtypeVal (fun s => s.property)
  have ha := ((CJets.param (E := Point) (n := m) hn).prod
    (CJets.constant (g := ξ ∘ Prod.fst) (hξ.comp contDiff_fst))).post_smooth
    (g := fun z : ℝ × ℝ => z.1 * z.2) (contDiff_fst.mul contDiff_snd)
  exact spatial_iff.mpr ((ha.prod hu).post_smooth
    (g := fun z : ℝ × Point => z.1 • z.2) (contDiff_fst.smul contDiff_snd))

theorem spatial_velocity (h : Bounds S K N J G ξ k d) (hw : Admissible S W)
    (hv : Spatial S m d.V) (hξ : ContDiff ℝ m ξ) :
    Spatial S m (velocity d.V d.ν ξ k d.Wb W) :=
  hv.add (h.spatial_response hw hξ)

theorem spatial_forcing (h : Bounds S K N J G ξ k d) (hw : Admissible S W)
    (hv : Spatial S m v) (hξ : ContDiff ℝ m ξ) :
    Spatial S m (forcing v d.ν ξ k (W-d.Wb)) :=
  hv.add (h.spatial_response hw hξ)

end Bounds

end GsqgSingular.EarlyProfile

