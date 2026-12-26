/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/MovingFrame.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.FlowJacobian
public import GsqgSingular.JointSmooth

@[expose] public section

/-!
# The strip frame and the transport identity in ou:frame

The moving axes are Euclidean orthonormal vectors in the physical plane.
All derivatives along time are taken within the closed interval. The
rotating frame is kept separate from the physical flow, so that the
latter can be used directly in the area estimates of ou:C3.
-/

noncomputable section
namespace GsqgSingular.MovingFrame

open MeasureTheory Filter Set GsqgSingular.TorusFlow
open scoped ContDiff Topology

abbrev Mat := Point →L[ℝ] Point

def J : Mat :=
  (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem J_apply (x : Point) : J x = (-x.2,x.1) := rfl

def dot (x y : Point) : ℝ := x.1 * y.1 + x.2 * y.2

def rotation : Point →L[ℝ] Mat :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Point) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight J

def transpose : Point →L[ℝ] Mat :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Point) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight J

theorem rotation_apply (e z : Point) :
    rotation e z = (e.1*z.1-e.2*z.2,e.1*z.2+e.2*z.1) := by
  change e.1 • z + e.2 • J z = _
  ext <;> simp [J_apply]
  ring

theorem transpose_apply (e z : Point) :
    transpose e z = (dot e z, dot (J e) z) := by
  change e.1 • z - e.2 • J z = _
  ext <;> simp [dot,J_apply]
  ring

theorem rotation_det {e : Point} (he : dot e e = 1) : (rotation e).det = 1 := by
  rw [FlowJacobian.det_eq, rotation_apply, rotation_apply]
  simp [FlowJacobian.wedge]
  unfold dot at he
  linarith

theorem transpose_rotation {e : Point} (he : dot e e = 1) (x : Point) :
    transpose e (rotation e x) = x := by
  rw [transpose_apply,rotation_apply]
  unfold dot at he
  ext <;> simp [dot,J_apply] <;>
    linarith only [congrArg (fun r : ℝ => r*x.1) he, congrArg (fun r : ℝ => r*x.2) he]

theorem rotation_transpose {e : Point} (he : dot e e = 1) (x : Point) :
    rotation e (transpose e x) = x := by
  rw [rotation_apply,transpose_apply]
  unfold dot at he
  ext <;> simp [dot,J_apply] <;>
    linarith only [congrArg (fun r : ℝ => r*x.1) he, congrArg (fun r : ℝ => r*x.2) he]

theorem rotation_J (e : Point) : rotation (J e) = (rotation e).comp J := by
  apply ContinuousLinearMap.ext
  intro z
  rw [ContinuousLinearMap.comp_apply,rotation_apply,rotation_apply,J_apply,J_apply]
  ext <;> simp <;> ring

def traceless (M : Mat) : Prop := (M (1,0)).1 + (M (0,1)).2 = 0

def chi (M : Mat) (e : Point) : ℝ := dot e (M e)

def omega (M : Mat) (e : Point) : ℝ := dot (J e) (M e)

def shear (M : Mat) (e : Point) : ℝ := dot e (M (J e)) + omega M e

theorem trace_relation {M : Mat} (hm : traceless M) (e : Point) :
    dot (J e) (M (J e)) = -chi M e := by
  rw [chi, FlowJacobian.vector_components M (J e), FlowJacobian.vector_components M e]
  unfold traceless at hm
  simp only [dot, J_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, eq_neg_of_add_eq_zero_left hm]
  ring

/-- The matrix of the background gradient in the moving frame. -/
theorem conjugation {M : Mat} (hm : traceless M) (e x : Point) :
    transpose e (M (rotation e x)) =
      (chi M e*x.1 + (shear M e - omega M e)*x.2, omega M e*x.1 - chi M e*x.2) := by
  have he : rotation e x = x.1 • e + x.2 • J e := by
    rw [rotation_apply]
    ext <;> simp [J_apply] <;> ring
  rw [he,map_add,map_smul,map_smul,map_add,map_smul,map_smul,transpose_apply,transpose_apply,
    trace_relation hm]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, shear, chi, omega] <;> ring

/-- Variables attached to the first column of the matrix solution. -/
structure Frame (S : ℝ) (M : ℝ → Mat) where
  g : ℝ → ℝ
  e : ℝ → Point
  g_zero : g 0 = 1
  e_zero : e 0 = (1,0)
  positive : ∀ r ∈ Icc 0 S, 0 < g r
  unit : ∀ r ∈ Icc 0 S, dot (e r) (e r) = 1
  trace : ∀ r ∈ Icc 0 S, traceless (M r)
  dg : ∀ r ∈ Icc 0 S, HasDerivWithinAt g (chi (M r) (e r) * g r) (Icc 0 S) r
  de : ∀ r ∈ Icc 0 S, HasDerivWithinAt e (omega (M r) (e r) • J (e r)) (Icc 0 S) r

namespace Frame

variable {S t w : ℝ} {M : ℝ → Mat} (F : Frame S M)

def δ (w : ℝ) (t : ℝ) : ℝ := w / F.g t

def O (t : ℝ) : Mat := rotation (F.e t)

def A (w : ℝ) (t : ℝ) : Mat := F.δ w t • F.O t

def B (w : ℝ) (t : ℝ) : Mat := (F.δ w t)⁻¹ • transpose (F.e t)

def dA (w : ℝ) (t : ℝ) : Mat :=
  F.δ w t • (omega (M t) (F.e t) • (F.O t).comp J) +
    (-(chi (M t) (F.e t)) * F.δ w t) • F.O t

def drift (t : ℝ) (x : Point) : Point :=
  (2 * chi (M t) (F.e t) * x.1 + shear (M t) (F.e t) * x.2,0)

def residual (w : ℝ) (u : Velocity) (t : ℝ) (x : Point) : Point :=
  F.B w t (u t (F.A w t x) - M t (F.A w t x))

theorem δ_pos (hw : 0 < w) (ht : t ∈ Icc 0 S) : 0 < F.δ w t :=
  div_pos hw (F.positive _ ht)

theorem dδ (w : ℝ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (F.δ w) (-(chi (M t) (F.e t)) * F.δ w t) (Icc 0 S) t := by
  have hn := (F.positive _ ht).ne'
  exact ((hasDerivWithinAt_const t (Icc 0 S) w).fun_div (F.dg _ ht) hn).congr_deriv (by
    unfold δ
    field_simp
    ring)

theorem dO (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt F.O (omega (M t) (F.e t) • (F.O t).comp J) (Icc 0 S) t := by
  have hd := rotation.hasFDerivAt.comp_hasDerivWithinAt t (F.de _ ht)
  rw [map_smul, rotation_J] at hd
  exact hd

theorem A_deriv (w : ℝ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (F.A w) (F.dA w t) (Icc 0 S) t :=
  (F.dδ w ht).fun_smul (F.dO ht)

theorem B_diff (hw : 0 < w) (ht : t ∈ Icc 0 S) :
    DifferentiableWithinAt ℝ (F.B w) (Icc 0 S) t :=
  (((F.dδ w ht).inv (F.δ_pos hw ht).ne').fun_smul
    (transpose.hasFDerivAt.comp_hasDerivWithinAt t (F.de _ ht))).differentiableWithinAt

theorem B_A (hw : 0 < w) (ht : t ∈ Icc 0 S) (x : Point) :
    F.B w t (F.A w t x) = x := by
  change (F.δ w t)⁻¹ • transpose (F.e t) (F.δ w t • rotation (F.e t) x) = x
  rw [map_smul, transpose_rotation (F.unit t ht),
    inv_smul_smul₀ (F.δ_pos hw ht).ne']

theorem A_B (hw : 0 < w) (ht : t ∈ Icc 0 S) (x : Point) :
    F.A w t (F.B w t x) = x := by
  change F.δ w t • rotation (F.e t) ((F.δ w t)⁻¹ • transpose (F.e t) x) = x
  rw [map_smul, rotation_transpose (F.unit t ht),
    smul_inv_smul₀ (F.δ_pos hw ht).ne']

theorem O_zero : F.O 0 = ContinuousLinearMap.id ℝ Point := by
  apply ContinuousLinearMap.ext
  intro x
  simp [O,F.e_zero,rotation_apply]

theorem A_zero (w : ℝ) (x : Point) : F.A w 0 x = w • x := by
  change F.δ w 0 • F.O 0 x = _
  rw [F.O_zero]
  simp [δ,F.g_zero]

theorem O_det (ht : t ∈ Icc 0 S) : (F.O t).det = 1 := rotation_det (F.unit _ ht)

theorem column_eq (ht : t ∈ Icc 0 S) :
    M t (F.e t) = chi (M t) (F.e t) • F.e t + omega (M t) (F.e t) • J (F.e t) := by
  have he := rotation_transpose (F.unit _ ht) (M t (F.e t))
  rw [transpose_apply,rotation_apply] at he
  refine he.symm.trans ?_
  ext <;> simp [chi,omega,J_apply] <;> ring

/-- The pair of moving-frame ODEs recovers the first column of the
fundamental matrix. -/
theorem first_column (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => F.g s • F.e s)
      (M t (F.g t • F.e t)) (Icc 0 S) t := by
  apply ((F.dg _ ht).fun_smul (F.de _ ht)).congr_deriv
  rw [map_smul,F.column_eq ht,smul_add,← mul_smul,← mul_smul,mul_comm (F.g t)
    (chi _ _),add_comm]

theorem column_length (ht : t ∈ Icc 0 S) :
    Real.sqrt (dot (F.g t • F.e t) (F.g t • F.e t)) = F.g t := by
  have he : dot (F.g t • F.e t) (F.g t • F.e t) = F.g t ^ 2 * dot (F.e t) (F.e t) := by
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he,F.unit t ht,mul_one,Real.sqrt_sq (F.positive _ ht).le]

theorem velocity_identity (w : ℝ) (ht : t ∈ Icc 0 S) (x : Point) :
    F.dA w t x + F.A w t (F.drift t x) = M t (F.A w t x) := by
  have he := rotation_transpose (F.unit _ ht) (M t (F.O t x))
  unfold O at he
  rw [conjugation (F.trace _ ht)] at he
  change (F.δ w t • (omega (M t) (F.e t) • F.O t (J x)) +
    (-(chi (M t) (F.e t)) * F.δ w t) • F.O t x) + F.δ w t • F.O t (F.drift t x) =
    M t (F.δ w t • F.O t x)
  unfold O
  rw [map_smul, ← he, mul_smul, smul_comm (-(chi _ _)), ← smul_add, ← smul_add,
    ← map_smul (rotation (F.e t)), ← map_smul (rotation (F.e t)), ← map_add, ← map_add]
  congr 2
  ext <;> simp [J_apply,drift] <;> ring

theorem velocity_residual (hw : 0 < w) (ht : t ∈ Icc 0 S) (u : Velocity) (x : Point) :
    F.dA w t x + F.A w t (F.drift t x + F.residual w u t x) = u t (F.A w t x) := by
  rw [map_add, ← add_assoc, F.velocity_identity w ht, residual, F.A_B hw ht, add_sub_cancel]

/-- The first assertion of ou:frame. The point in strip coordinates is
obtained by the inverse frame, for an arbitrary physical trajectory. -/
theorem trajectory {u : Velocity} {z : ℝ → Point} (hS : 0 < S)
    (hw : 0 < w) (hz : Trajectory S u z) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => F.B w r (z r))
      (F.drift t (F.B w t (z t)) + F.residual w u t (F.B w t (z t))) (Icc 0 S) t := by
  let y := fun r => F.B w r (z r)
  have hy : DifferentiableWithinAt ℝ y (Icc 0 S) t :=
    (F.B_diff hw ht).clm_apply (hz _ ht).differentiableWithinAt
  have he := (F.A_deriv w ht).clm_apply hy.hasDerivWithinAt
  have he' : HasDerivWithinAt z (F.dA w t (y t) + F.A w t (derivWithin y (Icc 0 S) t))
      (Icc 0 S) t := he.congr_of_mem (fun r hr => (F.A_B hw hr _).symm) ht
  have hid := F.velocity_residual hw ht u (y t)
  have ht' : F.A w t (y t) = z t := F.A_B hw ht _
  rw [ht'] at hid
  have hu := uniqueDiffOn_Icc hS _ ht
  have hd := (he'.derivWithin hu).symm.trans ((hz _ ht).derivWithin hu)
  have hm := add_left_cancel (hd.trans hid.symm)
  apply hy.hasDerivWithinAt.congr_deriv
  exact (F.B_A hw ht _).symm.trans ((congrArg (F.B w t) hm).trans (F.B_A hw ht _))

/-- Pullback of a scalar into the strip coordinates. -/
def pull (w : ℝ) (f : Path) : Path := fun r x => f r (F.A w r x)

set_option maxHeartbeats 500000 in
/-- The second assertion of ou:frame, with a one-sided time derivative at
either endpoint. The space-time scalar only needs a first derivative. -/
theorem transport {f : Path} (hS : 0 < S) (hw : 0 < w) (ht : t ∈ Icc 0 S) (u : Velocity)
    (x : Point) (hf : DifferentiableWithinAt ℝ f.uncurry
      (JointSmooth.slab S) (t,F.A w t x)) :
    derivWithin (fun s => F.pull w f s x) (Icc 0 S) t +
      fderiv ℝ (F.pull w f t) x (F.drift t x + F.residual w u t x) =
    derivWithin (fun s => f s (F.A w t x)) (Icc 0 S) t +
      fderiv ℝ (f t) (F.A w t x) (u t (F.A w t x)) := by
  let D := fderivWithin ℝ f.uncurry (JointSmooth.slab S) (t,F.A w t x)
  have hD : HasFDerivWithinAt f.uncurry D (JointSmooth.slab S) (t,F.A w t x) :=
    hf.hasFDerivWithinAt
  have hu := uniqueDiffOn_Icc hS _ ht
  have ht₁ : HasDerivWithinAt (fun r => f r (F.A w t x)) (D (1,0)) (Icc 0 S) t :=
    hD.comp_hasDerivWithinAt (l := f.uncurry) (l' := D) (t := JointSmooth.slab S) t
      ((hasDerivWithinAt_id t (Icc 0 S)).prodMk
        (hasDerivWithinAt_const t (Icc 0 S) (F.A w t x))) (fun _ hr => ⟨hr,trivial⟩)
  have hs₁ : HasFDerivAt (f t)
      (D.comp ((0 : Point →L[ℝ] ℝ).prod (.id ℝ Point))) (F.A w t x) :=
    hD.comp_hasFDerivAt (F.A w t x)
      ((hasFDerivAt_const (𝕜 := ℝ) t _).prodMk (hasFDerivAt_id (𝕜 := ℝ) _))
      (Eventually.of_forall fun _ => ⟨ht, trivial⟩)
  have hA : HasDerivWithinAt (fun r => F.A w r x) (F.dA w t x) (Icc 0 S) t := by
    simpa using (F.A_deriv w ht).clm_apply (hasDerivWithinAt_const _ _ x)
  have ht₂ : HasDerivWithinAt (fun r => F.pull w f r x) (D (1,F.dA w t x)) (Icc 0 S) t :=
    hD.comp_hasDerivWithinAt (l := f.uncurry) (l' := D) (t := JointSmooth.slab S) t
      ((hasDerivWithinAt_id t (Icc 0 S)).prodMk hA) (fun _ hr => ⟨hr,trivial⟩)
  have hs₂ : HasFDerivAt (F.pull w f t)
      (D.comp ((0 : Point →L[ℝ] ℝ).prod (F.A w t))) x :=
    hs₁.comp x (F.A w t).hasFDerivAt
  rw [ht₁.derivWithin hu,ht₂.derivWithin hu,hs₁.fderiv,hs₂.fderiv]
  change D (1,F.dA w t x) + D (0,F.A w t (F.drift t x + F.residual w u t x)) =
    D (1,0) + D (0,u t (F.A w t x))
  rw [← map_add,← map_add]
  congr 1
  exact Prod.ext rfl (by simp only [Prod.snd_add,zero_add,F.velocity_residual hw ht u x])

end Frame
end GsqgSingular.MovingFrame
