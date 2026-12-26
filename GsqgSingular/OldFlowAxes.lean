/- Jianuo Xu, 2026. CC BY 4.0.
   The rotating frame follows Xu, Section 6, revision
   5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.OldFlowShear

@[expose] public section

/-!
# Moving axes for general absolutely continuous paths

These identities use the old frame, even when the matrix along a
trajectory differs from the central one. All times are physical times.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter Stretch MovingFrame
variable {T a b t K : ℝ} {M D A : ℝ → Mat} {w : ℝ → Point}

theorem dot_cont {x y : ℝ → Point} (hx : ContinuousOn x (Icc a b))
    (hy : ContinuousOn y (Icc a b)) :
    ContinuousOn (fun r => dot (x r) (y r)) (Icc a b) :=
  (hx.fst.mul hy.fst).add (hx.snd.mul hy.snd)

variable (F : Frame T M) (G : Frame T D)

theorem frame_g_ac (hab : a ≤ b) (ht : Icc a b ⊆ Icc 0 T) (hm : ContinuousOn M (Icc a b)) :
    AbsolutelyContinuousOnInterval F.g a b := by
  have he : ContinuousOn F.e (Icc a b) :=
    fun r hr => ((F.de r (ht hr)).mono ht).continuousWithinAt
  have hg : ContinuousOn F.g (Icc a b) :=
    fun r hr => ((F.dg r (ht hr)).mono ht).continuousWithinAt
  exact ac_of_deriv hab (fun r hr => (F.dg r (ht hr)).mono ht)
    ((dot_cont he (hm.clm_apply he)).mul hg)

theorem frame_e_ac (hab : a ≤ b) (ht : Icc a b ⊆ Icc 0 T) (hm : ContinuousOn M (Icc a b)) :
    AbsolutelyContinuousOnInterval F.e a b := by
  have he : ContinuousOn F.e (Icc a b) :=
    fun r hr => ((F.de r (ht hr)).mono ht).continuousWithinAt
  have hj := J.continuous.comp_continuousOn he
  exact ac_of_deriv hab (fun r hr => (F.de r (ht hr)).mono ht)
    ((dot_cont hj (hm.clm_apply he)).smul hj)

def axes (w : ℝ → Point) (t : ℝ) : Point := (F.g t)⁻¹ • transpose (F.e t) (w t)

theorem normE_transpose {e : Point} (he : dot e e = 1) (p : Point) :
    normE (transpose e p) = normE p := by
  simp only [normE,length,sq]
  exact congrArg Real.sqrt (transpose_dot he p p)

theorem normE_axes (ht : t ∈ Icc 0 T) (w : ℝ → Point) :
    F.g t * normE (axes F w t) = normE (w t) := by
  have hp := F.positive _ ht
  rw [axes,normE_smul,normE_transpose (F.unit _ ht),abs_of_pos (inv_pos.mpr hp),
    ← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

theorem mat_smul (r : ℝ) (A : Mat) (x : Point) : (r • A) x = r • A x := rfl
theorem mat_sub (A B : Mat) (x : Point) : (A-B) x = A x - B x := rfl
theorem mat_add (A B : Mat) (x : Point) : (A+B) x = A x + B x := rfl

theorem ac_transpose {e : ℝ → Point}
    (he : AbsolutelyContinuousOnInterval e a b) (hw : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun r => transpose (e r) (w r)) a b := by
  simp only [transpose_apply,dot,J_apply]
  exact ac_pair
    (((ac_fst he).fun_mul (ac_fst hw)).fun_add ((ac_snd he).fun_mul (ac_snd hw)))
    (((ac_snd he).neg.fun_mul (ac_fst hw)).fun_add ((ac_fst he).fun_mul (ac_snd hw)))

theorem ac_scale {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g a b)
    (hw : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun r => g r • w r) a b := by
  have he : (fun r => g r • w r) = fun r => (g r*(w r).1,g r*(w r).2) := by
    funext r
    ext <;> simp
  rw [he]
  exact ac_pair (hg.fun_mul (ac_fst hw)) (hg.fun_mul (ac_snd hw))

theorem ac_axes (hab : a ≤ b) (ht : Icc a b ⊆ Icc 0 T) (hm : ContinuousOn M (Icc a b))
    (hw : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (axes F w) a b := by
  have hg : AbsolutelyContinuousOnInterval (fun r => (F.g r)⁻¹) a b :=
    ac_smooth (f := fun y : ℝ => y⁻¹) (frame_g_ac F hab ht hm)
      (fun r hr => contDiffAt_id.inv (F.positive r (ht (by rwa [uIcc_of_le hab] at hr))).ne')
  have he := frame_e_ac F hab ht hm
  exact ac_scale hg (ac_transpose he hw)

theorem axes_deriv (ht : t ∈ Ioo 0 T) (hw : HasDerivAt w (A t (w t)) t) :
    HasDerivAt (axes F w) (relativeMatrix F (N := A) t (axes F w t)) t := by
  have he := Ioo_subset_Icc_self ht
  have hn := Icc_mem_nhds ht.1 ht.2
  have hf := (F.positive t he).ne'
  have htrans := transpose.hasFDerivAt.comp_hasDerivAt t ((F.de _ he).hasDerivAt hn)
  have hc := htrans.clm_apply hw
  apply ((((F.dg t he).hasDerivAt hn).inv hf).fun_smul hc).congr_deriv
  let q := F.g t
  change q⁻¹ • (transpose (omega (M t) (F.e t) • J (F.e t)) (w t) +
      transpose (F.e t) (A t (w t))) +
    (-(chi (M t) (F.e t) * q) / q ^ 2) • transpose (F.e t) (w t) = _
  unfold q
  simp only [relativeMatrix,axes,mat_sub,ContinuousLinearMap.comp_apply,
    mat_smul,ContinuousLinearMap.id_apply,map_smul,transpose_J,
    rotation_transpose (F.unit t he)]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,Prod.fst_neg,Prod.snd_neg,smul_eq_mul] <;> field_simp <;> ring

theorem axes_linear (hab : a ≤ b) (ht : Icc a b ⊆ Icc 0 T) (hm : ContinuousOn M (Icc a b))
    (hw : LinearPath A a b w) :
    LinearPath (relativeMatrix F (N := A)) a b (axes F w) := by
  refine ⟨ac_axes F hab ht hm hw.ac,?_⟩
  filter_upwards [hw.law,ae_interior 0 T] with r hr h' h
  exact axes_deriv F (h' (ht h)) (hr h)

theorem centre_linear (hab : a ≤ b) (ht : Icc a b ⊆ Icc 0 T)
    (hm : ContinuousOn M (Icc a b)) (hd : ContinuousOn D (Icc a b)) :
    LinearPath (relativeMatrix F (N := D)) a b (relative F G) :=
  axes_linear F (w := fun r => G.g r • G.e r) hab ht hm
    (LinearPath.of_classical hab hd fun _ hr => (G.first_column (ht hr)).mono ht)

/-- Restore the physical coordinates, without dividing by the unknown perturbation. -/
theorem compare_axes (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (h : normE (axes F w b) * normE (relative F G a) ≤
      K * normE (relative F G b) * normE (axes F w a)) :
    normE (w b) * G.g a ≤ K * G.g b * normE (w a) := by
  have hc (r : ℝ) (hr : r ∈ Icc 0 T) : G.g r = F.g r * normE (relative F G r) :=
    relative_length F G hr
  rw [hc a ha,hc b hb,← normE_axes F hb w,← normE_axes F ha w]
  linarith only [mul_le_mul_of_nonneg_left h
    (mul_nonneg (F.positive _ ha).le (F.positive _ hb).le)]

end GsqgSingular.OldFlow
end
