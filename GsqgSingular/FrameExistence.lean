/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/FrameExistence.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.MovingFrame
public import GsqgSingular.PropagatorIVP
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Matrix evolution for the strip frames (ou:fr2 and ou:frame)

Any continuous trace-free background matrix on the closed interval gives
a unique fundamental matrix there. Its determinant is one. In particular
the first column never vanishes, so its Euclidean length and direction
satisfy the required moving-frame equations on the entire interval.
-/

noncomputable section
namespace GsqgSingular.FrameExistence

open Set MeasureTheory GsqgSingular.MovingFrame GsqgSingular.FlowJacobian
open scoped NNReal ContDiff

variable {S t : ℝ} {M F : ℝ → Mat}

structure Fundamental (S : ℝ) (M F : ℝ → Mat) : Prop where
  initial : F 0 = ContinuousLinearMap.id ℝ Point
  deriv : ∀ r ∈ Icc 0 S, HasDerivWithinAt F ((M r).comp (F r)) (Icc 0 S) r

/-- Existence and uniqueness apply even before the trace-free condition. -/
theorem exists_unique (hS : 0 ≤ S) (hc : ContinuousOn M (Icc 0 S)) :
    ∃ F, Fundamental S M F ∧ ∀ G, Fundamental S M G → EqOn G F (Icc 0 S) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let v := fun t (A : Mat) => (M t).comp A
  have hl (r : ℝ) (hr : r ∈ Icc 0 S) : LipschitzWith K.toNNReal (v r) := by
    apply LipschitzWith.of_dist_le_mul
    intro A B
    rw [dist_eq_norm,dist_eq_norm]
    have he : v r A - v r B = (M r).comp (A-B) := by
      ext <;> simp [v]
    rw [he]
    exact ((M r).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right ((hK r hr).trans (Real.le_coe_toNNReal K)) (norm_nonneg _))
  obtain ⟨Y,hY,h₀⟩ := Propagator.curve_exists hl
    (fun _ => hc.clm_comp continuousOn_const) (left_mem_Icc.mpr hS)
    (ContinuousLinearMap.id ℝ Point)
  exact ⟨Y,⟨h₀,hY⟩,fun G hG => Propagator.curve_unique hl hG.deriv hY
    (left_mem_Icc.mpr hS) (hG.initial.trans h₀.symm)⟩

theorem Fundamental.column (h : Fundamental S M F) (ht : t ∈ Icc 0 S) (z : Point) :
    HasDerivWithinAt (fun s => F s z) (M t (F t z)) (Icc 0 S) t := by
  simpa using (h.deriv _ ht).clm_apply (hasDerivWithinAt_const _ _ z)

theorem wedge_trace {L : Mat} (hl : traceless L) (x y : Point) :
    wedge (L x) y + wedge x (L y) = 0 := by
  unfold traceless at hl
  rw [vector_components L x, vector_components L y]
  simp only [wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    eq_neg_of_add_eq_zero_left hl]
  ring

theorem Fundamental.det (h : Fundamental S M F) (hm : ∀ r ∈ Icc 0 S, traceless (M r))
    (ht : t ∈ Icc 0 S) : (F t).det = 1 := by
  have hz : (F 0).det = 1 := by
    rw [h.initial,det_eq]
    simp [wedge]
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    exact hz
  have sub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn (fun r => (F r).det) (Icc 0 t) := by
    have h₁ := (HasDerivWithinAt.continuousOn (fun r hr => h.column (t := r) hr (1,0))).mono sub
    have h₂ := (HasDerivWithinAt.continuousOn (fun r hr => h.column (t := r) hr (0,1))).mono sub
    simp only [det_eq]
    exact (h₁.fst.mul h₂.snd).sub (h₂.fst.mul h₁.snd)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt (fun s => (F s).det) 0 r := by
    have hr' := sub (Ioo_subset_Icc_self hr)
    have hs := Icc_mem_nhds hr.1 (hr.2.trans_le ht.2)
    have h' := wedge_derivative ((h.column hr' (1,0)).hasDerivAt hs)
      ((h.column hr' (0,1)).hasDerivAt hs)
    simp only [det_eq]
    exact h'.congr_deriv (wedge_trace (hm _ hr') _ _)
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hp hc hd
  rw [hz, sub_zero, eq_div_iff hp.ne', zero_mul] at he
  exact sub_eq_zero.mp he.symm

def length (p : Point) : ℝ := Real.sqrt (dot p p)

def axis (p : Point) : Point := (length p)⁻¹ • p

variable {p : Point}

theorem dot_pos (hp : p ≠ 0) : 0 < dot p p := by
  unfold dot
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := fun h => hp (Prod.ext hx h)
    rw [hx, zero_mul, zero_add]
    exact mul_self_pos.mpr hy
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx) (mul_self_nonneg _)

theorem length_pos (hp : p ≠ 0) : 0 < length p := Real.sqrt_pos.mpr (dot_pos hp)

theorem length_axis (hp : p ≠ 0) : length p • axis p = p :=
  smul_inv_smul₀ (length_pos hp).ne' p

theorem axis_unit (hp : p ≠ 0) : dot (axis p) (axis p) = 1 := by
  have he : dot (axis p) (axis p) = (length p)⁻¹ ^ 2 * dot p p := by
    simp only [axis,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he,inv_pow,length,Real.sq_sqrt (dot_pos hp).le,inv_mul_cancel₀ (dot_pos hp).ne']

theorem chi_column (hp : p ≠ 0) (L : Mat) :
    chi L (axis p) * length p = dot p (L p) / length p := by
  have he : chi L (axis p) = (length p)⁻¹ ^ 2 * dot p (L p) := by
    simp only [chi,axis,map_smul,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he]
  have := (length_pos hp).ne'
  field_simp

theorem column_eq (hp : p ≠ 0) (L : Mat) :
    L (axis p) = chi L (axis p) • axis p + omega L (axis p) • J (axis p) := by
  have he := rotation_transpose (axis_unit hp) (L (axis p))
  rw [transpose_apply,rotation_apply] at he
  refine he.symm.trans ?_
  ext <;> simp [chi,omega,J_apply] <;> ring

theorem length_deriv {P : ℝ → Point} {L : Mat} (hp : P t ≠ 0)
    (hd : HasDerivWithinAt P (L (P t)) (Icc 0 S) t) :
    HasDerivWithinAt (fun s => length (P s))
      (chi L (axis (P t)) * length (P t)) (Icc 0 S) t := by
  have h₁ : HasDerivWithinAt (fun s => (P s).1) (L (P t)).1 (Icc 0 S) t := by
    simpa using hd.hasFDerivWithinAt.fst.hasDerivWithinAt
  have h₂ : HasDerivWithinAt (fun s => (P s).2) (L (P t)).2 (Icc 0 S) t := by
    simpa using hd.hasFDerivWithinAt.snd.hasDerivWithinAt
  have hdot : HasDerivWithinAt (fun s => dot (P s) (P s)) (2 * dot (P t) (L (P t)))
      (Icc 0 S) t := by
    exact ((h₁.fun_mul h₁).fun_add (h₂.fun_mul h₂)).congr_deriv (by unfold dot; ring)
  apply (hdot.sqrt (dot_pos hp).ne').congr_deriv
  rw [chi_column hp]
  unfold length
  ring

theorem axis_deriv {P : ℝ → Point} {L : Mat} (hp : P t ≠ 0)
    (hd : HasDerivWithinAt P (L (P t)) (Icc 0 S) t) :
    HasDerivWithinAt (fun s => axis (P s))
      (omega L (axis (P t)) • J (axis (P t))) (Icc 0 S) t := by
  have hn := (length_pos hp).ne'
  apply (((length_deriv hp hd).inv hn).fun_smul hd).congr_deriv
  change (length (P t))⁻¹ • L (P t) +
    (-(chi L (axis (P t)) * length (P t)) / length (P t) ^ 2) • P t = _
  rw [← map_smul, show (length (P t))⁻¹ • P t = axis (P t) from rfl, column_eq hp]
  rw [show -(chi L (axis (P t)) * length (P t)) / length (P t) ^ 2 =
    -(chi L (axis (P t))) * (length (P t))⁻¹ by field_simp,
    mul_smul,neg_smul,show (length (P t))⁻¹ • P t = axis (P t) from rfl,add_comm,
    neg_add_cancel_left]

theorem Fundamental.first_ne (h : Fundamental S M F)
    (hm : ∀ r ∈ Icc 0 S, traceless (M r)) (ht : t ∈ Icc 0 S) :
    F t (1,0) ≠ 0 := by
  intro he
  have hd := h.det hm ht
  rw [det_eq, he] at hd
  simp [wedge] at hd

/-- Frame built from the actual first column. -/
def Fundamental.frame (h : Fundamental S M F) (hm : ∀ r ∈ Icc 0 S, traceless (M r)) :
    Frame S M where
  g t := length (F t (1,0))
  e t := axis (F t (1,0))
  g_zero := by simp [h.initial,length,dot]
  e_zero := by simp [h.initial,axis,length,dot]
  positive _ ht := length_pos (h.first_ne hm ht)
  unit _ ht := axis_unit (h.first_ne hm ht)
  trace := hm
  dg _ ht := length_deriv (h.first_ne hm ht) (h.column ht (1,0))
  de _ ht := axis_deriv (h.first_ne hm ht) (h.column ht (1,0))

theorem exists_frame (hS : 0 ≤ S) (hc : ContinuousOn M (Icc 0 S))
    (hm : ∀ r ∈ Icc 0 S, traceless (M r)) :
    ∃ F, Fundamental S M F ∧ (∀ r ∈ Icc 0 S, (F r).det = 1) ∧
      ∃ R : Frame S M, ∀ r ∈ Icc 0 S, R.g r = length (F r (1,0)) ∧
        R.e r = axis (F r (1,0)) ∧ R.g r • R.e r = F r (1,0) := by
  obtain ⟨Y,hY,_⟩ := exists_unique hS hc
  exact ⟨Y,hY,fun _ ht => hY.det hm ht,hY.frame hm,fun r hr =>
    ⟨rfl,rfl,length_axis (hY.first_ne hm hr)⟩⟩

/-- All frames satisfying the two evolution equations arise from the
same fundamental matrix, without any choice of argument of a vector. -/
theorem frame_eq (hc : ContinuousOn M (Icc 0 S)) (h : Fundamental S M F)
    (R : Frame S M) (ht : t ∈ Icc 0 S) :
    R.g t = length (F t (1,0)) ∧ R.e t = axis (F t (1,0)) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl (r : ℝ) (hr : r ∈ Icc 0 S) : LipschitzWith K.toNNReal (M r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact ((M r).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hK r hr).trans (Real.le_coe_toNNReal K)) (norm_nonneg _))
  have he : R.g t • R.e t = F t (1,0) :=
    Propagator.curve_unique (f := fun r => M r) (X := fun r => R.g r • R.e r)
      (Y := fun r => F r (1,0)) hl (fun _ hr => R.first_column hr)
      (fun _ hr => h.column hr _) (left_mem_Icc.mpr (ht.1.trans ht.2))
      (by simp [R.g_zero,R.e_zero,h.initial]) ht
  rw [← he, axis, length, R.column_length ht]
  exact ⟨rfl,(inv_smul_smul₀ (R.positive t ht).ne' (R.e t)).symm⟩

theorem Fundamental.continuous (h : Fundamental S M F) : ContinuousOn F (Icc 0 S) :=
  HasDerivWithinAt.continuousOn h.deriv

/-- Dependence on the background, using a uniform bound on just the
reference fundamental matrix. -/
theorem Fundamental.perturbation {N G : ℝ → Mat} {K D ε : ℝ}
    (hf : Fundamental S M F) (hg : Fundamental S N G)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (he : 0 ≤ ε)
    (hN : ∀ r ∈ Icc 0 S, ‖N r‖ ≤ K) (hF : ∀ r ∈ Icc 0 S, ‖F r‖ ≤ D)
    (hε : ∀ r ∈ Icc 0 S, dist (M r) (N r) ≤ ε)
    (ht : t ∈ Icc 0 S) : dist (F t) (G t) ≤ gronwallBound 0 K (ε * D) S := by
  let Z := fun r => F r - G r
  let V := fun r => (M r).comp (F r) - (N r).comp (G r)
  have hc : ContinuousOn Z (Icc 0 S) := hf.continuous.sub hg.continuous
  have hd (r : ℝ) (hr : r ∈ Ico 0 S) : HasDerivWithinAt Z (V r) (Ici r) r :=
    ((hf.deriv _ (Ico_subset_Icc_self hr)).fun_sub
      (hg.deriv _ (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hr)
  have hb (r : ℝ) (hr : r ∈ Ico 0 S) : ‖V r‖ ≤ K * ‖Z r‖ + ε * D := by
    have hr' := Ico_subset_Icc_self hr
    have hsplit : V r = (N r).comp (Z r) + (M r - N r).comp (F r) := by
      apply ContinuousLinearMap.ext
      intro y
      change M r (F r y) - N r (G r y) = N r (F r y - G r y) + (M r (F r y) - N r (F r y))
      rw [map_sub]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((N r).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_right (hN _ hr') (norm_nonneg _))
    · exact ((M r - N r).opNorm_comp_le _).trans
        (mul_le_mul (by simpa [dist_eq_norm] using hε r hr') (hF r hr') (norm_nonneg _) he)
  have h0 : ‖Z 0‖ ≤ 0 := by simp [Z,hf.initial,hg.initial]
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hd h0 hb t ht
  rw [sub_zero] at h
  rw [dist_eq_norm]
  exact h.trans (gronwallBound_mono le_rfl (mul_nonneg he hD) hK ht.2)

section Parameter

open Filter
open scoped Topology

variable {P : Type*} [TopologicalSpace P] {m y : P → ℝ → Mat}

/-- Joint continuity on any parameter space, with the first component
carrying the data and the second the time. -/
theorem fundamental_continuous (hy : ∀ p, Fundamental S (m p) (y p))
    (hm : Continuous fun p : P × Icc 0 S => m p.1 p.2) :
    Continuous fun p : P × Icc 0 S => y p.1 p.2 := by
  let W := (⟨_,hm⟩ : C(P × Icc 0 S,Mat)).curry
  rw [continuous_iff_continuousAt]
  rintro ⟨p,t⟩
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy p).continuous
  have hD0 := (norm_nonneg _).trans (hD _ t.property)
  let K := ‖W p‖ + 1
  have hK : 0 ≤ K := by unfold K; positivity
  let E := fun z : P × Icc 0 S => dist (W p) (W z.1)
  have hc : Continuous E := continuous_const.dist (W.continuous.comp continuous_fst)
  have hu : Continuous fun r : Icc 0 S => y p r :=
    continuousOn_iff_continuous_domRestrict.mp (hy p).continuous
  have hlim := (((gronwallBound_continuous_ε 0 K S).comp (hc.mul (continuous_const (y := D)))).add
    ((hu.comp continuous_snd).dist (continuous_const (y := y p t)))).tendsto (p,t)
  simp only [Function.comp_apply,Pi.mul_apply,Pi.add_apply,E,dist_self,zero_mul,gronwallBound_ε0_δ0,add_zero] at hlim
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  have hn : ∀ᶠ z : P × Icc 0 S in 𝓝 (p,t), E z < 1 :=
    (hc.tendsto (p,t)).eventually (gt_mem_nhds (show E (p,t) < 1 by simp [E]))
  filter_upwards [hn] with z hz
  refine (dist_triangle _ (y p z.2) _).trans (add_le_add ?_ le_rfl)
  rw [dist_comm]
  refine (hy p).perturbation (hy z.1) hK hD0 dist_nonneg ?_ hD ?_ z.2.property
  · intro r hr
    have hd : dist (m p r) (m z.1 r) ≤ E z :=
      ContinuousMap.dist_apply_le_dist (f := W p) (g := W z.1) ⟨r,hr⟩
    have hl : ‖m p r‖ ≤ ‖W p‖ := (W p).norm_coe_le_norm ⟨r,hr⟩
    rw [dist_comm,dist_eq_norm] at hd
    exact (norm_le_norm_sub_add (m z.1 r) (m p r)).trans
      ((add_le_add (hd.trans hz.le) hl).trans (le_of_eq (add_comm ..)))
  · intro r hr
    exact ContinuousMap.dist_apply_le_dist (f := W p) (g := W z.1) ⟨r,hr⟩

/-- The exact frame variables used in the admissible-data map depend
continuously on the parameter and on time. -/
structure ContinuousFrame (R : ∀ p, Frame S (m p)) : Prop where
  g : Continuous fun z : P × Icc 0 S => (R z.1).g z.2
  e : Continuous fun z : P × Icc 0 S => (R z.1).e z.2
  O : Continuous fun z : P × Icc 0 S => (R z.1).O z.2
  δ : ∀ w, Continuous fun z : P × Icc 0 S => (R z.1).δ w z.2
  chi : Continuous fun z : P × Icc 0 S => MovingFrame.chi (m z.1 z.2) ((R z.1).e z.2)
  omega : Continuous fun z : P × Icc 0 S => MovingFrame.omega (m z.1 z.2) ((R z.1).e z.2)
  shear : Continuous fun z : P × Icc 0 S => MovingFrame.shear (m z.1 z.2) ((R z.1).e z.2)

theorem dot_continuous {x z : P → Point} (hx : Continuous x) (hz : Continuous z) :
    Continuous (fun p => dot (x p) (z p)) :=
  (hx.fst.mul hz.fst).add (hx.snd.mul hz.snd)

theorem matrix_slice (hm : Continuous fun p : P × Icc 0 S => m p.1 p.2) (p : P) :
    ContinuousOn (m p) (Icc 0 S) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (hm.comp ((continuous_const (y := p)).prodMk continuous_id))

theorem frame_continuous (hS : 0 ≤ S)
    (hm : Continuous fun p : P × Icc 0 S => m p.1 p.2)
    (R : ∀ p, Frame S (m p)) : ContinuousFrame R := by
  choose Y hY _ using fun p => exists_unique hS (matrix_slice hm p)
  let X := fun z : P × Icc 0 S => Y z.1 z.2 (1,0)
  have hx : Continuous X := (fundamental_continuous hY hm).clm_apply continuous_const
  have hl : Continuous (fun z => length (X z)) := (dot_continuous hx hx).sqrt
  have he (z : P × Icc 0 S) := frame_eq (matrix_slice hm z.1) (hY z.1) (R z.1) z.2.property
  have hg : Continuous fun z : P × Icc 0 S => (R z.1).g z.2 :=
    hl.congr fun z => (he z).1.symm
  have hn (z : P × Icc 0 S) := ((R z.1).positive _ z.2.property).ne'
  have hd : Continuous fun z : P × Icc 0 S => (R z.1).e z.2 := by
    refine ((hg.inv₀ hn).smul hx).congr fun z => ?_
    change ((R z.1).g z.2)⁻¹ • X z = (R z.1).e z.2
    rw [(he z).1]
    exact (he z).2.symm
  have hj := J.continuous.comp hd
  have hω := dot_continuous hj (hm.clm_apply hd)
  exact ⟨hg,hd,rotation.continuous.comp hd,fun _ => continuous_const.div hg hn,
    dot_continuous hd (hm.clm_apply hd), hω,
    (dot_continuous hd (hm.clm_apply hj)).add hω⟩

end Parameter
end GsqgSingular.FrameExistence
