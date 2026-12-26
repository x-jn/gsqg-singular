/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/ExteriorPotential.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.CausalExterior
public import GsqgSingular.PVCommutator
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

@[expose] public section

/-!
# A physical stream function for the projected old field

The primitive is based at the origin of the actual closed square of (H3).
The singular exponent enters the bounds as D raised to -(α-1)/2.
The derivative estimates use only the jets of the input on this square.
-/

noncomputable section
open Set MeasureTheory Metric Filter Real
open scoped Topology ContDiff

namespace GsqgSingular.PreparedOld
open Causal.Exterior

variable {α D C d R : ℝ}

/-- The covector dual to the velocity via J. -/
def rotate : Point →L[ℝ] Point →L[ℝ] ℝ :=
  (StrongDual.smulRightL ℝ Point ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (StrongDual.smulRightL ℝ Point ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp] theorem rotate_apply (v u : Point) : rotate v u = u.1*v.2-u.2*v.1 := rfl

theorem rotate_norm (v : Point) : ‖rotate v‖ ≤ 2*‖v‖ := by
  change ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v.2 -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v.1‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_smulRight_apply,
    two_mul]
  exact add_le_add
    ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans
      (norm_snd_le v))
    ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans
      (norm_fst_le v))

variable (q : Class α D C d R)

def form (x : Point) := rotate (coord q [] x)

def formDeriv (x : Point) := rotate.comp (fderivWithin ℝ (coord q []) (box R) x)

theorem form_deriv (hR : 0 < R) (x : Point) (hx : x ∈ box R) :
    HasFDerivWithinAt (form q) (formDeriv q x) (box R) x :=
  rotate.hasFDerivAt.comp_hasFDerivWithinAt x
    ((coord_smooth hR q []).differentiableOn (by simp) x hx).hasFDerivWithinAt

/-- The closed-form identity is precisely the zero divergence of the jet. -/
theorem form_closed (hR : 0 < R) (x : Point) (hx : x ∈ box R) (u v : Point) :
    formDeriv q x u v = formDeriv q x v u := by
  have hd := coord_div hR q x hx
  rw [coord_derivative hR q _ _ hx,coord_derivative hR q _ _ hx] at hd
  simp only [one_smul,zero_smul,add_zero,zero_add] at hd
  simp only [formDeriv,ContinuousLinearMap.comp_apply,rotate_apply,
    coord_derivative hR q _ _ hx,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  linear_combination (v.1*u.2-u.1*v.2) * hd

/-- The primitive based at the origin. -/
def primitive (x : Point) := curveIntegral (form q) (.segment 0 x)

theorem formula (x : Point) :
    primitive q x =
      ∫ t in (0:ℝ)..1, x.1*(coord q [] (t • x)).2 - x.2*(coord q [] (t • x)).1 := by
  rw [primitive,curveIntegral_segment]
  simp [AffineMap.lineMap_apply,form]

theorem zero_mem (hR : 0 < R) : (0:Point) ∈ box R := mem_closedBall_self (by positivity)

theorem primitive_deriv (hR : 0 < R) (x : Point) (hx : x ∈ box R) :
    HasFDerivWithinAt (primitive q) (form q x) (box R) x :=
  (convex_closedBall _ _).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (form_deriv q hR) (fun z hz u _ v _ => form_closed q hR z hz u v) (zero_mem hR) hx

theorem primitive_smooth (hR : 0 < R) : ContDiffOn ℝ ∞ (primitive q) (box R) := by
  rw [contDiffOn_infty_iff_fderivWithin (unique_box hR)]
  refine ⟨fun x hx => (primitive_deriv q hR x hx).differentiableWithinAt,?_⟩
  exact (rotate.contDiff.comp_contDiffOn (coord_smooth hR q [])).congr
    (fun x hx => (primitive_deriv q hR x hx).fderivWithin (unique_box hR x hx))

theorem primitive_even (hR : 0 < R) (x : Point) (hx : x ∈ box R) :
    primitive q (-x) = primitive q x := by
  rw [formula,formula]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have ht' : t • x ∈ box R := by
    simpa [AffineMap.lineMap_apply] using
      (convex_closedBall _ _).lineMap_mem (zero_mem hR) hx ht
  dsimp only
  rw [smul_neg,coord_odd q _ ht']
  simp

theorem primitive_bound (hR : 0 < R) (x : Point) (hx : x ∈ box R) :
    |primitive q x| ≤ 4*R*fieldBounds α D C d 0 := by
  have h₀ : 0 ≤ fieldBounds α D C d 0 := (norm_nonneg _).trans
    ((PV.norm_le_radius _).trans (coord_bound q [] _ hx))
  rw [← Real.norm_eq_abs,primitive]
  calc
    _ ≤ 2*fieldBounds α D C d 0 * ‖x-0‖ := by
      apply norm_curveIntegral_segment_le
      intro z hz
      exact (rotate_norm _).trans (mul_le_mul_of_nonneg_left
        ((PV.norm_le_radius _).trans (coord_bound q [] z
          ((convex_closedBall _ _).segment_subset (zero_mem hR) hx hz))) (by norm_num))
    _ ≤ 2*fieldBounds α D C d 0 * (2*R) :=
      mul_le_mul_of_nonneg_left (by simpa using mem_closedBall_zero_iff.mp hx) (by positivity)
    _ = _ := by ring

section Derivatives

variable {x y : ℝ}

theorem box_nhds (hx : |x| < 2*R) (hy : |y| < 2*R) : box R ∈ 𝓝 (x,y) := by
  apply closedBall_mem_nhds_of_mem
  rw [mem_ball_zero_iff,Prod.norm_def]
  exact max_lt (by simpa using hx) (by simpa using hy)

theorem coord_at (hR : 0 < R) (w : List Bool) (hx : |x| < 2*R) (hy : |y| < 2*R) :
    HasFDerivAt (coord q w) (fderivWithin ℝ (coord q w) (box R) (x,y)) (x,y) :=
  (((coord_smooth hR q w).differentiableOn (by simp) _
    (mem_of_mem_nhds (box_nhds hx hy))).hasFDerivWithinAt).hasFDerivAt (box_nhds hx hy)

theorem coord_horizontal (hR : 0 < R) (w : List Bool) (L : Point →L[ℝ] ℝ)
    (i : ℕ) (hx : |x| < 2*R) (hy : |y| < 2*R) :
    iteratedDeriv i (fun t => L (coord q w (t,y))) x =
      L (coord q (List.replicate i false ++ w) (x,y)) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have he : iteratedDeriv i (fun t => L (coord q w (t,y))) =ᶠ[𝓝 x]
        fun t => L (coord q (List.replicate i false ++ w) (t,y)) :=
      (continuous_abs.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ ht => ih ht
    rw [iteratedDeriv_succ,he.deriv_eq]
    have h := L.hasFDerivAt.comp (x,y)
      (coord_at q hR (List.replicate i false ++ w) hx hy)
    have hh := h.comp_hasDerivAt_of_eq x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)) rfl
    simpa [Function.comp_def,coord_derivative hR q _ _ (mem_of_mem_nhds (box_nhds hx hy)),
      List.replicate_succ] using hh.deriv

theorem coord_vertical (hR : 0 < R) (w : List Bool) (L : Point →L[ℝ] ℝ)
    (i : ℕ) (hx : |x| < 2*R) (hy : |y| < 2*R) :
    iteratedDeriv i (fun t => L (coord q w (x,t))) y =
      L (coord q (List.replicate i true ++ w) (x,y)) := by
  induction i generalizing y with
  | zero => simp
  | succ i ih =>
    have he : iteratedDeriv i (fun t => L (coord q w (x,t))) =ᶠ[𝓝 y]
        fun t => L (coord q (List.replicate i true ++ w) (x,t)) :=
      (continuous_abs.continuousAt.eventually (gt_mem_nhds hy)).mono fun _ ht => ih ht
    rw [iteratedDeriv_succ,he.deriv_eq]
    have h := L.hasFDerivAt.comp (x,y)
      (coord_at q hR (List.replicate i true ++ w) hx hy)
    have hh := h.comp_hasDerivAt_of_eq y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)) rfl
    simpa [Function.comp_def,coord_derivative hR q _ _ (mem_of_mem_nhds (box_nhds hx hy)),
      List.replicate_succ] using hh.deriv

theorem primitive_at (hR : 0 < R) (hx : |x| < 2*R) (hy : |y| < 2*R) :
    HasFDerivAt (primitive q) (form q (x,y)) (x,y) :=
  (primitive_deriv q hR _ (mem_of_mem_nhds (box_nhds hx hy))).hasFDerivAt (box_nhds hx hy)

theorem primitive_dx (hR : 0 < R) (hx : |x| < 2*R) (hy : |y| < 2*R) :
    deriv (fun t => primitive q (t,y)) x = (coord q [] (x,y)).2 := by
  simpa [Function.comp_def,form] using ((primitive_at q hR hx hy).comp_hasDerivAt_of_eq x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)) rfl).deriv

theorem primitive_dy (hR : 0 < R) (hx : |x| < 2*R) (hy : |y| < 2*R) :
    deriv (fun t => primitive q (x,t)) y = -(coord q [] (x,y)).1 := by
  simpa [Function.comp_def,form] using ((primitive_at q hR hx hy).comp_hasDerivAt_of_eq y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)) rfl).deriv

def height (j : ℕ) (y x : ℝ) := iteratedDeriv j (fun v => primitive q (x,v)) y

theorem height_zero (y : ℝ) : height q 0 y = fun v => primitive q (v,y) := by
  funext x
  simp [height]

theorem height_pos (hR : 0 < R) (hx : |x| < 2*R) (hy : |y| < 2*R) (j : ℕ) :
    height q (j+1) y x = -(coord q (List.replicate j true) (x,y)).1 := by
  have he : deriv (fun v => primitive q (x,v)) =ᶠ[𝓝 y] fun v => -(coord q [] (x,v)).1 :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds hy)).mono
      fun _ ht => primitive_dy q hR hx ht
  rw [height,iteratedDeriv_succ',he.iteratedDeriv_eq,iteratedDeriv_fun_neg]
  simpa using congrArg Neg.neg
    (coord_vertical q hR [] (ContinuousLinearMap.fst ℝ ℝ ℝ) j hx hy)

theorem height_smooth (hR : 0 < R) (hx : |x| < 2*R) (hy : |y| < 2*R) (j : ℕ) :
    ContDiffAt ℝ ∞ (height q j y) x := by
  cases j with
  | zero =>
    rw [height_zero]
    have hc : ContDiffAt ℝ ∞ (fun t : ℝ => (t,y)) x := contDiffAt_id.prodMk contDiffAt_const
    have hs := ((primitive_smooth q hR).contDiffAt (box_nhds hx hy)).comp x hc
    exact hs
  | succ j =>
    have hc := (coord_smooth hR q (List.replicate j true)).contDiffAt (box_nhds hx hy)
    apply ((hc.comp x (contDiffAt_id.prodMk contDiffAt_const)).fst.neg).congr_of_eventuallyEq
    exact (continuous_abs.continuousAt.eventually (gt_mem_nhds hx)).mono
      fun _ ht => height_pos q hR ht hy j

theorem primitive_positive_order (hR : 0 < R) (hx : |x| < 2*R) (hy : |y| < 2*R)
    (i j : ℕ) (hij : 0 < i+j) :
    |iteratedDeriv i (height q j y) x| ≤ fieldBounds α D C d (i+j-1) := by
  have hm := mem_of_mem_nhds (box_nhds hx hy)
  cases j with
  | zero =>
    cases i with
    | zero => omega
    | succ i =>
      have he : deriv (fun t => primitive q (t,y)) =ᶠ[𝓝 x] fun t => (coord q [] (t,y)).2 :=
        (continuous_abs.continuousAt.eventually (gt_mem_nhds hx)).mono
          fun _ ht => primitive_dx q hR ht hy
      have hh := coord_horizontal q hR [] (ContinuousLinearMap.snd ℝ ℝ ℝ) i hx hy
      rw [List.append_nil] at hh
      change iteratedDeriv i (fun t => (coord q [] (t,y)).2) x =
        (coord q (List.replicate i false) (x,y)).2 at hh
      rw [height_zero,iteratedDeriv_succ',he.iteratedDeriv_eq,hh]
      simpa only [List.length_replicate,Real.norm_eq_abs,Nat.add_zero,Nat.add_sub_cancel] using
        (norm_snd_le _).trans ((PV.norm_le_radius _).trans
          (coord_bound q (List.replicate i false) _ hm))
  | succ j =>
    have he : height q (j+1) y =ᶠ[𝓝 x] fun t => -(coord q (List.replicate j true) (t,y)).1 :=
      (continuous_abs.continuousAt.eventually (gt_mem_nhds hx)).mono
        fun _ ht => height_pos q hR ht hy j
    have hh := coord_horizontal q hR (List.replicate j true) (ContinuousLinearMap.fst ℝ ℝ ℝ) i hx hy
    change iteratedDeriv i (fun t => (coord q (List.replicate j true) (t,y)).1) x =
      (coord q (List.replicate i false ++ List.replicate j true) (x,y)).1 at hh
    rw [he.iteratedDeriv_eq,iteratedDeriv_fun_neg,abs_neg,hh]
    simpa only [List.length_append,List.length_replicate,Real.norm_eq_abs,
      ← Nat.add_assoc,Nat.add_sub_cancel] using
      (norm_fst_le _).trans ((PV.norm_le_radius _).trans
        (coord_bound q (List.replicate i false ++ List.replicate j true) _ hm))

end Derivatives

section DerivativeBounds
variable {x y : ℝ}

theorem primitive_bound_all (hR : 0 < R) (hd : 0 < d) (hdR : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hx : |x| < 2*R) (hy : |y| < 2*R) (i j : ℕ) :
    |iteratedDeriv i (height q j y) x| ≤
      4 * C * (R * D^(-(α-1)/2)) * (C/d)^(i+j) * ((i+j).factorial : ℝ)^2 := by
  have hC₀ := zero_lt_one.trans_le hC
  rcases eq_zero_or_pos (i+j) with h|h
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    simp only [height,iteratedDeriv_zero,zero_add,pow_zero,mul_one,
      Nat.factorial_zero,Nat.cast_one,one_pow]
    exact (primitive_bound q hR _ (mem_of_mem_nhds (box_nhds hx hy))).trans_eq
      (by simp [fieldBounds]; ring)
  refine (primitive_positive_order q hR hx hy i j h).trans ?_
  generalize hn : i+j = n
  rw [hn] at h
  have hfac : ((n-1).factorial : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le n 1)
  rw [fieldBounds,Nat.sub_add_cancel h,div_pow]
  calc
    _ = d * D^(-(α-1)/2) * C^n / d^n * ((n-1).factorial : ℝ)^2 := by
      conv_rhs => rw [show d^n = d^(n-1) * d by rw [← pow_succ,Nat.sub_add_cancel h]]
      field_simp
    _ ≤ (4*C*R) * D^(-(α-1)/2) * C^n / d^n * (n.factorial : ℝ)^2 := by
      have : d ≤ 4*C*R := hdR.trans (le_mul_of_one_le_left hR.le (by linarith))
      gcongr
    _ = _ := by ring

end DerivativeBounds

/-- The derivative of the actual radial primitive, written in terms of the original
velocity and valid even at points on the boundary of the square. -/
theorem stream_gradient (hR : 0 < R) (x : Point) (hx : x ∈ box R) :
    (-(fderivWithin ℝ (primitive q) (box R) x (0,1)),
      fderivWithin ℝ (primitive q) (box R) x (1,0)) = coord q [] x := by
  rw [(primitive_deriv q hR _ hx).fderivWithin (unique_box hR x hx)]
  simp [form]

theorem stream_gradient_input {f : Point → Point} (hR : 0 < R)
    (hf : Admissible α D C d R f) (x : Point) (hx : x ∈ box R) :
    (-(fderivWithin ℝ (primitive (bundle hR hf)) (box R) x (0,1)),
      fderivWithin ℝ (primitive (bundle hR hf)) (box R) x (1,0)) = f x :=
  (stream_gradient _ hR x hx).trans (bundle_coord hR hf [] hx)

/-- The actual H3 input gives a continuous family of jets in the data
topology of the projection. This pointwise continuity is enough for the
Fourier integrals thanks to the common support and the derivative bounds. -/
theorem coord_continuous_at (w : List Bool) {z : Point} (hz : z ∈ box R) :
    Continuous (fun p : Class α D C d R => coord p w z) := by
  simp only [coord,rep_of_mem _ hz]
  exact decode.continuous.comp
    (((continuous_apply w).comp continuous_subtypeVal).eval_const (⟨z,hz⟩ : box R))

set_option maxHeartbeats 800000 in
theorem primitive_continuous (hR : 0 < R) {z : Point} (hz : z ∈ box R) :
    Continuous (fun p : Class α D C d R => primitive p z) := by
  let F := fun (p : Class α D C d R) (t : ℝ) => form p (t • z) z
  have he : (fun p : Class α D C d R => primitive p z) =
      (fun p => ∫ t in (0:ℝ)..1, F p t) := funext fun p => formula p z
  rw [he]
  have hm : MapsTo (fun t : ℝ => t • z) (Icc 0 1) (box R) := by
    intro t ht
    simpa [AffineMap.lineMap_apply] using
      (convex_closedBall _ _).lineMap_mem (zero_mem hR) hz ht
  refine intervalIntegral.continuous_of_dominated_interval (F := F)
    (bound := fun _ => 2*fieldBounds α D C d 0 * ‖z‖) ?_ ?_ intervalIntegrable_const ?_
  · intro p
    have h : ContinuousOn (fun t : ℝ => coord p [] (t • z)) (Icc 0 1) :=
      (coord_smooth hR p []).continuousOn.comp
        (continuous_id.smul continuous_const).continuousOn hm
    have h' : ContinuousOn (F p) (Icc 0 1) :=
      (rotate.continuous.comp_continuousOn h).clm_apply continuousOn_const
    rw [uIoc_of_le zero_le_one]
    exact (h'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro p
    filter_upwards with t
    rw [uIoc_of_le zero_le_one]
    intro ht
    exact ((form p (t • z)).le_opNorm z).trans (mul_le_mul_of_nonneg_right
      ((rotate_norm _).trans (mul_le_mul_of_nonneg_left ((PV.norm_le_radius _).trans
        (coord_bound p [] _ (hm (Ioc_subset_Icc_self ht)))) (by norm_num))) (norm_nonneg _))
  · filter_upwards with t
    rw [uIoc_of_le zero_le_one]
    intro ht
    exact (rotate.continuous.comp (coord_continuous_at [] (hm (Ioc_subset_Icc_self ht)))).clm_apply
      continuous_const

end GsqgSingular.PreparedOld
