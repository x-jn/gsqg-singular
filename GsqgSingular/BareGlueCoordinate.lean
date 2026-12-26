/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueClock
public import GsqgSingular.BareGlueInteraction
public import GsqgSingular.EarlyKernelSpatial
public import GsqgSingular.OldFieldScale

@[expose] public section

/-!
# The physical and local equations on the same moving chart

The two closed-piece times need not start at zero in the common
clock. Both the scalar derivative and the principal-value velocity
are transformed, keeping the exact coefficient and orientation.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology Real
namespace GsqgSingular.BareGlue
open MovingFrame
open EarlyProfile (Spatial)
open EarlyKernel (Kd Kd_spatial)
open GlobalEnergy (factor shift_mem)
open PV.Convolution (squareVelocity)

variable {T S t τ w α d a : ℝ} {M : ℝ → Mat} {n : ℕ}
variable {F : Frame S M} {f p : Field} {U Y : Point → Point}

def inverseRate (F : Frame S M) (w t : ℝ) : Mat :=
  -((F.B w t).comp ((F.dA w t).comp (F.B w t)))

theorem forward_chart (F : Frame S M) (hM : ContinuousOn M (Icc 0 S)) (w : ℝ) :
    Chart S (F.A w) (F.dA w) := by
  refine ⟨fun s hs => (F.A_deriv w hs).continuousWithinAt,?_,?_⟩
  · have hc : ContinuousOn (F.δ w) (Icc 0 S) := fun _ hs => (F.dδ w hs).continuousWithinAt
    have he : ContinuousOn F.e (Icc 0 S) := fun _ hs => (F.de _ hs).continuousWithinAt
    have ho : ContinuousOn F.O (Icc 0 S) := fun _ hs => (F.dO hs).continuousWithinAt
    have hj := J.continuous.comp_continuousOn he
    have hv := hM.clm_apply he
    have hχ : ContinuousOn (fun s => chi (M s) (F.e s)) (Icc 0 S) :=
      (he.fst.mul hv.fst).add (he.snd.mul hv.snd)
    have hω : ContinuousOn (fun s => omega (M s) (F.e s)) (Icc 0 S) :=
      (hj.fst.mul hv.fst).add (hj.snd.mul hv.snd)
    exact (hc.smul (hω.smul (ho.clm_comp continuousOn_const))).add
      ((hχ.neg.mul hc).smul ho)
  · intro x s hs
    simpa using! (F.A_deriv w hs).clm_apply (hasDerivWithinAt_const s (Icc 0 S) x)

theorem inverse_chart (F : Frame S M) (hM : ContinuousOn M (Icc 0 S))
    (hS : 0 < S) (hw : 0 < w) : Chart S (F.B w) (inverseRate F w) := by
  have hc : ContinuousOn (F.B w) (Icc 0 S) := fun _ hs => (F.B_diff hw hs).continuousWithinAt
  have hd := (forward_chart F hM w).2.1
  refine ⟨hc,(hc.clm_comp (hd.clm_comp hc)).neg,?_⟩
  intro x s hs
  have hx : TorusFlow.Trajectory S 0 (fun _ => x) :=
    fun _ _ => hasDerivWithinAt_const _ _ x
  have h := F.trajectory hS hw hx hs
  have he : F.A w s (F.drift s (F.B w s x) + F.residual w 0 s (F.B w s x)) =
      -(F.dA w s (F.B w s x)) := by
    rw [eq_neg_iff_add_eq_zero,add_comm]
    exact F.velocity_residual hw hs 0 (F.B w s x)
  apply h.congr_deriv
  exact (F.B_A hw hs _).symm.trans ((congrArg (F.B w s) he).trans (map_neg _ _))

/-- The compact contribution of younger layers is Y. It is kept
separate from the outer field U in every occurrence of the equation. -/
def actual (α r a : ℝ) (e : Point) (U Y : Point → Point) (f p : Field) : Field :=
  p + advect (U + a • squareVelocity α r (transpose e) f + Y) f

def wind (F : Frame S M) (w : ℝ) (u : Velocity) (s : ℝ) :=
  F.drift s + F.residual w u s

def normal (F : Frame S M) (w s : ℝ) (Y : Point → Point) :=
  ⇑(F.B w s) ∘ Y ∘ ⇑(F.A w s)

theorem normal_square (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hw : 0 < w) (ht : t ∈ Icc 0 S) (hf : ContDiff ℝ 1 f) :
    normal F w t (squareVelocity α (F.δ w t*d) (transpose (F.e t)) f) =
      (F.δ w t)^(-α) • Kd α d (f ∘ F.A w t) := by
  have h := OldField.scaled_square ha hb (F.δ_pos hw ht) hd (F.unit _ ht) hf
  funext x
  have hh := congrFun h x
  rw [OldField.scaled,show ∀ x, (0:Mat) x = 0 from fun _ => rfl,sub_zero] at hh
  exact hh

theorem push_square (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hw : 0 < w) (ht : t ∈ Icc 0 S) (hf : ContDiff ℝ 1 f) (a : ℝ) (x : Point) :
    F.A w t ((factor α a (F.δ w t) • Kd α d (f ∘ F.A w t)) x) =
      (a • squareVelocity α (F.δ w t*d) (transpose (F.e t)) f) (F.A w t x) := by
  rw [factor, mul_smul, ← normal_square F ha hb hd hw ht hf, Pi.smul_apply,
    map_smul, normal, Function.comp_apply, F.A_B hw ht]
  rfl

theorem push_velocity (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hw : 0 < w) (ht : t ∈ Icc 0 S) (hf : ContDiff ℝ 1 f)
    (a : ℝ) (u : Velocity) (Y : Point → Point) (x : Point) :
    F.dA w t x + F.A w t
      ((wind F w u t + normal F w t Y +
        factor α a (F.δ w t) • Kd α d (f ∘ F.A w t)) x) =
      (u t + a • squareVelocity α (F.δ w t*d) (transpose (F.e t)) f + Y)
        (F.A w t x) := by
  have he : F.A w t (normal F w t Y x) = Y (F.A w t x) := F.A_B hw ht _
  simp only [Pi.add_apply, map_add, he, push_square F ha hb hd hw ht hf a]
  rw [← add_assoc, ← add_assoc]
  change F.dA w t x + F.A w t (F.drift t x + F.residual w u t x) + _ + _ = _
  rw [F.velocity_residual hw ht]
  abel

/-- Exact pullback of the physical residual, with a nonperiodic
representative admitted for the scalar in this calculation. -/
theorem actual_frame (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hw : 0 < w) (ht : t ∈ Icc 0 S) (hf : ContDiff ℝ 1 f)
    (a : ℝ) (u : Velocity) (Y : Point → Point) (p : Field) :
    actual α (F.δ w t*d) a (F.e t) (u t) Y f p ∘ F.A w t =
      material α d (factor α a (F.δ w t)) (wind F w u t + normal F w t Y)
        (f ∘ F.A w t) (pullRate (F.A w t) (F.dA w t) f p) := by
  funext x
  let V := wind F w u t + normal F w t Y +
    factor α a (F.δ w t) • Kd α d (f ∘ F.A w t)
  change p (F.A w t x) + fderiv ℝ f (F.A w t x)
      ((u t + a • squareVelocity α (F.δ w t*d) (transpose (F.e t)) f + Y)
        (F.A w t x)) =
    p (F.A w t x) + fderiv ℝ f (F.A w t x) (F.dA w t x) +
      fderiv ℝ (f ∘ F.A w t) x (V x)
  rw [← push_velocity F ha hb hd hw ht hf a u Y x, map_add,
    fderiv_comp _ (hf.differentiable (by simp) _) (F.A w t).differentiableAt,
    (F.A w t).fderiv,ContinuousLinearMap.comp_apply,← add_assoc]

theorem actual_bare (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hw : 0 < w) (ht : t ∈ Icc 0 S) (hf : ContDiff ℝ 1 f)
    (a : ℝ) (u : Velocity) (p : Field) :
    actual α (F.δ w t*d) a (F.e t) (u t) 0 f p ∘ F.A w t =
      material α d (factor α a (F.δ w t)) (wind F w u t)
        (f ∘ F.A w t) (pullRate (F.A w t) (F.dA w t) f p) := by
  have hz : normal F w t 0 = 0 := funext fun _ => map_zero _
  rw [actual_frame F ha hb hd hw ht hf, hz, add_zero]

theorem square_recover (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hw : 0 < w) (ht : t ∈ Icc 0 S) (hf : ContDiff ℝ 1 f) :
    squareVelocity α (F.δ w t*d) (transpose (F.e t)) f =
      ⇑(F.A w t) ∘ ((F.δ w t)^(-α) • Kd α d (f ∘ F.A w t)) ∘ ⇑(F.B w t) := by
  rw [← normal_square F ha hb hd hw ht hf]
  funext x
  simp only [normal, Function.comp_apply,F.A_B hw ht]

theorem square_spatial (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hw : 0 < w) (hτ : 0 ≤ τ) (hT : T+τ ≤ S) {u : Path}
    (hu : Spatial T (n+1) u) :
    Spatial T n (fun s => squareVelocity α (F.δ w (s+τ)*d)
      (transpose (F.e (s+τ))) (u s)) := by
  have hc : ContinuousOn (fun s => s+τ) (Icc 0 T) := continuousOn_id.add continuousOn_const
  have hA : ContinuousOn (F.A w) (Icc 0 S) := fun _ hs => (F.A_deriv _ hs).continuousWithinAt
  have hB : ContinuousOn (F.B w) (Icc 0 S) := fun _ hs => (F.B_diff hw hs).continuousWithinAt
  have hδ : ContinuousOn (F.δ w) (Icc 0 S) := fun _ hs => (F.dδ _ hs).continuousWithinAt
  have lp := hA.comp hc (shift_mem hτ hT)
  have li := hB.comp hc (shift_mem hτ hT)
  have hpow := (hδ.rpow_const (p := -α)
    (fun _ hs => Or.inl (F.δ_pos hw hs).ne')).comp hc (shift_mem hτ hT)
  have hk := Kd_spatial ha hb hd (spatial_comp hu (spatial_linear lp (n+1)))
  have hs := spatial_comp (spatial_linear lp n)
    (spatial_comp (spatial_smul hk hpow) (spatial_linear li n))
  refine spatial_congr hs ?_
  intro s ht
  exact (square_recover F ha hb hd hw (shift_mem hτ hT ht)
    ((hu.1 s ht).of_le (by simp))).symm

theorem actual_spatial (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hw : 0 < w) (hτ : 0 ≤ τ) (hT : T+τ ≤ S)
    {u p : Path} {U Y : Velocity} (hu : Track T n u p)
    (hU : Spatial T n U) (hY : Spatial T n Y) (a : ℝ) :
    Spatial T n (fun s => actual α (F.δ w (s+τ)*d) a (F.e (s+τ))
      (U s) (Y s) (u s) (p s)) := by
  have hK := square_spatial F ha hb hd hw hτ hT hu.1
  have hx := (hU.add (spatial_smul hK (continuousOn_const (c := a)))).add hY
  exact hu.2.1.add (spatial_apply hu.1.deriv hx)

theorem square_periodic (hf : Periodic f) (α d : ℝ) (O : Mat) :
    Periodic (squareVelocity α d O f) := by
  intro x k
  have h (K : Field) : PV.Convolution.action K f (x + lattice k) =
      PV.Convolution.action K f x := by
    unfold PV.Convolution.action
    simp only [add_sub_right_comm x (lattice k),hf _ k]
  exact Prod.ext (h _) (h _)

theorem actual_periodic (hf : Periodic f) (hp : Periodic p)
    (hU : Periodic U) (hY : Periodic Y) (α r a : ℝ) (e : Point) :
    Periodic (actual α r a e U Y f p) := by
  intro x k
  simp only [actual,advect,Pi.add_apply, Pi.smul_apply,hp x k,Quotient.periodic_fderiv hf x k,
    hU x k,hY x k,square_periodic hf α r (transpose e) x k]

theorem actual_regular (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hw : 0 < w) (hτ : 0 ≤ τ) (hT : T+τ ≤ S) (ht : 0 < T)
    {u p : Path} {U Y : Velocity} (hu : Track T n u p)
    (hU : Spatial T n U) (hY : Spatial T n Y) (a : ℝ)
    (hperiod : ∀ s ∈ Icc 0 T, Periodic (u s) ∧ Periodic (U s) ∧ Periodic (Y s)) :
    let r := fun s => actual α (F.δ w (s+τ)*d) a (F.e (s+τ))
      (U s) (Y s) (u s) (p s)
    (∀ s ∈ Icc 0 T, GlobalEnergy.FinReg n (r s)) ∧
    ∀ l : GlobalEnergy.Word, l.length ≤ n →
      ContinuousOn (Function.uncurry (GlobalEnergy.FiniteTime.trajectory l r))
        (Icc 0 T ×ˢ cell) := by
  intro r
  have h := actual_spatial F ha hb hd hw hτ hT hu hU hY a
  refine ⟨fun s hs => ⟨h.1 s hs,?_⟩,fun _ hl => spatial_trajectory h hl⟩
  obtain ⟨hp,hU',hY'⟩ := hperiod s hs
  exact actual_periodic hp (hu.periodic_rate ht (fun s hs => (hperiod s hs).1) hs)
    hU' hY' _ _ _ _

end GsqgSingular.BareGlue
