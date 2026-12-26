/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PVCommutator

@[expose] public section

/-!
# Local comparison against a bounded scalar

This estimate applies to vector-valued kernels, including differentiated
kernels. Its near part costs the square root of the local squared error.
The distance to the boundary of the comparison region controls the tail.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace GsqgSingular.OldField
open PV

variable {α A B C R ε L : ℝ} {x : Point} {f g : Field} {S : Set Point}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : Point → E}

/-- A signed comparison on a set of finite area. The scalar functions
need not be smooth or periodic. -/
structure Window (A R ε : ℝ) (f g : Field) (S : Set Point) (x : Point) : Prop where
  measurable_f : Measurable f
  measurable_g : Measurable g
  left : ∀ z, |f z| ≤ A
  right : ∀ z, |g z| ≤ A
  set : MeasurableSet S
  finite : volume S ≠ ⊤
  positive : 0 < R
  margin : ∀ y, radius (x-y) ≤ R → y ∈ S
  tolerance : 0 < ε
  square : (∫ y in S, (f y - g y)^2) ≤ ε^2

theorem Window.box (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ z, |f z| ≤ A) (hg' : ∀ z, |g z| ≤ A) (hR : 0 < R) (hε : 0 < ε)
    (h : (∫ y in Metric.closedBall (0 : Point) L, (f y - g y)^2) ≤ ε^2)
    (hx : ‖x‖ + R ≤ L) : Window A R ε f g (Metric.closedBall 0 L) x := by
  refine ⟨hf,hg,hf',hg',measurableSet_closedBall,
    (isCompact_closedBall _ _).measure_ne_top,hR,?_,hε,h⟩
  intro y hy
  rw [mem_closedBall_zero_iff]
  have hz := (norm_le_radius _).trans hy
  rw [norm_sub_rev] at hz
  linarith only [hx,hz,norm_le_norm_sub_add y x]

theorem Window.nonneg (w : Window A R ε f g S x) : 0 ≤ A :=
  (abs_nonneg _).trans (w.left 0)

theorem Window.error_le (w : Window A R ε f g S x) (y : Point) :
    |f y - g y| ≤ 2*A :=
  (abs_sub _ _).trans ((add_le_add (w.left y) (w.right y)).trans_eq (two_mul A).symm)

theorem Window.sq_integrable (w : Window A R ε f g S x) :
    IntegrableOn (fun y => (f y - g y)^2) S := by
  refine (integrableOn_const (C := (2*A)^2) w.finite).mono'
    (((w.measurable_f.sub w.measurable_g).pow_const 2).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (w.error_le y) 2

def reflect (x : Point) : Point ≃ᵐ Point where
  toFun z := x-z
  invFun z := x-z
  left_inv z := sub_sub_cancel x z
  right_inv z := sub_sub_cancel x z
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

theorem reflect_preserving (x : Point) : MeasurePreserving (reflect x) volume volume := by
  rw [Measure.volume_eq_prod]
  exact ((volume : Measure ℝ).measurePreserving_sub_left x.1).prod
    ((volume : Measure ℝ).measurePreserving_sub_left x.2)

def applyKernel (K : Point → E) (f : Field) (x : Point) : E :=
  ∫ y, f y • K (x-y)

omit [CompleteSpace E] in
theorem kernel_integrable (hK : Integrable K) (hf : Measurable f) (hA : ∀ z, |f z| ≤ A)
    (x : Point) : Integrable fun y => f y • K (x-y) :=
  ((reflect_preserving x).integrable_comp_of_integrable hK).bdd_smul A
    hf.aestronglyMeasurable (Eventually.of_forall fun y => (Real.norm_eq_abs _).le.trans (hA y))

private theorem near_error {a t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (hb : t ≤ B) :
    |a| * t ≤ ε * t + B/ε * a^2 := by
  have he : |a| ≤ ε + a^2/ε := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hε]
    nlinarith only [sq_nonneg (|a| - ε),sq_nonneg ε,sq_abs a]
  refine (mul_le_mul_of_nonneg_right he ht).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ a^2/ε)).trans_eq
    (by ring))

omit [CompleteSpace E] in
/-- The mass and supremum of the regularized kernel control the near
term. Its decay estimate is used only for the outer term. -/
theorem Window.compare (w : Window A R ε f g S x)
    (ha : 1 < α) (hi : Integrable K) (hB : ∀ z, ‖K z‖ ≤ B) (hC : 0 ≤ C)
    (ht : ∀ z, R < radius z → ‖K z‖ ≤ C * radius z^(-1-α)) :
    ‖applyKernel K f x - applyKernel K g x‖ ≤
      ε * ((∫ z, ‖K z‖) + B) + 2*A*C*farMass α R := by
  let T := (exterior R).indicator (fun z => radius z ^ (-1-α))
  let F := S.indicator (fun y => (f y - g y)^2)
  have hε := w.tolerance
  have hA := w.nonneg
  have hB' := (norm_nonneg _).trans (hB 0)
  have hF : Integrable F := w.sq_integrable.integrable_indicator w.set
  have hT : Integrable T := (far_integrable ha w.positive).integrable_indicator
    (exterior_measurable R)
  have hk : Integrable (fun y => ε*‖K (x-y)‖) :=
    ((reflect_preserving x).integrable_comp_of_integrable hi.norm).const_mul _
  have hm : Integrable (fun y => 2*A*C*T (x-y)) :=
    ((reflect_preserving x).integrable_comp_of_integrable hT).const_mul _
  have hs := hF.const_mul (B/ε)
  have ha₀ (y) : 0 ≤ T y := indicator_nonneg (fun z _ =>
    Real.rpow_nonneg (radius_nonneg z) _) _
  have h (y) : ‖f y • K (x-y) - g y • K (x-y)‖ ≤
      ε*‖K (x-y)‖ + (B/ε)*F y + 2*A*C*T (x-y) := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    by_cases hy : y ∈ S
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (ha₀ _))
      rw [show F y = (f y - g y)^2 from indicator_of_mem hy _]
      exact near_error hε (norm_nonneg _) (hB _)
    · have hz : R < radius (x-y) := lt_of_not_ge (fun h => hy (w.margin y h))
      refine le_add_of_nonneg_of_le ?_ ?_
      · rw [show F y = 0 from indicator_of_notMem hy _]
        positivity
      · rw [show T (x-y) = radius (x-y)^(-1-α) from
          indicator_of_mem (show x-y ∈ exterior R from hz) _]
        exact (mul_le_mul (w.error_le y) (ht _ hz) (norm_nonneg _) (by positivity)).trans_eq
          (by ring)
  have he : (∫ y, T (x-y)) = farMass α R := by
    have hr : (∫ y, T (x-y)) = ∫ y, T y := (reflect_preserving x).integral_comp' T
    rw [hr]
    unfold T
    rw [integral_indicator (exterior_measurable R),far_integral ha w.positive]
  have hK : (∫ y, ‖K (x-y)‖) = ∫ z, ‖K z‖ :=
    (reflect_preserving x).integral_comp' (fun z => ‖K z‖)
  have hF' : (∫ y, F y) ≤ ε^2 := by
    unfold F
    rw [integral_indicator w.set]
    exact w.square
  rw [applyKernel,applyKernel,← integral_sub (kernel_integrable hi w.measurable_f w.left x)
    (kernel_integrable hi w.measurable_g w.right x)]
  refine (norm_integral_le_of_norm_le ((hk.add hs).add hm) (Eventually.of_forall h)).trans ?_
  simp only [Pi.add_apply]
  have h₁ := integral_add (hk.add hs) hm
  simp only [Pi.add_apply] at h₁
  rw [h₁,integral_add hk hs,integral_const_mul,
    integral_const_mul,integral_const_mul,hK,he]
  calc
    _ ≤ ε * (∫ z, ‖K z‖) + B/ε*ε^2 + 2*A*C*farMass α R := by gcongr
    _ = _ := by field_simp

end GsqgSingular.OldField
end
