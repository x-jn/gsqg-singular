/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldPlateau
public import GsqgSingular.OldFieldPlaneWave

@[expose] public section

/-!
# Arbitrary horizontal positions and locally specified graph expansions

A local Taylor remainder is charged in the supremum norm. No bound on
the error away from the comparison window, other than a uniform bound
on the two scalar functions, enters the Taylor term.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace GsqgSingular.OldField
open MovingFrame PV

variable {α A B C D L r ε : ℝ} {f g W : Field} {x : Point}

theorem sup_error (ha : 1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A L ε : ℝ} {f W : Field} {x : Point},
    Uniform 1 W → Uniform A f → 4 ≤ L → 0 ≤ ε → ‖x‖ ≤ L/2 →
    (∀ z ∈ Metric.closedBall (0 : Point) L, |W z - f z| ≤ ε) →
    let E := C*((1+A)*L^(1-α) + ε)
    ‖safe α W x - safe α f x‖ ≤ E ∧
      ‖fderiv ℝ (safe α W) x - fderiv ℝ (safe α f) x‖ ≤ E := by
  classical
  obtain ⟨B,hB,h₁⟩ := safe_estimate ha
  obtain ⟨D,h₂⟩ := control ha
  let K := farMass α (1/4)
  have hK : 0 < K := farMass_pos ha (by norm_num)
  have hD := h₂.pos
  refine ⟨2*B*(1+K)+D,by positivity,?_⟩
  intro A L ε f W x hw hf hl he hx h E
  have hL : 0 < L := by linarith
  let S := Metric.closedBall (0 : Point) L
  let F := S.piecewise W f
  have hA := hf.nonneg
  have hF : Uniform (1+A) F := by
    refine ⟨Measurable.piecewise measurableSet_closedBall hw.measurable hf.measurable,fun z => ?_⟩
    by_cases hz : z ∈ S
    · rw [show F z = W z from piecewise_eq_of_mem S W f hz]
      exact (hw.bound z).trans (le_add_of_nonneg_right hA)
    · rw [show F z = f z from piecewise_eq_of_notMem S W f hz]
      exact (hf.bound z).trans (le_add_of_nonneg_left zero_le_one)
  have hs : ∀ z, |F z - f z| ≤ ε := by
    intro z
    by_cases hz : z ∈ S
    · rw [show F z = W z from piecewise_eq_of_mem S W f hz]
      exact h z hz
    · rw [show F z = f z from piecewise_eq_of_notMem S W f hz,sub_self,abs_zero]
      exact he
  have ht : 0 < L^(1-α) := Real.rpow_pos_of_pos hL _
  have hv : Window (1+A) (L/4) (L^(1-α)) W F S x := by
    refine Window.box hw.measurable hF.measurable (fun z => (hw.bound z).trans
      (le_add_of_nonneg_right hA)) hF.bound (by linarith) ht ?_ (by linarith)
    have hh : EqOn (fun z => (W z - F z)^2) (fun _ => (0:ℝ)) S := by
      intro z hz
      change (W z - F z)^2 = 0
      rw [show F z = W z from piecewise_eq_of_mem S W f hz,sub_self]
      norm_num
    rw [setIntegral_congr_fun measurableSet_closedBall hh]
    simp [sq_nonneg]
  have hk : farMass α (L/4) = K * L^(1-α) := by
    rw [show L/4 = (1/4)*L by ring,farMass,Real.mul_rpow (by norm_num) hL.le]
    unfold K farMass
    ring
  obtain ⟨hp,hq⟩ := h₁ hv (by linarith)
  obtain ⟨hu,hv'⟩ := h₂.error ha hF hf hs x
  have hE : B * (2*L^(1-α) + 2*(1+A)*farMass α (L/4)) + D*ε ≤ E := by
    rw [hk]
    unfold E
    linarith only [show 0 ≤ B*A*L^(1-α) by positivity,show 0 ≤ D*(1+A)*L^(1-α) by positivity,
      show 0 ≤ B*(1+K)*ε by positivity]
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ (safe α F x) _).trans
      ((add_le_add hp hu).trans hE),
    (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (safe α F) x) _).trans
      ((add_le_add hq hv').trans hE)⟩

theorem local_linearization (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A B L r ε : ℝ} {f g W : Field} {x : Point},
      Uniform 1 W → Flat W x → Uniform A f → Uniform B g → 4 ≤ L → 0 ≤ ε → ‖x‖ ≤ L/2 →
      (∀ z ∈ Metric.closedBall (0 : Point) L, |W z - f z - r*g z| ≤ ε) →
      let E := C*((1+(A+|r| * B))*L^(1-α) + ε)
      ‖planeVelocity α W x - (safe α f x + r • safe α g x)‖ ≤ E ∧
      ‖fderiv ℝ (planeVelocity α W) x -
        (fderiv ℝ (safe α f) x + r • fderiv ℝ (safe α g) x)‖ ≤ E := by
  obtain ⟨C,hC,h⟩ := sup_error ha
  refine ⟨C,hC,?_⟩
  intro A B L r ε f g W x hw hx hf hg hl he hz hs E
  have hp := (hx.plane ha hb hw.measurable hw.bound).2
  have hh := h hw (hf.add (hg.smul r)) hl he hz (fun z h' => by
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← sub_sub]; exact hs z h')
  rw [safe_add ha hf (hg.smul r),safe_smul,fderiv_add
    ((hf.smooth ha).differentiable (by simp) x)
    (((hg.smooth ha).differentiable (by simp) x).const_smul r),
    fderiv_const_smul_field,Pi.smul_apply,Pi.add_apply,Pi.smul_apply] at hh
  rw [hp.eq_of_nhds,hp.fderiv_eq]
  exact hh

end GsqgSingular.OldField
end
