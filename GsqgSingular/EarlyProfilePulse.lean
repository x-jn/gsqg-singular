/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileConcreteExample
public import GsqgSingular.EarlyProfilePhysical

@[expose] public section

/-!
# A pulse that persists throughout the regularized interval

The example has no prescribed exterior field. One fluid particle
remains outside the support of the slow layer and carries precisely
the prescribed positive amplitude. Only the first derivative bound
from the energy estimate is used.
-/

noncomputable section
open Set Filter
open scoped ContDiff

namespace GsqgSingular.EarlyProfile.Example
open GlobalEnergy (step)
open StripTimes (q q_pos q_ge_one)
open PV.Convolution (taper_mem)
open TimeChange (longitudinal transverse)

variable {α c C l S : ℝ} {W : Path}

def SmallSlope (S : ℝ) (W : Path) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ i y, |step 1 i ((W-slow) t) y| ≤ 1

def NearShear (α C l S : ℝ) (W : Path) : Prop :=
  S ≤ q l ∧ ∀ t ∈ Icc 0 S, ∀ x, ‖active α C l W t x -
    affine (longitudinal (frame l)) (transverse (frame l)) t x‖ ≤ 1/(100*q l)

theorem near_shear (ha : 1 < α) (hb : α < 2) :
    ∀ᶠ l : ℝ in atTop, ∀ S W, Realized α c C l S W → SmallSlope S W →
      NearShear α C l S W := by
  obtain ⟨D,hD,hb'⟩ := layer_bound base_smooth base_compact 1
  filter_upwards [eventually_ge_atTop (1:ℝ),scalar_scales α D 1 1 1]
    with l hl he S W hr hs
  obtain ⟨hS,hjoin,had,_,_,_,_,_,_,_,hreg⟩ := hr
  have hS' := Ioo_subset_Icc_self hS
  have hD' := frame_data hl
  have hSlow : Admissible S slow :=
    ⟨(spatial_iff.mp (layer_spatial base_smooth S 1)).continuous,fun _ _ _ => taper_mem _⟩
  refine ⟨hS'.2.trans (hD'.time.trans he.2.2.2.1),?_⟩
  intro t ht x
  have hz : ∀ x, ‖(0 : Velocity) t x‖ ≤ 1 * q l ^ (-2:ℝ) := by
    intro x
    simp only [Pi.zero_apply,norm_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (q_pos _).le _)
  exact frame_departure (n := 0) ha hb (PacketBudget.radius_pos _ _ _) hD'
    zero_lt_one (q_ge_one _) (he.2.2.2.2 1 le_rfl) hS' hjoin hD he.2.2.1 ht
    hSlow (layer_spatial base_smooth S 1) had (hreg 0).2.2.2.1
    (fun i y => hb' [i] le_rfl y) (hs t ht) hz hz _ _ x

/-- The chosen characteristic, including its position and the exact
value of the perturbation on the entire closed interval. -/
def PulsePath (α c C l S : ℝ) (W : Path) : Prop :=
  ∃ X, TorusFlow.Trajectory S (active α C l W) X ∧ X S = (0,17/16) ∧
    ∀ t ∈ Icc 0 S, |17/16 - (X t).2| ≤ 1/100 ∧
      slow t (X t) = 0 ∧ (W-slow) t (X t) = amplitude c l

theorem Realized.pulse_path (hr : Realized α c C l S W) (hv : NearShear α C l S W) :
    PulsePath α c C l S W := by
  obtain ⟨hS,_,_,ht,_,_,⟨K,hv'⟩,htr,_,_,hreg⟩ := hr
  have hend : S ∈ Icc 0 S := right_mem_Icc.mpr hS.1.le
  let X := hv'.path ⟨S,hend⟩ (0,17/16)
  have hX : TorusFlow.Trajectory S (active α C l W) X := hv'.path_solves _ _
  have hz : X S = (0,17/16) := hv'.path_start ⟨S,hend⟩ _
  have hq := q_pos l
  have he : 1/(100*q l)*S ≤ 1/100 := by field_simp; linarith only [hv.1]
  refine ⟨X,hX,hz,?_⟩
  intro t hmem
  have hsd (r : ℝ) (h : r ∈ Icc t S) (x : Point) :
      |(active α C l W r x).2| ≤ 1/(100*q l) := by
    have h₀ := hv.2 r (Icc_subset_Icc_left hmem.1 h) x
    simpa only [Prod.snd_sub,affine,sub_zero,Real.norm_eq_abs] using
      (norm_snd_le _).trans h₀
  have hd := (vertical_displacement hX hmem (right_mem_Icc.mpr hmem.2)
    (by positivity : (0:ℝ) ≤ 1/(100*q l)) hsd).trans he
  rw [hz] at hd
  change |17/16 - (X t).2| ≤ 1/100 at hd
  have h0 : slow t (X t) = 0 :=
    base_zero (y := (X t).2) (le_trans (by linarith only [(abs_le.mp hd).2]) (le_abs_self _))
  refine ⟨hd,h0,?_⟩
  have hpath := htr.constant_path (hreg 0).2.1 hX hmem hend
  change W t (X t) - slow t (X t) = _
  rw [h0,sub_zero,hpath,ht,hz]
  have hval := terminal_value (amplitude c l)
  change terminal (amplitude c l) (0,17/16) - base (17/16) = amplitude c l at hval
  rw [base_zero (by norm_num : (1:ℝ) ≤ |17/16|),sub_zero] at hval
  exact hval

theorem PulsePath.nonzero (hp : PulsePath α c C l S W) {t : ℝ} (ht : t ∈ Icc 0 S) :
    (W-slow) t ≠ 0 := by
  obtain ⟨X,_,_,h⟩ := hp
  intro he
  have hy := (h t ht).2.2
  rw [he,Pi.zero_apply] at hy
  exact (Real.exp_pos _).ne hy

/-- In the measured error the velocity is computed on the entire
scalar, without the inner regularization used by the construction. -/
theorem Realized.defect_equation (hr : Realized α c C l S W) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun r => W r x)
      (defect α C l W t x - fderiv ℝ (W t) x
        (affine (longitudinal (frame l)) (transverse (frame l)) t x +
          TimeChange.speed α (q l*1) (l^40) (frame l).g t •
            EarlyKernel.Kd α (PacketBudget.radius α 20 l) (W t) x)) (Icc 0 S) t := by
  rw [defect,add_sub_cancel_right]
  exact hr.2.2.2.2.2.2.2.1 t ht x

end GsqgSingular.EarlyProfile.Example
