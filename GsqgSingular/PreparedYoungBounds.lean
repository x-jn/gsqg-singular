/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungPhysical

@[expose] public section

/-!
# Global derivative bounds for the young velocity

The difference of two smooth exterior kernels has derivatives bounded in
both L¹ and L∞ independently of the large radius. This gives the corresponding
estimates after convolution, and hence the square integral bound at every
order, without a factor from the length of the packet.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

namespace GsqgSingular.PreparedYoung
open PV (radius farMass)
open PV.Convolution (component correction)

variable {α d r : ℝ} {f g : Field}

def shell (α r : ℝ) (i : Bool) := correction α 1 r (.id ℝ Point) i

theorem shell_smooth (α : ℝ) (hr : 0 < r) (i : Bool) :
    ContDiff ℝ ∞ (shell α r i) :=
  PV.Convolution.correction_smooth α 1 hr (fun _ => rfl) i

theorem far_le (ha : 1 < α) (hr : core ≤ r) :
    farMass α (r/4) ≤ farMass α (core/4) := by
  have hp := core_pos
  unfold farMass
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
      (by linarith)) (by positivity)

theorem shell_bound (ha : 1 < α) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ r, core ≤ r → ∀ i : Bool,
      Bound (fun z => ‖iteratedFDeriv ℝ n (shell α r i) z‖) A := by
  obtain ⟨M,hM,hm⟩ := PV.Convolution.correction_derivative ha n
  obtain ⟨B,hB,hb⟩ := PV.Convolution.correction_derivative_mass ha n
  have hp := core_pos
  have hu : 1 < α + (n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨max (M * (core/2)^(-1-(α+n))) (B * farMass (α+n) (core/4)),
    lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro r hr i
  have hr' := hp.trans_le hr
  obtain ⟨hi,he⟩ := hb r hr' (.id ℝ Point) (fun _ => rfl) i
  refine ⟨fun _ => norm_nonneg _,fun z => ?_,hi.norm,?_⟩
  · apply le_max_of_le_left
    rcases lt_or_ge (radius z) (r/2) with hz|hz
    · rw [shell,PV.Convolution.correction_derivative_zero α hr' (fun _ => rfl) i n hz,norm_zero]
      positivity
    · exact (hm r hr' (.id ℝ Point) (fun _ => rfl) i z (by linarith)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) hM.le)
  · exact le_max_of_le_right
      (he.trans (mul_le_mul_of_nonneg_left (far_le hu hr) hB.le))

theorem probe_bound (ha : 1 < α) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ d, 1 ≤ d → ∀ i : Bool,
      Bound (fun z => ‖iteratedFDeriv ℝ n (probe α d i) z‖) A := by
  obtain ⟨M,hM,h⟩ := shell_bound ha n
  refine ⟨M+M,by positivity,fun d hd i => ?_⟩
  have hp := zero_lt_one.trans_le hd
  have he := (h core le_rfl i).add (h d ((show core ≤ 1 by norm_num [core]).trans hd) i)
  refine he.apply (fun _ => norm_nonneg _)
    ((probe_smooth α hp i).continuous_iteratedFDeriv (by simp)).norm (fun z => ?_)
  change ‖iteratedFDeriv ℝ n (shell α core i - shell α d i) z‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((shell_smooth α core_pos i).of_le (by simp)).contDiffAt
    ((shell_smooth α hp i).of_le (by simp)).contDiffAt]
  exact norm_sub_le _ _

def strength {α : ℝ} (ha : 1 < α) (n : ℕ) := (probe_bound ha n).choose

theorem strength_pos (ha : 1 < α) (n : ℕ) : 0 < strength ha n :=
  (probe_bound ha n).choose_spec.1

def speed (α d : ℝ) (f : Field) (i : Bool) : Field :=
  fun z => component i (velocity α d f z)

theorem speed_smooth (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) (i : Bool) :
    ContDiff ℝ ∞ (speed α d f i) := by
  cases i
  · exact (velocity_smooth ha hd hi).fst
  · exact (velocity_smooth ha hd hi).snd

theorem speed_bound (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) (i : Bool) (n : ℕ) :
    Bound (fun z => ‖iteratedFDeriv ℝ n (speed α d f i) z‖) (strength ha n * size f) := by
  unfold speed
  rw [velocity_component ha hd hi i]
  exact blend_derivative_bound hi n (probe_compact ha hd i)
    (probe_smooth α (zero_lt_one.trans_le hd) i) ((probe_bound ha n).choose_spec.2 d hd i)

theorem speed_sub (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) (hj : Integrable g)
    (i : Bool) : speed α d (f-g) i = speed α d f i - speed α d g i := by
  unfold speed
  rw [velocity_component ha hd (hi.sub hj),velocity_component ha hd hi,velocity_component ha hd hj]
  exact blend_sub hi hj (probe_compact ha hd i) (probe_smooth α (zero_lt_one.trans_le hd) i).continuous

theorem velocity_bound (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f)
    (n : ℕ) (z : Point) :
    ‖iteratedFDeriv ℝ n (velocity α d f) z‖ ≤ strength ha n * size f := by
  have hv := velocity_smooth ha hd hi
  have hh := iteratedFDeriv_prodMk (x:=z) (i:=n) hv.fst.contDiffAt hv.snd.contDiffAt
    (by simp)
  change iteratedFDeriv ℝ n (velocity α d f) z = _ at hh
  rw [hh,ContinuousMultilinearMap.opNorm_prod]
  exact max_le ((speed_bound ha hd hi false n).uniform z)
    ((speed_bound ha hd hi true n).uniform z)

end GsqgSingular.PreparedYoung
