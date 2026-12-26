/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/EvolutionFeedback.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   This version uses the real Hilbert flow on arbitrary nested time windows
   and a continuous positive weight. -/
module

public import GsqgSingular.HyperplaneFrozen
public import GsqgSingular.PropagatorFrozenLinear
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# Passage from the frozen flow to the actual equation in `ev:select`

The fixed point is taken after dividing the unknown by its time weight.
Recovering the unscaled curve preserves both endpoint constraints of the
reference inverse.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter GsqgSingular.Propagator

abbrev Curves (E : Type*) [NormedAddCommGroup E] (a t : ℝ) := C(Icc a t, Pair E)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {a t b κ N M C η : ℝ} {ρ : ℝ → ℝ} {X F : ℝ → Pair E}
variable {S : Evolution (Pair E) a t b}
variable {L : ℝ → Pair E →L[ℝ] Pair E} {P : Pair E →L[ℝ] Pair E}
variable {hL : ContinuousOn L (Icc a t)}

def defect (S : Evolution (Pair E) a t b) (L : ℝ → Pair E →L[ℝ] Pair E)
    (X : ℝ → Pair E) (r : ℝ) : Pair E := (S.A r - L r) (X r)

structure Perturbation (S : Evolution (Pair E) a t b) (hL : ContinuousOn L (Icc a t))
    (P : Pair E →L[ℝ] Pair E) (κ : ℝ) (ρ : ℝ → ℝ) (C η : ℝ) : Prop where
  time : a ≤ t
  freq : 0 < κ
  cont : ContinuousOn ρ (Icc a t)
  pos : ∀ r ∈ Icc a t, 0 < ρ r
  coeff : 0 ≤ C
  err : 0 ≤ η
  small : C * η ≤ 1 / 2
  proj : ∀ x, P (P x) = P x
  comm : ∀ r ∈ Icc a t, ∀ x, P (L r x) = L r (P x)
  diff : ∀ r ∈ Icc a t, ∀ x, star κ ((S.A r - L r) x) ≤ η * ‖x‖
  estimate : FrozenEstimate hL P κ ρ C

namespace Perturbation

variable (w : Perturbation S hL P κ ρ C η)

def scaled (hc : ContinuousOn X (Icc a t)) : Curves E a t :=
  ⟨fun r => (ρ r)⁻¹ • X r, (w.cont.domRestrict.inv₀
    (fun r => (w.pos r r.property).ne')).smul hc.domRestrict⟩

theorem scaled_norm (hc : ContinuousOn X (Icc a t)) (r : Icc a t) :
    ‖w.scaled hc r‖ = (ρ r)⁻¹ * ‖X r‖ := by
  change ‖(ρ r)⁻¹ • X r‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (w.pos _ r.property))]

theorem pointwise (hc : ContinuousOn X (Icc a t)) (r : ℝ) (hr : r ∈ Icc a t) :
    ‖X r‖ ≤ ‖w.scaled hc‖ * ρ r := by
  have he := (w.scaled hc).norm_coe_le_norm ⟨r,hr⟩
  rw [scaled_norm, inv_mul_le_iff₀ (w.pos _ hr)] at he
  rwa [mul_comm] at he

def physical (u : Curves E a t) (r : ℝ) : Pair E := ρ r • u (projIcc a t w.time r)

theorem physical_cont (u : Curves E a t) : ContinuousOn (w.physical u) (Icc a t) :=
  w.cont.smul (u.continuous.comp continuous_projIcc).continuousOn

theorem physical_norm (u : Curves E a t) (r : ℝ) (hr : r ∈ Icc a t) :
    ‖w.physical u r‖ ≤ ‖u‖ * ρ r := by
  rw [physical, norm_smul, Real.norm_eq_abs, abs_of_pos (w.pos _ hr), mul_comm]
  exact mul_le_mul_of_nonneg_right (u.norm_coe_le_norm _) (w.pos _ hr).le

include w in
theorem defect_source (hc : ContinuousOn X (Icc a t))
    (hx : ∀ r ∈ Icc a t, ‖X r‖ ≤ M * ρ r) :
    StarSource κ ρ a t (η * M) (defect S L X) := by
  have he : ContinuousOn (defect S L X) (Icc a t) := (S.contA.sub hL).clm_apply hc
  refine ⟨he.intervalIntegrable_of_Icc w.time, Eventually.of_forall ?_⟩
  intro r hr
  rw [mul_assoc]
  exact (w.diff _ hr _).trans (mul_le_mul_of_nonneg_left (hx r hr) w.err)

def input (F : ℝ → Pair E) (u : Curves E a t) := F + defect S L (w.physical u)

theorem source (hF : StarSource κ ρ a t N F) (u : Curves E a t) :
    StarSource κ ρ a t (N + η * ‖u‖) (w.input F u) :=
  hF.add (w.defect_source (w.physical_cont u) (w.physical_norm u)) w.freq

theorem source_sub (F : ℝ → Pair E) (u v : Curves E a t) :
    StarSource κ ρ a t (η * ‖u - v‖) (w.input F u - w.input F v) := by
  have he : w.input F u - w.input F v = defect S L (w.physical (u - v)) := by
    funext r
    have hsub (t : Icc a t) : (u - v) t = u t - v t := rfl
    simp only [input, Pi.sub_apply, Pi.add_apply, add_sub_add_left_eq_sub, defect, physical,
      hsub, smul_sub, map_sub]
  rw [he]
  exact w.defect_source (w.physical_cont _) (w.physical_norm _)

def step (hF : StarSource κ ρ a t N F) (u : Curves E a t) : Curves E a t :=
  w.scaled (frozen_continuousOn hL P (w.source hF u).integrable w.time)

theorem step_norm (hF : StarSource κ ρ a t N F) (hN : 0 ≤ N) (u : Curves E a t) :
    ‖w.step hF u‖ ≤ C * (N + η * ‖u‖) := by
  have hη := w.err
  have hc := w.coeff
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro r
  rw [step, scaled_norm, inv_mul_le_iff₀ (w.pos _ r.property), mul_comm (ρ r)]
  exact w.estimate _ (by positivity) _ (w.source hF u) _ r.property

theorem contract (hF : StarSource κ ρ a t N F) :
    ContractingWith (1 / 2) (w.step hF) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun u v => ?_)⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro r
  change ‖(ρ r)⁻¹ • frozen hL P (w.source hF u).integrable r -
    (ρ r)⁻¹ • frozen hL P (w.source hF v).integrable r‖ ≤ _
  rw [← smul_sub, frozen_sub hL P _ _ r.property, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (w.pos _ r.property)), inv_mul_le_iff₀ (w.pos _ r.property), mul_comm (ρ r)]
  refine (w.estimate _ (mul_nonneg w.err (norm_nonneg _)) _ (w.source_sub F u v)
    _ r.property).trans (mul_le_mul_of_nonneg_right ?_ (w.pos _ r.property).le)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num; exact w.small) (norm_nonneg _)

include w in
/-- The late comparison path in the true equation, with the same initial
and terminal constraints as the reference inverse. -/
theorem comparison (hF : StarSource κ ρ a t N F) (hN : 0 ≤ N) :
    ∃ Z : ℝ → Pair E, S.Orbit F Z ∧
      (∀ r ∈ Icc a t, ‖Z r‖ ≤ 2 * C * N * ρ r) ∧ P (Z a) = Z a ∧ P (Z t) = 0 := by
  let u := ContractingWith.fixedPoint (w.step hF) (w.contract hF)
  have he : w.step hF u = u := (w.contract hF).fixedPoint_isFixedPt
  have hu : ‖u‖ ≤ 2 * C * N := by
    have hx := w.step_norm hF hN u
    rw [he] at hx
    linarith only [hx, mul_le_mul_of_nonneg_right w.small (norm_nonneg u)]
  let Z := frozen hL P (w.source hF u).integrable
  have hz (r : ℝ) (hr : r ∈ Icc a t) : w.physical u r = Z r := by
    have he' : (ρ r)⁻¹ • Z r = u ⟨r,hr⟩ :=
      congrArg (fun f : Curves E a t => f ⟨r,hr⟩) he
    rw [physical, projIcc_of_mem _ hr, ← he', smul_inv_smul₀ (w.pos _ hr).ne']
  have hs := frozen_solves hL P (w.source hF u).integrable w.time
  refine ⟨Z, ⟨hs.1, ?_⟩, ?_,
    frozen_initial hL P _ w.time w.proj w.comm, frozen_terminal hL P _ w.time w.proj w.comm⟩
  · filter_upwards [hs.2.2] with r hv hr
    have hsub : S.A r (Z r) + F r = L r (Z r) + w.input F u r := by
      rw [input, Pi.add_apply, defect, hz r hr]
      change S.A r (Z r) + F r = L r (Z r) + (F r + (S.A r (Z r) - L r (Z r)))
      abel
    rw [hsub]
    exact hv hr
  · intro r hr
    rw [← hz r hr]
    exact (w.physical_norm u r hr).trans (mul_le_mul_of_nonneg_right hu (w.pos _ hr).le)

include w in
/-- Add a prescribed homogeneous reference path. The error estimate
applies to the principal wave as well as to arbitrary initial data. -/
theorem with_reference (hF : StarSource κ ρ a t N F) (hN : 0 ≤ N)
    {W : ℝ → Pair E} (hW : Solves L (fun _ => 0) a t a (W a) W)
    (hM : 0 ≤ M) (hw : ∀ r ∈ Icc a t, ‖W r‖ ≤ M * ρ r) :
    ∃ Z : ℝ → Pair E, S.Orbit F Z ∧
      (∀ r ∈ Icc a t, ‖Z r - W r‖ ≤ 2 * C * (N + η * M) * ρ r) ∧
      P (Z a - W a) = Z a - W a ∧ P (Z t - W t) = 0 := by
  have hc := hW.1.continuousOn.mono Icc_subset_uIcc
  have hη := w.err
  obtain ⟨V, hV, hv, ha, ht⟩ := w.comparison
    (hF.add (w.defect_source hc hw) w.freq) (by positivity)
  refine ⟨V + W, ⟨hV.1.add hW.1, ?_⟩, ?_, ?_, ?_⟩
  · filter_upwards [hV.2,hW.2.2] with r hr hr' hr''
    refine ((hr hr'').add (hr' hr'')).congr_deriv ?_
    rw [Pi.add_apply, Pi.add_apply, map_add]
    change S.A r (V r) + (F r + (S.A r (W r) - L r (W r))) + (L r (W r) + 0) =
      S.A r (V r) + S.A r (W r) + F r
    abel
  · simpa only [Pi.add_apply, add_sub_cancel_right] using hv
  · simpa only [Pi.add_apply, add_sub_cancel_right] using ha
  · simpa only [Pi.add_apply, add_sub_cancel_right] using ht

/-- Forward propagation in the branch with no final constraint. -/
theorem forward_bound (w : Perturbation S hL 0 κ ρ C η) (hF : StarSource κ ρ a t N F)
    (hN : 0 ≤ N) (hX : S.Orbit F X) (hM : 0 ≤ M)
    (hw : ∀ r ∈ Icc a t, ‖flow hL a r (X a)‖ ≤ M * ρ r)
    (u : ℝ) (hu : u ∈ Icc a t) :
    ‖X u‖ ≤ (2 * C * N + 2 * M) * ρ u := by
  have ha := left_mem_Icc.mpr w.time
  let W (r : ℝ) := flow hL a r (X a)
  have hw₀ : W a = X a := flow_self hL ha _
  have hW : Solves L (fun _ => 0) a t a (W a) W := by
    rw [hw₀]
    exact flow_solves hL ha _
  obtain ⟨V, hV, hv, hv₀, _⟩ := w.with_reference hF hN hW hM hw
  have he : V a = X a := (sub_eq_zero.mp hv₀.symm).trans hw₀
  have hu' := solves_unique S.contA hF.integrable ha (X := X) (Y := V)
    ⟨hX.1,rfl,hX.2⟩ ⟨hV.1,he,hV.2⟩ hu
  rw [hu', ← sub_add_cancel (V u) (W u)]
  refine (norm_add_le _ _).trans ((add_le_add (hv _ hu) (hw _ hu)).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (w.pos _ hu).le
  linarith only [mul_le_mul_of_nonneg_right w.small hM]

end Perturbation
end GsqgSingular.Hyperplane
