/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungVelocity
public import GsqgSingular.TrialRecover

@[expose] public section

/-!
# Time dependence of the smooth stream and physical recovery

Under nesting the exterior input gives precisely the positive J rotation
of the scaled potential gradient. The identity uses the actual younger
scalar of the trial, without a cutoff error.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
namespace GsqgSingular.PeriodicYoung

variable {α δ T b c C B t : ℝ} {f g : Field}

theorem stream_sub_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (i : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ {f g : Field}, Integrable f → Integrable g → ∀ z,
      ‖iteratedFDeriv ℝ i (stream α δ f) z - iteratedFDeriv ℝ i (stream α δ g) z‖ ≤
        A * ∫ q, |f q - g q| := by
  obtain ⟨A,hA,h⟩ := stream_bound ha hb hδ hd i
  refine ⟨A,hA,?_⟩
  intro f g hi hj z
  have he : stream α δ (f-g) = stream α δ f - stream α δ g :=
    integrate_sub (kernel_smooth ha hb hδ hd).continuous (kernel_periodic ha hb δ)
      hi.integrableOn hj.integrableOn
  rw [← iteratedFDeriv_sub_apply
    ((stream_smooth ha hb hδ hd hi.integrableOn).of_le (by simp)).contDiffAt
    ((stream_smooth ha hb hδ hd hj.integrableOn).of_le (by simp)).contDiffAt,← he]
  refine (h (hi.sub hj).integrableOn z).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using setIntegral_le_integral (s:=cell)
    (hi.sub hj).norm (ae_of_all _ fun _ => norm_nonneg _)

theorem stream_time {X : Type*} [TopologicalSpace X] {a : X → Path}
    (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : TrialYoung.UniformL1 T a) (i : ℕ) (v : X) (t : Icc 0 T)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ u : Icc 0 T in 𝓝 t, ∀ z,
    ‖iteratedFDeriv ℝ i (stream α δ (a v u)) z -
      iteratedFDeriv ℝ i (stream α δ (a v t)) z‖ < ε := by
  obtain ⟨A,hA,h⟩ := stream_sub_bound ha hb hδ hd i
  filter_upwards [hi.2.1 v t (ε/A) (by positivity)] with u hu z
  exact (h (hi.1 v u u.property) (hi.1 v t t.property) z).trans_lt
    ((lt_div_iff₀' hA).mp hu)

theorem stream_trial {X : Type*} [TopologicalSpace X] {a : X → Path}
    (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : TrialYoung.UniformL1 T a) (i : ℕ) (v : X)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ u in 𝓝 v, ∀ t ∈ Icc 0 T, ∀ z,
    ‖iteratedFDeriv ℝ i (stream α δ (a u t)) z -
      iteratedFDeriv ℝ i (stream α δ (a v t)) z‖ < ε := by
  obtain ⟨A,hA,h⟩ := stream_sub_bound ha hb hδ hd i
  filter_upwards [hi.2.2 v (ε/A) (by positivity)] with u hu t ht z
  exact (h (hi.1 u t ht) (hi.1 v t ht) z).trans_lt ((lt_div_iff₀' hA).mp (hu t ht))

open Scales FrameChain TrialYoung
open TrialUpdate (Trials)

theorem nested_velocity {W : ℕ → Schauder.Window} {n : ℕ}
    {ha : 1 < α} {hb : α < 2} {S : ℝ} {z : Trials W α b δ c C}
    {y : ℕ → Stage b} (hδ : 0 < δ) (hd : δ ≤ 1)
    (hn : RecoveryEnergy.Nested ha hb B S n z y) (hS : S ≤ Scales.T b) (ht : t ∈ Icc 0 S)
    {x : Point} (hx : 3/4 ≤ |x.2|) (hx' : |x.2| ≤ 5/4) :
    Synthesis.velocity α (younger ha hb.le B n z 0 t) (δ • x) =
      δ • GraphLevel.hamiltonian
        (fderiv ℝ (potential α δ (initialData ha hb.le B n (1/16) z t)) x) := by
  have ht' := Icc_subset_Icc_right hS ht
  have he := (seed_cut hn ht).1
  refine stream_true_velocity ha hb hδ hd ?_
    ⟨younger_smooth ha hb.le B n z 0 ht',RecoveryEnergy.younger_periodic ha hb.le B n z 0 ht'⟩
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ h => he h) hx hx'
  exact fun q hq h => hn.1 t ht q hq (fun hz => h ((he hq).trans hz))

end GsqgSingular.PeriodicYoung
