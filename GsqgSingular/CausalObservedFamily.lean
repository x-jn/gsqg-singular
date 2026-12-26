/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedWind

@[expose] public section

/-!
# The old flow on arbitrary trials

The full family is continuous in all spatial derivatives. In particular
the old flow can be run forward or backward even when the input clock
is slower than the physical clock.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.Causal.Observed
open FiniteHistory Schauder TorusFlow SmoothStability

variable {α T S : ℝ} {Ω : ℕ → Window} {lo hi : ℕ → ℝ}
  (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (hT : 0 < T) (n : ℕ)

theorem speed_family (i : ℕ) :
    VelocityFamily T (fun x : Trials Ω lo hi => speed ha hu B hT n x i) := by
  let X := Trials Ω lo hi × Icc 0 T
  let V := fun j (z : X) (y : Point) => amplitude z.1 j •
    Synthesis.velocity α (strip ha hu B hT n z.1 j z.2) y
  have hV (j : ℕ) : Family (V j) := by
    have hc : Continuous (fun z : X => FiniteHistory.history ha hu B hT n j z.1 z.2) :=
      ((FiniteHistory.history ha hu B hT n j).continuous.comp continuous_fst).eval continuous_snd
    have hA : Continuous (fun z : X => amplitude z.1 j) :=
      (continuous_amplitude j).comp continuous_fst
    exact ((Family.param (E := Point) hA).prod (family_vector ((continuous_drift hu).comp hc))).post
      (g := fun p : ℝ × Point => p.1 • p.2) (contDiff_fst.smul contDiff_snd)
  change Family (fun z : X => fun y => ∑ j ∈ Finset.range (i+1), V j z y)
  induction i with
  | zero =>
    simp only [Nat.zero_add,Finset.sum_range_one]
    exact hV 0
  | succ i ih =>
    simp only [Finset.sum_range_succ (n := i+1)]
    exact (ih.prod (hV (i+1))).post (g := fun p : Point × Point => p.1+p.2)
      (contDiff_fst.add contDiff_snd)

theorem speed_slices (x : Trials Ω lo hi) (i : ℕ) (hs : S ≤ T) :
    Family (fun t : Icc 0 S => speed ha hu B hT n x i t) := by
  have h : Family (fun z : Trials Ω lo hi × Icc 0 T => speed ha hu B hT n z.1 i z.2) :=
    speed_family ha hu B hT n i
  exact h.reindex (a := fun t : Icc 0 S => (x,⟨t.val,Icc_subset_Icc_right hs t.property⟩))
    (continuous_const.prodMk (continuous_subtypeVal.subtype_mk _))

private theorem trial_regular {T : ℝ} (hT : 0 < T) {u : Velocity}
    (h : Family (fun t : Icc 0 T => u t))
    (hp : ∀ t ∈ Icc 0 T, Periodic (u t)) : Regular T u := by
  refine ⟨hT,?_,fun t ht => (h.slice ⟨t,ht⟩).differentiable (by simp),?_,hp⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact h.continuous.comp
      ((continuous_subtypeVal.fst.subtype_mk (fun z => z.property.1)).prodMk continuous_subtypeVal.snd)
  · rw [continuousOn_iff_continuous_domRestrict]
    exact h.deriv.continuous.comp
      ((continuous_subtypeVal.fst.subtype_mk (fun z => z.property.1)).prodMk continuous_subtypeVal.snd)

theorem speed_trial (x : Trials Ω lo hi) (i : ℕ) : Regular T (speed ha hu B hT n x i) :=
  trial_regular hT (speed_slices ha hu B hT n x i (le_refl T))
    (fun _ ht => speed_periodic ha hu B hT n x i ht)

theorem old_flow_family (i : ℕ) {a b : Trials Ω lo hi → Icc 0 T}
    (hc : Continuous a) (hd : Continuous b) :
    Family (fun x => (flow (speed_trial ha hu B hT n x i) (a x) (b x) : Point → Point)) :=
  family_flow (fun x => speed_trial ha hu B hT n x i) (speed_family ha hu B hT n i) hc hd

end GsqgSingular.Causal.Observed
