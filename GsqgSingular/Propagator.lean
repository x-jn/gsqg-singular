/- Adapted in part from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/GraphAC.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   The interface uses the starting time first for partially applied paths. -/
module

public import GsqgSingular.PropagatorIVP
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! # Bidirectional linear evolution for ev:equation

For the equation X' = A(t)X + F(t) on [a,b], `flow hA s t` is the
operator Φ(t,s) of the paper. The time s is arbitrary in [a,b]. The
path `solveInt hA hF s x` accepts L¹ forcing, and `solve hA hF s x`
is its restriction to continuous sources.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {a b u s t : ℝ} {Φ : ℝ → ℝ → E →L[ℝ] E}

/-- The two-time fundamental solution, defined on the full square.
Here Φ t s sends data at s to the value at t. -/
structure Fundamental (A : ℝ → E →L[ℝ] E) (a b : ℝ) (Φ : ℝ → ℝ → E →L[ℝ] E) : Prop where
  continuous : ContinuousOn A (Icc a b)
  initial : ∀ u ∈ Icc a b, Φ u u = ContinuousLinearMap.id ℝ E
  deriv : ∀ u ∈ Icc a b, ∀ t ∈ Icc a b,
    HasDerivWithinAt (fun r => Φ r u) ((A t).comp (Φ t u)) (Icc a b) t

theorem propagator_exists (hc : ContinuousOn A (Icc a b)) :
    ∃ Φ, Fundamental A a b Φ := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let f := fun t (v : E →L[ℝ] E) => (A t).comp v
  have hl (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith K.toNNReal (f t) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_eq_norm, dist_eq_norm]
    have he : f t v - f t w = (A t).comp (v-w) := by
      ext; simp [f]
    rw [he]
    exact ((A t).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right ((hK t ht).trans (Real.le_coe_toNNReal K)) (norm_nonneg _))
  have hex (u : ℝ) (hu : u ∈ Icc a b) : ∃ X, Curve f a b X ∧
      X u = ContinuousLinearMap.id ℝ E :=
    curve_exists hl (fun _ => hc.clm_comp continuousOn_const) hu _
  choose! Ψ hΨ h₀ using hex
  exact ⟨fun t u => Ψ u t,hc,h₀,hΨ⟩

section Columns
omit [CompleteSpace E]
theorem Fundamental.column (h : Fundamental A a b Φ) (hu : u ∈ Icc a b) (x : E) :
    Curve (fun t => A t) a b (fun t => Φ t u x) := by
  intro t ht
  simpa using (h.deriv u hu t ht).clm_apply (hasDerivWithinAt_const _ _ x)

theorem Fundamental.represent (h : Fundamental A a b Φ) (hu : u ∈ Icc a b)
    {X : ℝ → E} (hX : Curve (fun t => A t) a b X)
    (hs : s ∈ Icc a b) : X s = Φ s u (X u) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuous
  have hl (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith K.toNNReal (A t) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (A t).le_of_opNorm_le ((hK t ht).trans (Real.le_coe_toNNReal _)) _
  exact curve_unique hl hX (h.column hu (X u)) hu (by simp [h.initial u hu]) hs

theorem Fundamental.unique (h : Fundamental A a b Φ)
    {Ψ : ℝ → ℝ → E →L[ℝ] E} (hΨ : Fundamental A a b Ψ)
    (hu : u ∈ Icc a b) (hs : s ∈ Icc a b) : Ψ s u = Φ s u := by
  ext x
  simpa [hΨ.initial u hu] using h.represent hu (hΨ.column hu x) hs

theorem Fundamental.cocycle (h : Fundamental A a b Φ) {v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hs : s ∈ Icc a b) :
    Φ s u = (Φ s v).comp (Φ v u) := by
  ext x
  exact h.represent hv (h.column hu x) hs

/-- The columns are absolutely continuous solutions in the convention of ev:equation. -/
theorem Fundamental.strong (h : Fundamental A a b Φ) (hu : u ∈ Icc a b) (x : E) :
    Solves A (fun _ => 0) a b u x (fun t => Φ t u x) := by
  have hc := h.column hu x
  have hd : DifferentiableOn ℝ (fun t => Φ t u x) (Icc a b) :=
    fun t ht => (hc t ht).differentiableWithinAt
  have hab := hu.1.trans hu.2
  have he : Φ u u x = x := by simp [h.initial u hu]
  refine ⟨?_,he,?_⟩
  · obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (h.continuous.clm_apply hd.continuousOn)
    have hl : LipschitzOnWith C.toNNReal (fun t => Φ t u x) (Icc a b) := by
      rcases hab.eq_or_lt with heq|hlt
      · rw [heq, Icc_self]
        intro v hv w hw
        rw [mem_singleton_iff.mp hv,mem_singleton_iff.mp hw]
        simp
      refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_derivWithin_le hd ?_
      intro t ht
      rw [(hc t ht).derivWithin (uniqueDiffOn_Icc hlt t ht)]
      exact NNReal.coe_le_coe.mp ((hC t ht).trans (Real.le_coe_toNNReal _))
    rw [← uIcc_of_le hab] at hl
    exact hl.absolutelyContinuousOnInterval
  · apply (ae_restrict_iff' measurableSet_Icc).mp
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [add_zero]
    exact (hc t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end Columns

variable (hA : ContinuousOn A (Icc a b))

/-- Transport from the first time argument to the second. -/
def flow (s t : ℝ) : E →L[ℝ] E := (propagator_exists hA).choose t s

theorem fundamental : Fundamental A a b (fun t s => flow hA s t) :=
  (propagator_exists hA).choose_spec

theorem flow_self_op (hs : s ∈ Icc a b) : flow hA s s = ContinuousLinearMap.id ℝ E :=
  (fundamental hA).initial _ hs

theorem flow_self (hs : s ∈ Icc a b) (x : E) : flow hA s s x = x := by
  rw [flow_self_op hA hs]
  rfl

theorem flow_op_deriv (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (flow hA s) ((A t).comp (flow hA s t)) (Icc a b) t :=
  (fundamental hA).deriv _ hs _ ht

theorem flow_continuousOn (hs : s ∈ Icc a b) :
    ContinuousOn (flow hA s) (Icc a b) :=
  fun t ht => (flow_op_deriv hA hs t ht).continuousWithinAt

theorem flow_deriv (hs : s ∈ Icc a b) (x : E) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => flow hA s r x) (A t (flow hA s t x)) (Icc a b) t :=
  (fundamental hA).column hs x t ht

theorem flow_solves (hs : s ∈ Icc a b) (x : E) :
    Solves A (fun _ => 0) a b s x (fun r => flow hA s r x) :=
  (fundamental hA).strong hs x

theorem flow_eq (hs : s ∈ Icc a b) {X : ℝ → E}
    (hX : ∀ t ∈ Icc a b, HasDerivWithinAt X (A t (X t)) (Icc a b) t)
    (ht : t ∈ Icc a b) : flow hA s t (X s) = X t :=
  ((fundamental hA).represent hs hX ht).symm

theorem flow_comp (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) :
    (flow hA u t).comp (flow hA s u) = flow hA s t :=
  ((fundamental hA).cocycle hs hu ht).symm

theorem flow_trans (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (ht : t ∈ Icc a b)
    (x : E) : flow hA u t (flow hA s u x) = flow hA s t x :=
  DFunLike.congr_fun (flow_comp hA hs hu ht) x

theorem flow_cancel (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E) :
    flow hA t s (flow hA s t x) = x :=
  (flow_trans hA hs ht hs x).trans (flow_self hA hs x)

theorem flow_ne_zero (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {x : E} (hx : x ≠ 0) :
    flow hA s t x ≠ 0 := by
  intro hz
  have he := flow_cancel hA hs ht x
  rw [hz, map_zero] at he
  exact hx he.symm

/-- An invertible continuous linear map in either direction. -/
def flowEquiv (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : E ≃L[ℝ] E where
  toLinearMap := (flow hA s t).toLinearMap
  invFun := flow hA t s
  left_inv := flow_cancel hA hs ht
  right_inv := flow_cancel hA ht hs
  continuous_toFun := (flow hA s t).continuous
  continuous_invFun := (flow hA t s).continuous

variable {F X Y : ℝ → E} {x : E}

include hA in
theorem mild_unique (hF : IntervalIntegrable F volume a b) (hs : s ∈ Icc a b)
    (hX : Mild A F a b s x X) (hY : Mild A F a b s x Y) : EqOn X Y (Icc a b) := by
  obtain ⟨_, _, hu⟩ := mild_exists_unique hA hF hs x
  exact (hu _ hX).symm.trans (hu _ hY)

include hA in
theorem solves_unique (hF : IntervalIntegrable F volume a b) (hs : s ∈ Icc a b)
    (hX : Solves A F a b s x X) (hY : Solves A F a b s x Y) : EqOn X Y (Icc a b) :=
  mild_unique hA hF hs ((solves_iff_mild hA hF hs).mp hX) ((solves_iff_mild hA hF hs).mp hY)

include hA in
/-- The guard on the integrability hypothesis avoids requiring any data
on the reversed interval when the original interval is empty. -/
theorem paths_exist (hF : a ≤ b → IntervalIntegrable F volume a b) :
    ∃ P : ℝ → E → ℝ → E, ∀ s ∈ Icc a b, ∀ x, Mild A F a b s x (P s x) := by
  have hex (s : ℝ) (hs : s ∈ Icc a b) (x : E) : ∃ X, Mild A F a b s x X :=
    let ⟨X,hX,_⟩ := mild_exists_unique hA (hF (hs.1.trans hs.2)) hs x
    ⟨X,hX⟩
  choose! P hP using hex
  exact ⟨P, hP⟩

/-- Solution for a Bochner integrable source. -/
def solveInt (hF : IntervalIntegrable F volume a b) (s : ℝ) (x : E) : ℝ → E :=
  (paths_exist hA (fun _ => hF)).choose s x

theorem solveInt_mild (hF : IntervalIntegrable F volume a b) (hs : s ∈ Icc a b) (x : E) :
    Mild A F a b s x (solveInt hA hF s x) :=
  (paths_exist hA (fun _ => hF)).choose_spec s hs x

theorem solveInt_solves (hF : IntervalIntegrable F volume a b) (hs : s ∈ Icc a b) (x : E) :
    Solves A F a b s x (solveInt hA hF s x) :=
  (solves_iff_mild hA hF hs).mpr (solveInt_mild hA hF hs x)

theorem solveInt_self (hF : IntervalIntegrable F volume a b) (hs : s ∈ Icc a b) (x : E) :
    solveInt hA hF s x s = x :=
  (solveInt_solves hA hF hs x).2.1

theorem solveInt_continuousOn (hF : IntervalIntegrable F volume a b)
    (hs : s ∈ Icc a b) (x : E) : ContinuousOn (solveInt hA hF s x) (Icc a b) :=
  (solveInt_mild hA hF hs x).1

/-- Classical path for a continuous source, with one-sided derivatives at endpoints. -/
def solve (hF : ContinuousOn F (Icc a b)) (s : ℝ) (x : E) : ℝ → E :=
  (paths_exist hA (fun hab => hF.intervalIntegrable_of_Icc hab)).choose s x

theorem solve_eq_solveInt (hF : ContinuousOn F (Icc a b))
    (hi : IntervalIntegrable F volume a b) : solve hA hF = solveInt hA hi := rfl

theorem solve_mild (hF : ContinuousOn F (Icc a b)) (hs : s ∈ Icc a b) (x : E) :
    Mild A F a b s x (solve hA hF s x) :=
  solveInt_mild hA (hF.intervalIntegrable_of_Icc (hs.1.trans hs.2)) hs x

theorem solve_solves (hF : ContinuousOn F (Icc a b)) (hs : s ∈ Icc a b) (x : E) :
    Solves A F a b s x (solve hA hF s x) :=
  solveInt_solves hA (hF.intervalIntegrable_of_Icc (hs.1.trans hs.2)) hs x

theorem solve_self (hF : ContinuousOn F (Icc a b)) (hs : s ∈ Icc a b) (x : E) :
    solve hA hF s x s = x :=
  (solve_solves hA hF hs x).2.1

theorem solve_continuousOn (hF : ContinuousOn F (Icc a b))
    (hs : s ∈ Icc a b) (x : E) : ContinuousOn (solve hA hF s x) (Icc a b) :=
  (solve_mild hA hF hs x).1

theorem solve_deriv (hF : ContinuousOn F (Icc a b)) (hs : s ∈ Icc a b)
    (x : E) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (solve hA hF s x) (A t (solve hA hF s x t) + F t) (Icc a b) t := by
  have hX := solve_mild hA hF hs x
  have hc := (hA.clm_apply hX.1).add hF
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  have hi := (hc.mono (uIcc_subset_Icc hs ht)).intervalIntegrable (μ := volume)
  have hd : HasDerivWithinAt (fun w => ∫ r in s..w, A r (solve hA hF s x r) + F r)
      (A t (solve hA hF s x t) + F t) (Icc a b) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hi
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact (hd.const_add x).congr_of_mem hX.2 ht

theorem solve_unique (hF : ContinuousOn F (Icc a b)) (hs : s ∈ Icc a b)
    (hX : ∀ t ∈ Icc a b, HasDerivWithinAt X (A t (X t) + F t) (Icc a b) t)
    (hx : X s = x) : EqOn X (solve hA hF s x) (Icc a b) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hl (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith K.toNNReal (fun v => A t v + F t) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (A t).le_of_opNorm_le ((hK t ht).trans (Real.le_coe_toNNReal _)) _
  exact curve_unique hl hX (solve_deriv hA hF hs x) hs (hx.trans (solve_self hA hF hs x).symm)

end GsqgSingular.Propagator
