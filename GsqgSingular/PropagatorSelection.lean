module

public import GsqgSingular.PropagatorTrace
public import GsqgSingular.Hyperplane

@[expose] public section

/-! # Identification of the terminal selection in ev:cont

The graph equation and energy equation are related by a bounded
intertwining map. In particular the denominator in ev:init is nonzero
for a nonzero energy-space terminal value. The endpoint expression in
`traceInitial` equals the original bracket integral exactly.
-/

noncomputable section

namespace GsqgSingular.Propagator

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open Hyperplane

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b s t β : ℝ} {A : ℝ → E →L[ℝ] E} {F : ℝ → E}
    (hA : ContinuousOn A (Icc a b)) (hF : IntervalIntegrable F volume a b)
    (ι : E →L[ℝ] H) (R : E →L[ℝ] E)
    (S : Evolution H s t β)

omit [CompleteSpace E] in
theorem Solves.restrict {r : ℝ} {X : ℝ → E} {x : E}
    (hX : Solves A F a b r x X) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    Solves A F s t r x X := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  refine ⟨hX.1.mono (uIcc_subset_uIcc (Icc_subset_uIcc hs)
    (Icc_subset_uIcc (Icc_subset_Icc_left hs.1 ht))),hX.2.1,?_⟩
  filter_upwards [hX.2.2] with u hu
  exact fun hv => hu (hsub hv)

/-- Equality in the energy space of the backward graph trajectory and
the normal transported from its terminal vector. -/
theorem backward_eq_auxiliary (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hcomm : ∀ r ∈ Icc s t, ∀ x, ι (A r x) = S.A r (ι x)) (y : E) :
    EqOn (fun r => ι (flow hA t r y)) (S.auxiliary (ι y)) (Icc s t) := by
  have ht' := Icc_subset_Icc_left hs.1 ht
  have hp := intertwine ι hcomm (Solves.restrict (flow_solves hA ht' y) hs ht)
  have hp' : Solves S.A (fun _ => 0) s t t (ι y) (fun r => ι (flow hA t r y)) := by
    simpa only [map_zero] using hp
  have hu := right_mem_Icc.mpr ht.1
  exact solves_unique S.contA intervalIntegrable_const hu hp' (flow_solves S.contA hu _)

theorem trace_den_ne_zero (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hcomm : ∀ r ∈ Icc s t, ∀ x, ι (A r x) = S.A r (ι x))
    {y : E} (hy : ι y ≠ 0) : ι (flow hA t s y) ≠ 0 := by
  have he := backward_eq_auxiliary hA ι S hs ht hcomm y (left_mem_Icc.mpr ht.1)
  exact fun h => S.auxiliary_nonzero hy (left_mem_Icc.mpr ht.1) (he.symm.trans h)

/-- The correction contributed by the L¹ source is the final bracket
of the zero-initial-value solution. -/
theorem terminal_source (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hcomm : ∀ r ∈ Icc s t, ∀ x, ι (A r x) = S.A r (ι x)) (y : E) :
    ⟪S.J.op (ι y), ι (solveInt hA hF s 0 t)⟫ =
      ∫ r in s..t, bracket S.J (S.auxiliary (ι y) r) (ι (F r)) := by
  have hp := intertwine ι hcomm (Solves.restrict (solveInt_solves hA hF hs 0) hs ht)
  have hX : S.Orbit (fun r => ι (F r)) (fun r => ι (solveInt hA hF s 0 r)) :=
    ⟨hp.1,hp.2.2⟩
  have h := Evolution.bracket_integral (S.auxiliary_orbit ht.1 (ι y)) hX
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  simpa only [S.auxiliary_final ht.1,solveInt_self hA hF hs,map_zero,bracket,
    inner_zero_right,sub_zero] using h

theorem traceInitial_eq (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hcomm : ∀ r ∈ Icc s t, ∀ x, ι (A r x) = S.A r (ι x))
    (hrot : ∀ x, ι (R x) = S.J.op (ι x)) (y : E) (z : ℝ) :
    ι (traceInitial hA hF ι R S.J.op s t y z) =
      S.initial (ι y) z (fun r => ι (F r)) := by
  have he : ι (flow hA t s y) = S.auxiliary (ι y) s :=
    backward_eq_auxiliary hA ι S hs ht hcomm y (left_mem_Icc.mpr ht.1)
  rw [traceInitial,map_smul,hrot,he,terminal_source hA hF ι S hs ht hcomm y]
  rfl

/-- The actual graph-space solution maps to the energy-space selection
throughout the active subinterval. -/
theorem tracePath_eq_selected (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hcomm : ∀ r ∈ Icc s t, ∀ x, ι (A r x) = S.A r (ι x))
    (hrot : ∀ x, ι (R x) = S.J.op (ι x)) (y : E) (z : ℝ)
    (hG : IntervalIntegrable (fun r => ι (F r)) volume s t) :
    EqOn (fun r => ι (tracePath hA hF ι R S.J.op s t y z r))
      (S.selected (ι y) z hG) (Icc s t) := by
  have hp := intertwine ι hcomm (Solves.restrict
    (tracePath_solves hA hF ι R S.J.op hs t y z) (left_mem_Icc.mpr hs.2) ht)
  rw [traceInitial_eq hA hF ι R S hs ht hcomm hrot y z] at hp
  have hu := left_mem_Icc.mpr ht.1
  exact solves_unique S.contA hG hu hp (solveInt_solves S.contA hG hu _)

/-- The selected graph path attains its prescribed moving scalar bracket. -/
theorem tracePath_terminal (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hcomm : ∀ r ∈ Icc s t, ∀ x, ι (A r x) = S.A r (ι x))
    (hrot : ∀ x, ι (R x) = S.J.op (ι x)) {y : E} (hy : ι y ≠ 0) (z : ℝ) :
    bracket S.J (ι y) (ι (tracePath hA hF ι R S.J.op s t y z t)) = z := by
  have hi := hF.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hs)
    (Icc_subset_uIcc (Icc_subset_Icc_left hs.1 ht)))
  have hG : IntervalIntegrable (fun r => ι (F r)) volume s t :=
    ⟨ι.integrable_comp hi.1,ι.integrable_comp hi.2⟩
  have he : ι (tracePath hA hF ι R S.J.op s t y z t) = S.selected (ι y) z hG t :=
    tracePath_eq_selected hA hF ι R S hs ht hcomm hrot y z hG (right_mem_Icc.mpr ht.1)
  rw [he,S.selected_terminal ht.1 hy]

section Energy

variable {B : ℝ → H →L[ℝ] H} {G : ℝ → H}
    (hB : ContinuousOn B (Icc a b)) (hG : IntervalIntegrable G volume a b)
    (U : Evolution H s b β)

/-- In the energy space itself, the common-horizon representation is
the extension by the trace of the original solution on its own interval. -/
theorem tracePath_eq_extendLeft (hs : s ∈ Icc a b) (hU : EqOn B U.A (Icc s b))
    (y : H) (z : ℝ) :
    EqOn (tracePath hB hG (ContinuousLinearMap.id ℝ H) U.J.op U.J.op s b y z)
      (extendLeft s (U.selected y z (restrict_integrable hs hG))) (Icc a b) := by
  have hc : ∀ r ∈ Icc s b, ∀ x, (ContinuousLinearMap.id ℝ H) (B r x) =
      U.A r (ContinuousLinearMap.id ℝ H x) := fun _ hr x => DFunLike.congr_fun (hU hr) x
  have he := tracePath_eq_selected hB hG (ContinuousLinearMap.id ℝ H) U.J.op U hs
    (right_mem_Icc.mpr hs.2) hc (fun _ => rfl) y z (restrict_integrable hs hG)
  intro r hr
  have hw : max s r ∈ Icc s b := ⟨le_max_left _ _,max_le hs.2 hr.2⟩
  simpa only [ContinuousLinearMap.id_apply,tracePath,extendLeft,max_eq_right hw.1]
    using he hw

include hB in
/-- Continuity in ev:cont for the actual energy-space terminal selection.
The active left endpoint and the scalar and normal at the terminal
endpoint may move. The rotations coincide and the operator fields have
continuous extensions to the common horizon, converging in L¹. -/
theorem selected_tendstoUniformlyOn
    {I : Type*} {l : Filter I} {B' : I → ℝ → H →L[ℝ] H} {G' : I → ℝ → H}
    {s' z' β' : I → ℝ} {y' : I → H} {y : H} {z : ℝ}
    (hB' : ∀ i, ContinuousOn (B' i) (Icc a b))
    (hG' : ∀ i, IntervalIntegrable (G' i) volume a b)
    (U' : ∀ i, Evolution H (s' i) b (β' i))
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b)
    (hU : EqOn B U.A (Icc s b)) (hU' : ∀ i, EqOn (B' i) (U' i).A (Icc (s' i) b))
    (hJ' : ∀ i, (U' i).J.op = U.J.op) (hne : y ≠ 0)
    (ha : Tendsto (fun i => ∫ v in a..b, ‖B v - B' i v‖) l (𝓝 0))
    (hf : Tendsto (fun i => ∫ v in a..b, ‖G v - G' i v‖) l (𝓝 0))
    (hu : Tendsto s' l (𝓝 s)) (hy : Tendsto y' l (𝓝 y)) (hz : Tendsto z' l (𝓝 z)) :
    TendstoUniformlyOn (fun i => extendLeft (s' i) ((U' i).selected (y' i) (z' i)
      (restrict_integrable (hs' i) (hG' i))))
      (extendLeft s (U.selected y z (restrict_integrable hs hG))) l (Icc a b) := by
  have hb := right_mem_Icc.mpr (hs.1.trans hs.2)
  have h := tracePath_tendstoUniformlyOn hB hG (ContinuousLinearMap.id ℝ H) U.J.op U.J.op
    hB' hG' hs hs' hb (fun _ => hb) (flow_ne_zero hB hb hs hne) ha hf hu
    (tendsto_const_nhds (x := b)) hy hz
  refine (h.congr_right (tracePath_eq_extendLeft hB hG U hs hU y z)).congr
    (.of_forall fun i => ?_)
  simpa only [hJ' i] using
    tracePath_eq_extendLeft (hB' i) (hG' i) (U' i) (hs' i) (hU' i) (y' i) (z' i)

end Energy
end GsqgSingular.Propagator
