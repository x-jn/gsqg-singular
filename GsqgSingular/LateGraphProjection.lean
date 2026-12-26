/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphBounds

@[expose] public section

/-!
# Projection and zero-mode normalization in the finite selection

Once the differentiated graph is chosen, the additive constant is
fixed by the left endpoint. The integral of the actual forcing gives
the missing horizontal mean.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 640000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet Capped Propagator
open WeightedStep (extend extend_on)

variable {P : Moving} {K C R T V α ε E L Q : ℝ} {m : ℕ} {G : Grid}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem Moving.project_eq {I : Set ℤ} {Y : Set ℝ} [CompactSpace Y]
    {u : P.Paths G K Y m} (h : ∀ j ∉ I, coeff u j = 0) :
    (project G (ENNReal.ofReal K) P.W I).map Y m u = u := by
  refine Capped.ext fun j => ?_
  rw [project_coeff]
  by_cases hj : j ∈ I
  · exact indicator_of_mem hj _
  exact (indicator_of_notMem hj _).trans (h j hj).symm

namespace Moving.Inverse
variable {Y : Set ℝ} [CompactSpace Y] {O : Observation Y m H}
  {N U X D : P.Paths G K Y m}

theorem graph_off (h : P.Inverse O N U X D C R T V) :
    ∀ j ∉ active G K, coeff X j = 0 := by
  intro j hj
  rw [← h.horizontal]
  by_cases he : j = 0
  · rw [he,G.freq_zero,symbol_zero]
    refine ContinuousMap.ext fun t => ?_
    change (0:ℂ) • coeff U 0 t = 0
    exact zero_smul ℂ _
  rw [h.support j (fun hb => hj ⟨he,hb⟩)]
  refine ContinuousMap.ext fun _ => ?_
  change symbol (G.freq j) • (0 : Jet Y m) = 0
  exact smul_zero _

theorem projected (h : P.Inverse O N U X D C R T V) :
    (project G (ENNReal.ofReal K) P.W (band G K)).map Y m U = U ∧
    (project G (ENNReal.ofReal K) P.W (active G K)).map Y m X = X :=
  ⟨h.project_eq,Moving.project_eq h.graph_off⟩

theorem nonzero (h : P.Inverse O N U X D C R T V) {j : ℤ} (hj : j ≠ 0) :
    coeff U j = (symbol (G.freq j))⁻¹ • coeff X j :=
  by rw [h.formula,primitive,ite_eq_right (freq_ne G hj)]

theorem zero (h : P.Inverse O N U X D C R T V) :
    coeff U 0 = P.integralPath (coeff D 0) := by
  rw [h.formula,G.freq_zero,primitive,ite_eq_left rfl]

end Moving.Inverse

namespace Motion.Solution
variable {A : Motion L E} {φ : ℝ → ℝ} {w : StripProfile α ε φ}
  {hm : 0 < m} {hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q}
  {O : Observation (domain ε) m H} {b c : ℕ}
  {N U U' X : (A.clock α b c).Paths G K (domain ε) m}

theorem unique (h : A.Solution w hm hp b c O N U X C)
    (h' : A.Solution w hm hp b c O N U' X C) : U = U' :=
  Capped.ext fun j => (h.formula j).trans (h'.formula j).symm

theorem projected (h : A.Solution w hm hp b c O N U X C) :
    let P := A.clock α b c
    let S := (project G (ENNReal.ofReal K) P.W (band G K)).map (domain ε) m
    S U = U ∧ S X = X ∧ S (A.right w hm hp b c N X) = A.right w hm hp b c N X := by
  intro P S
  have hx := Moving.Inverse.graph_off h
  exact ⟨Moving.project_eq h.support,Moving.project_eq (fun j hj => hx j (fun hj' => hj hj'.2)),
    Moving.project_eq (fun _ hj => (A.stretch α b c).velocity_off
      (A.full w hm hp b c) N X hx hj)⟩

theorem mean (h : A.Solution w hm hp b c O N U X C) (hK : 0 ≤ K)
    (t : (A.clock α b c).Time) :
    coeff U 0 t = ∫ s in A.s..t.val, (A.lam s : ℂ) • extend (coeff N 0) s := by
  let P := A.clock α b c
  rw [Moving.Inverse.zero h,Moving.integralPath_apply,Moving.timeInt]
  apply intervalIntegral.integral_congr
  intro s hs
  have ht : s ∈ Icc P.a 0 := uIcc_subset_Icc P.left.property t.property hs
  change extend (coeff (A.right w hm hp b c N X) 0) s = (A.lam s:ℂ) • extend (coeff N 0) s
  rw [extend_on _ ht,extend_on _ ht]
  exact (A.stretch α b c).velocity_zero (A.full w hm hp b c)
    N X (Moving.Inverse.graph_off h) hK ⟨s,ht⟩

end Motion.Solution
end GsqgSingular.LateGraph
