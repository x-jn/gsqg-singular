/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphSolver

@[expose] public section

/-!
# Finite horizontal inverse on the actual clock

The price is fixed before choosing the cap, lattice or source. The
projected family specifies every coefficient of X. Thus observations,
symmetry and continuity can all be transported for this same solution.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set MeasureTheory Real Filter
namespace GsqgSingular.LateGraph.Motion.Solver
open Horizontal VerticalJet Propagator Hyperplane WeightedStep Capped
open Band (density Scales)
open FirstScale (growth duration)

variable {L E α ε R Q K C : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {w : StripProfile α ε φ} {σ : Scales (α-1) R ε} {m b c : ℕ}
  {A : Motion L E} {G : Grid}
  {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
  {F : Family ε m A.s} (p : A.Solver w σ m b c C U Y F)

include p

theorem selected (hK : 0 ≤ K) (N : (A.clock α b c).Paths G K (domain ε) m) :
    ∃ X : (A.clock α b c).Paths G K (domain ε) m,
      coeff X = projected G K F (coeff N) ∧
      ((A.clock α b c).Z (observation w σ m)).mass X ≤
        Motion.price φ α m C * (A.clock α b c).Y (observation w σ m) N := by
  let P := A.clock α b c
  let f := projected G K F (coeff N)
  let v := latticePath G K F (coeff N) (-(P.Q^2))
  have he (n : ℤ) (t : P.Time) : v n (P.lift t) = f n t := by
    change common (-(P.Q^2)) (f n) (P.lift t) = _
    rw [common_apply]
    change extend (f n) (max A.s t.val) = _
    rw [max_eq_right (show A.s ≤ t.val from t.property.1)]
    exact extend_on _ (show t.val ∈ Icc A.s 0 from t.property)
  have hz (n : ℤ) (hn : n ∉ active G K) : v n = 0 :=
    lattice_out G K _ _ hn _
  refine P.selected (observation w σ m) (energyMap w σ m) (sqrt_energyMap w σ)
    hK p.large p.order p.duration_le p.nonneg N f v he hz ?_
  intro n hn
  unfold v
  rw [lattice_in G K _ _ hn]
  exact p.bound _ _ _ hK hn.2

theorem responds (k : ℝ) (N : Course ε m A.s) :
    (A.stretch α b c).Responds w A.shearPath k N (F k N) := by
  intro t
  have h := p.chosen.1 k N t t.property
  rw [StripProfile.jetForcing,extend_on N t.property,extend_on (F k N) t.property] at h
  exact h

theorem smooth_bound (k : ℝ) (N : Course ε m A.s) :
    ‖extend (F k N) A.s‖ ≤ initialPrice α m L E * ‖w.embed m (extend (F k N) A.s)‖ := by
  obtain ⟨x,hx,hb⟩ := p.smooth k N
  rwa [w.embed_injective m hx] at hb

theorem initial (hK : 0 ≤ K) (N X : (A.clock α b c).Paths G K (domain ε) m)
    (hx : coeff X = projected G K F (coeff N)) :
    (A.clock α b c).Initial (observation w σ m) N X (initialPrice α m L E) (tinyPrice L E) := by
  let P := A.clock α b c
  have he (j : ℤ) (hj : j ∈ active G K) :
      coeff X j P.left = extend (F (G.freq j) (coeff N j)) A.s := by
    rw [hx,projected_in G K _ _ hj,extend_on _ (left_mem_Icc.mpr A.negative.le)]
    rfl
  have hz (j : ℤ) (hj : j ∉ active G K) : coeff X j P.left = 0 := by
    rw [hx,projected_out G K _ _ hj]
    rfl
  refine ⟨pow_nonneg (scaleQ_pos L).le _,pow_nonneg (scaleQ_pos L).le _,?_,?_,?_⟩
  · intro j hbig
    by_cases hj : j ∈ active G K
    · exact (he j hj).trans (p.high _ _ hbig)
    exact hz j hj
  · intro j _
    by_cases hj : j ∈ active G K
    · rw [he j hj]
      exact p.smooth_bound _ _
    rw [hz j hj,norm_zero,map_zero,norm_zero,mul_zero]
  · intro j _ ht
    by_cases hj : j ∈ active G K
    · rw [he j hj]
      exact p.tiny _ _ _ hK hj.2 ht
    rw [hz j hj,map_zero,norm_zero]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (pow_nonneg (scaleQ_pos L).le _) (abs_nonneg _))
      (mul_nonneg P.Γpos.le P.re_pos.le)) (P.early_nonneg ..)

theorem solve (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hK : 0 ≤ K) (N : (A.clock α b c).Paths G K (domain ε) m) :
    ∃ V X : (A.clock α b c).Paths G K (domain ε) m,
      A.Solution w hm hp b c (observation w σ m) N V X (Motion.price φ α m C) ∧
      coeff X = projected G K F (coeff N) := by
  obtain ⟨X,hx,hb⟩ := p.selected hK N
  have hz (j : ℤ) (hj : j ∉ active G K) : coeff X j = 0 := by
    rw [hx,projected_out G K _ _ hj]
    rfl
  have he (j : ℤ) (hj : j ∈ active G K) :
      (A.stretch α b c).Responds w A.shearPath (G.freq j) (coeff N j) (coeff X j) := by
    rw [hx,projected_in G K _ _ hj]
    exact p.responds _ _
  obtain ⟨V,hV⟩ := (A.stretch α b c).primitive w hm hp A.shearPath (observation w σ m)
    hK N X (p.initial hK N X hx) hz he hb
  exact ⟨V,X,hV,hx⟩

end GsqgSingular.LateGraph.Motion.Solver
