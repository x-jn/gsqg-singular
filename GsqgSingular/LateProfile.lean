/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelComparison

@[expose] public section

/-!
# The physical profile of a localized graph

The perturbation is compactly supported, even though the slow graph
need not decay horizontally. We retain the stronger plateau margins
used when starting the early problem from its terminal value.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.LateProfile
open GraphLevel

variable {e t t' R r : ℝ} {p lam lam' : ℝ → ℝ} {I J : Set ℝ}
  {Z Z' : Event → ℝ}

def Thin (e : ℝ) (Z : Event → ℝ) (t : ℝ) : Prop :=
  ∀ x, ∀ y ∈ bands e, |Z ((t,x),y)| ≤ 1/32

theorem agrees_at (A : Admissible e I p Z) (A' : Admissible e J p Z') (z : Point)
    (h : ∀ y ∈ bands e, Z ((t,lam t*z.1),y) = Z' ((t',lam' t'*z.1),y)) :
    scalarPath p lam Z t z = scalarPath p lam' Z' t' z := by
  change W p lam Z ((t,z.1),z.2) = W p lam' Z' ((t',z.1),z.2)
  rw [A.profile_formula,A'.profile_formula]
  apply setIntegral_congr_fun (show MeasurableSet (bands e) from
    (show MeasurableSet (plus e) from measurableSet_Icc).union measurableSet_Icc)
  intro y hy
  simp only [indicator,mem_ofPred_eq,h y hy]

theorem core (A : Admissible e I p Z) (hn : Normalized e p)
    (hz : Thin e Z t) (z : Point) (hy : |z.2| ≤ 86/100) :
    scalarPath p lam Z t z = 1 := by
  change W p lam Z ((t,z.1),z.2) = 1
  rw [W_eq_profile,profile]
  have hmass : (∫ y, (plus e).indicator p y) = 1 := by
    rw [integral_indicator (show MeasurableSet (plus e) from measurableSet_Icc),hn.mass]
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans hmass
  by_cases hp : y ∈ plus e
  · have h := (abs_le.mp (hz (lam t*z.1) y (Or.inl hp))).1
    have h' : z.2 < y + Z ((t,lam t*z.1),y) := by
      linarith only [h,A.narrow,show 1-e ≤ y from hp.1,(abs_le.mp hy).2]
    rw [indicator_of_mem hp]
    exact indicator_of_mem h' _
  rw [indicator_of_notMem hp]
  by_cases hm : y ∈ minus e
  · have h := (abs_le.mp (hz (lam t*z.1) y (Or.inr hm))).2
    exact indicator_of_notMem (show ¬ z.2 < y + Z ((t,lam t*z.1),y) by
      linarith only [h,A.narrow,show y ≤ -1+e from hm.2,(abs_le.mp hy).1]) _
  simp [indicator,A.support_bands (show y ∉ bands e from fun h => h.elim hp hm)]

private theorem height (he : e ≤ 1/10) (hz : Thin e Z t)
    (x y : ℝ) (hy : y ∈ bands e) :
    |y + Z ((t,x),y)| < 114/100 := by
  have h := hz x y hy
  apply (abs_add_le _ _).trans_lt
  have hy' : |y| ≤ 1 + e := by
    rcases hy with hy | hy
    · exact abs_le.mpr ⟨by linarith [show 1-e ≤ y from hy.1],hy.2⟩
    · exact abs_le.mpr ⟨by linarith [show -1-e ≤ y from hy.1],
        by linarith [show y ≤ -1+e from hy.2]⟩
  linarith only [he,h,hy']

theorem exterior (A : Admissible e I p Z) (hz : Thin e Z t) (z : Point)
    (hy : 114/100 ≤ |z.2|) : scalarPath p lam Z t z = 0 := by
  change W p lam Z ((t,z.1),z.2) = 0
  rw [W_eq_profile,profile]
  rcases le_total 0 z.2 with h|h
  · rw [abs_of_nonneg h] at hy
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun y => ?_
    by_cases hb : y ∈ bands e
    · exact indicator_of_notMem (show ¬ z.2 < y + Z ((t,lam t*z.1),y) from
        not_lt.mpr ((abs_lt.mp (height A.narrow hz (lam t*z.1) y hb)).2.le.trans hy)) _
    simp [indicator,A.support_bands hb]
  rw [abs_of_nonpos h] at hy
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans A.zero
  by_cases hb : y ∈ bands e
  · exact indicator_of_mem (show z.2 < y + Z ((t,lam t*z.1),y) by
      linarith only [hy,(abs_lt.mp (height A.narrow hz (lam t*z.1) y hb)).1]) _
  simp [indicator,A.support_bands hb]

theorem shape_of_profile (A : Admissible e I p Z) (hn : Normalized e p)
    (hi : UniqueDiffOn ℝ I) (ht : t ∈ I) (hz : Thin e Z t)
    (ho : ∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y)) :
    let w := scalarPath p lam Z t
    (∀ z, w z ∈ Icc (0:ℝ) 1) ∧ Function.Even w ∧
    (∀ z, |z.2| ≤ 86/100 → w z = 1) ∧ (∀ z, 114/100 ≤ |z.2| → w z = 0) :=
  ⟨fun z => (A.W_bounds ht z.1 z.2 hn.upper hn.mass).1, A.slice_even hi ht ho,
    core A hn hz, exterior A hz⟩

/-- The physical support of the perturbation lies in these two rectangles. -/
def shell (R : ℝ) : Set Point :=
  {z | |z.1| ≤ R ∧ 86/100 ≤ |z.2| ∧ |z.2| ≤ 114/100}

theorem shell_closed (R : ℝ) : IsClosed (shell R) :=
  (isClosed_le continuous_fst.abs continuous_const).inter
    ((isClosed_le continuous_const continuous_snd.abs).inter
      (isClosed_le continuous_snd.abs continuous_const))

theorem shell_subset (R : ℝ) : shell R ⊆ Icc (-R,-2) (R,2) := by
  intro z hz
  have hh := abs_le.mp hz.1
  have hv := abs_le.mp hz.2.2
  exact ⟨⟨hh.1,by linarith [hv.1]⟩,⟨hh.2,by linarith [hv.2]⟩⟩

theorem localized (A : Admissible e I p Z) (A' : Admissible e J p Z')
    (hn : Normalized e p) (hz : Thin e Z t) (hz' : Thin e Z' t')
    (hl : ∀ X, R < |X| → ∀ y ∈ bands e, Z ((t,lam t*X),y) = Z' ((t',lam' t'*X),y)) :
    tsupport (scalarPath p lam Z t - scalarPath p lam' Z' t') ⊆ shell R := by
  apply closure_minimal _ (shell_closed R)
  intro z hne
  have h : scalarPath p lam Z t z ≠ scalarPath p lam' Z' t' z := sub_ne_zero.mp hne
  refine ⟨le_of_not_gt fun hX => h (agrees_at A A' z (hl z.1 hX)),?_,?_⟩
  · exact le_of_not_gt fun hY => h ((core A hn hz z hY.le).trans (core A' hn hz' z hY.le).symm)
  · exact le_of_not_gt fun hY => h ((exterior A hz z hY.le).trans (exterior A' hz' z hY.le).symm)

/-- The horizontal cutoff in graph coordinates has a strict margin. -/
theorem from_packet {L : ℝ} (hl : 0 < L) (hfreq : L ≤ lam t) (hR : r < L * R)
    (h : ∀ x, r < |x| → ∀ y ∈ bands e, Z ((t,x),y) = Z' ((t,x),y))
    (X : ℝ) (hx : R ≤ |X|) :
    ∀ y ∈ bands e, Z ((t,lam t*X),y) = Z' ((t,lam t*X),y) := by
  apply h
  rw [abs_mul,abs_of_pos (hl.trans_le hfreq)]
  exact hR.trans_le ((mul_le_mul_of_nonneg_left hx hl.le).trans
    (mul_le_mul_of_nonneg_right hfreq (abs_nonneg X)))

/-- The same support works for all spatial derivatives and for the
one-sided time derivative of the difference. -/
theorem derivative_support {u : Path} (ht : t ∈ I)
    (hs : ∀ s ∈ I, tsupport (u s) ⊆ shell R) (k : ℕ) :
    tsupport (iteratedFDeriv ℝ k (u t)) ⊆ shell R ∧
    tsupport (iteratedFDeriv ℝ k (fun z => derivWithin (fun s => u s z) I t)) ⊆ shell R := by
  refine ⟨(tsupport_iteratedFDeriv_subset k).trans (hs t ht),
    (tsupport_iteratedFDeriv_subset k).trans (closure_minimal ?_ (shell_closed R))⟩
  intro z hne
  by_contra hz
  have he : EqOn (fun s => u s z) (fun _ => (0:ℝ)) I := by
    exact fun s hs' => by_contra fun h => hz (hs s hs' (subset_tsupport _ h))
  apply hne
  change derivWithin (fun s => u s z) I t = 0
  rw [derivWithin_congr he (he ht)]
  exact congrFun (derivWithin_fun_const _ _) t

end GsqgSingular.LateProfile
