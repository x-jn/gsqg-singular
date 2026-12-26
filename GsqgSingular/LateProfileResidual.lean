/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfilePullback
public import GsqgSingular.LateProfileTrace
public import GsqgSingular.GraphLevelResidual

@[expose] public section

/-!
# A high-order material error estimate in physical variables

Both bands are included, with the error matched only on the moving
sheets. The assumptions are on the graphs, before inversion. The
constant is independent of the interval, cutoff radius, frequency,
external field and residual.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff NNReal
namespace GsqgSingular.LateProfile
open GraphLevel GraphLevel.Estimates

variable {m : ℕ} {e B a b : ℝ} {p : ℝ → ℝ}

def Matches (e : ℝ) (p : ℝ → ℝ) (f r u : Field) : Prop :=
  ∀ z : Point, ∃ v : ℝ,
    (∀ y ∈ bands e, z.2 = y + f (z.1,y) → r (z.1,y) = v) ∧
    u z = -v * fderiv ℝ (scalar p f) z (0,1)

theorem component_support {s w : Set ℝ} (hd : Disjoint s w)
    (hs : ∀ y, y ∉ interior s ∪ interior w → p y = 0) :
    ∀ y, y ∉ interior s → s.indicator p y = 0 := by
  intro y hy
  by_cases h : y ∈ s
  · rw [indicator_of_mem h]
    exact hs y (fun he => he.elim hy
      (fun h' => Set.disjoint_left.mp hd h (interior_subset h')))
  · exact indicator_of_notMem h _

theorem matched_eq {f r u : Field} (ha : Regular (1-e) (1+e) f)
    (hb : Regular (-1-e) (-1+e) f) (hp : Continuous p)
    (hs : (plus e).indicator p + (minus e).indicator p = p)
    (hp₁ : Continuous ((plus e).indicator p))
    (hs₁ : ∀ y, y ∉ interior (plus e) → (plus e).indicator p y = 0)
    (hp₂ : Continuous ((minus e).indicator p))
    (hs₂ : ∀ y, y ∉ interior (minus e) → (minus e).indicator p y = 0)
    (h : Matches e p f r u) :
    u = response ha ((plus e).indicator p) r + response hb ((minus e).indicator p) r := by
  have hi₁ : Integrable ((plus e).indicator p) :=
    (integrable_indicator_iff (show MeasurableSet (plus e) from measurableSet_Icc)).mpr
      hp.integrableOn_Icc
  have hi₂ : Integrable ((minus e).indicator p) :=
    (integrable_indicator_iff (show MeasurableSet (minus e) from measurableSet_Icc)).mpr
      hp.integrableOn_Icc
  funext z
  obtain ⟨v,hv,hu⟩ := h z
  have hd := (gradient ha hi₁ hp₁ hs₁ z).add (gradient hb hi₂ hp₂ hs₂ z)
  rw [← split_scalar ha hb hp hs,hd.fderiv] at hu
  rw [hu,Pi.add_apply,response_eq ha hs₁ r z v (fun y hy => hv y (Or.inl hy)),
    response_eq hb hs₂ r z v (fun y hy => hv y (Or.inr hy)),← mul_add]
  rfl

theorem pullback_bound (he : 0 < e) (he' : e ≤ 1/10) (m : ℕ) (hB : 0 ≤ B)
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (plus e) ∪ interior (minus e) → p y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Test e B m) (u : Field),
      Matches e p i.sheet.graph i.error u → Bounded univ m (C*i.gap) u := by
  have hd : Disjoint (plus e) (minus e) := by
    apply Set.disjoint_left.mpr
    intro y hy hz
    linarith [show 1-e ≤ y from hy.1,show y ≤ -1+e from hz.2]
  have hsplit : (plus e).indicator p + (minus e).indicator p = p := by
    rw [Pi.add_def,← indicator_union_of_disjoint hd]
    ext y
    by_cases hy : y ∈ plus e ∪ minus e
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      exact (hs y (fun h => hy (h.elim (fun h' => Or.inl (interior_subset h'))
        (fun h' => Or.inr (interior_subset h'))))).symm
  have hp₁ := smooth_part isClosed_Icc isClosed_Icc hd hsplit hp
  have hp₂ := smooth_part isClosed_Icc isClosed_Icc hd.symm ((add_comm _ _).trans hsplit) hp
  have hs₁ := component_support hd hs
  have hs₂ := component_support (p := p) hd.symm (by rw [union_comm]; exact hs)
  have h₁ := Test.response_jets (m := m) he hB
    (show 1-e < 1+e by linarith) subset_union_left hp₁ hs₁
  have h₂ := Test.response_jets (m := m) he hB
    (show -1-e < -1+e by linarith) subset_union_right hp₂ hs₂
  obtain ⟨C,hC,h⟩ := (h₁.add h₂ uniqueDiffOn_univ).difference uniqueDiffOn_univ
  refine ⟨C,hC,fun i u hu => ?_⟩
  have h' := (h i).2.2
  rw [matched_eq ((Test.data he hB (show 1-e < 1+e by linarith) subset_union_left).left i)
    ((Test.data he hB (show -1-e < -1+e by linarith) subset_union_right).left i)
    hp.continuous hsplit hp₁.continuous hs₁ hp₂.continuous hs₂ hu]
  have hz : (fun x => (0:Field) x + (0:Field) x) = (0:Field) := by ext; simp
  rw [hz,sub_zero] at h'
  exact h'

variable {I : Set ℝ} {lam : ℝ → ℝ} {Z : Event → ℝ} {ν χ β t M : ℝ}
  {K : ℝ → ℝ → ℝ} {Ψ R : Field}

def material (I : Set ℝ) (K : ℝ → ℝ → ℝ) (U : Path) (t ν χ β : ℝ)
    (D : Point → Point →L[ℝ] ℝ) : Field :=
  fun z => derivWithin (fun s => U s z) I t + fderiv ℝ (U t) z
    (GraphLevel.drift K (U t) ν χ β z (D z))

theorem material_matches (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I) (hn : Normalized e p) (hK : StripKernel K) (ht : t ∈ I)
    (hl0 : lam t ≠ 0) (hl' : HasDerivWithinAt lam (-2*χ*lam t) I t)
    (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M)
    (hlev : ResidualEquation I e K p lam Z t ν β Ψ R)
    (D : Point → Point →L[ℝ] ℝ)
    (hΨ : ∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 → HasFDerivAt Ψ (D z) z) :
    Matches e p (rescale Z t (lam t)) (fun z => R (lam t*z.1,z.2))
      (material I K (scalarPath p lam Z) t ν χ β D) := by
  intro z
  obtain ⟨hu,hv⟩ := A.transport_residual hi hl hn hK ht hl0 hl' hm hM hlev z (D z) (hΨ z)
  by_cases hy : ∃ y ∈ bands e, z.2 = y + Z ((t,lam t*z.1),y)
  · obtain ⟨y,hy,he⟩ := hy
    refine ⟨R (lam t*z.1,y),fun w hw hw' => ?_,?_⟩
    · have heq : w = y := (A.order hi ht (lam t*z.1)).injOn hw hy (hw'.symm.trans he)
      rw [heq]
    · rw [scalar_eq,material,scalarPath,(hu y hy he).derivWithin (hi _ ht),sub_add_cancel]
  · push Not at hy
    refine ⟨0,fun y h he => (hy y h he).elim,?_⟩
    rw [material,scalarPath,(hv hy).derivWithin (hi _ ht),neg_add_cancel,neg_zero,zero_mul]

/-- A Cᵐ residual on the two closed graph bands gives a global Cᵐ
material residual. There is no loss of derivatives on the residual. -/
theorem material_estimate {φ : ℝ → ℝ} (h : Band.Bump e φ) (he : 0 < e)
    (he' : e ≤ 1/10) (m : ℕ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Set ℝ} {lam : ℝ → ℝ} {Z : Event → ℝ} {ν χ β t M d : ℝ}
      {K : ℝ → ℝ → ℝ} {Ψ R : Field} {D : Point → Point →L[ℝ] ℝ},
      Admissible e I (signedDensity φ) Z → UniqueDiffOn ℝ I → ContDiffOn ℝ 1 lam I →
      StripKernel K → t ∈ I → lam t ≠ 0 → HasDerivWithinAt lam (-2*χ*lam t) I t →
      0 ≤ M → HorizontalBound I e Z t M →
      ResidualEquation I e K (signedDensity φ) lam Z t ν β Ψ R →
      (∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 → HasFDerivAt Ψ (D z) z) →
      Bounded (domain e) (m+2) B (rescale Z t (lam t)) →
      0 ≤ d → d ≤ 1 → Bounded (domain e) m d (fun z => R (lam t*z.1,z.2)) →
      let u := material I K (scalarPath (signedDensity φ) lam Z) t ν χ β D
      ContDiff ℝ m u ∧ (∀ j ≤ m, ∀ z, ‖iteratedFDeriv ℝ j u z‖ ≤ C*d) ∧
        GlobalEnergy.SupBound 1 m u (C*d) := by
  obtain ⟨C,hC,hb⟩ := pullback_bound he he' m hB
    (signedDensity_smooth h) (signedDensity_support h)
  refine ⟨C,hC,?_⟩
  intro I lam Z ν χ β t M d K Ψ R D A hi hl hK ht hl0 hl' hm hM hlev hΨ hf hd hd' hr u
  let i : Test e B m := ⟨⟨_,hf,fun z hz =>
    (A.scaled_vertical ht (lam t) z hz).trans (by norm_num)⟩,
    _,⟨d,hd⟩,by exact_mod_cast hd',hr⟩
  have hh : Bounded univ m (C*d) u :=
    hb i u (material_matches A hi hl (normalized h he') hK ht hl0 hl' hm hM hlev D hΨ)
  have hr' := contDiffOn_univ.mp hh.reg
  have hj (j : ℕ) (hj : j ≤ m) (z : Point) : ‖iteratedFDeriv ℝ j u z‖ ≤ C*d := by
    simpa only [iteratedFDerivWithin_univ] using hh.bound j hj z (mem_univ z)
  exact ⟨hr',hj,of_spatial hr' hj⟩

end GsqgSingular.LateProfile
