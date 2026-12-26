/- Jianuo Xu, 2026. CC BY 4.0. Adapted and extended from
   x-jn/gsqg-blowup, Gsqg/LevelComparison.lean, commit
   5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.GraphLevelIdentity

@[expose] public section

/-!
# Lipschitz dependence of the physical profile on the graph

The constant is uniform on bounded sets of Cᵐ⁺¹. Only Cᵐ closeness of
the two graphs in physical coordinates is used, including m = 0.
-/

noncomputable section

namespace GsqgSingular.GraphLevel.Estimates
open Set MeasureTheory
open scoped ContDiff NNReal

variable {e a b B : ℝ} {m : ℕ} {p : ℝ → ℝ}

/-- Simultaneously index all pairs, with the Cᵐ distance as a parameter. -/
structure Pair (e : ℝ) (m : ℕ) (B : ℝ) where
  left : Input e (m+1) B
  right : Input e (m+1) B
  gap : ℝ≥0
  distance : Bounded (domain e) m gap (left.graph-right.graph)

theorem pair_data (he : 0 < e) (hab : a < b) (hs : Icc a b ⊆ bands e) (hB : 0 ≤ B) :
    Data (Pair.gap (e := e) (m := m) (B := B)) m a b
      (fun i => i.left.graph) (fun i => i.right.graph) := by
  have hsub : strip a b ⊆ domain e := fun _ h => ⟨trivial,hs h.2⟩
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have ht := unique_strip hab
  have hv : Convex ℝ (strip a b) := convex_univ.prod (convex_Icc a b)
  have h (i : Input e (m+1) B) := i.bound.mono hsub ht hu
  have hr (i : Input e (m+1) B) := (data_of_input he hab hs hB).left i
  have hd (i : Pair e m B) := i.distance.mono hsub ht hu
  have hc (i : Input e (m+1) B) : ContDiffOn ℝ m i.graph (strip a b) :=
    (h i).reg.of_le (by simp)
  refine ⟨hab,fun i => hr i.left,fun i => hr i.right,fun i => hc i.left,
    fun i => hc i.right,?_⟩
  intro k hk
  refine ⟨1+B,by positivity,fun i x hx =>
    ((h i.left).bound k (Nat.le_succ_of_le hk) x hx).trans (by linarith),
    fun i x hx => ((h i.right).bound k (Nat.le_succ_of_le hk) x hx).trans (by linarith),?_⟩
  intro i x y hx hy
  have h₁ : ‖iteratedFDerivWithin ℝ k i.left.graph (strip a b) x -
      iteratedFDerivWithin ℝ k i.right.graph (strip a b) x‖ ≤ i.gap := by
    rw [← iteratedFDerivWithin_sub_apply ((hc i.left).of_le (by exact_mod_cast hk) x hx)
      ((hc i.right).of_le (by exact_mod_cast hk) x hx) ht hx]
    exact (hd i).bound k hk x hx
  have h₂ := hv.norm_image_sub_le_of_norm_fderivWithin_le
    ((h i.right).reg.differentiableOn_iteratedFDerivWithin
      (m := k) (by exact_mod_cast Nat.lt_succ_of_le hk) ht)
    (fun z hz => (norm_fderivWithin_iteratedFDerivWithin (𝕜 := ℝ)).le.trans
      ((h i.right).bound (k+1) (Nat.succ_le_succ hk) z hz)) hy hx
  rw [dist_eq_norm,dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (iteratedFDerivWithin ℝ k i.right.graph (strip a b) x) _).trans ?_
  exact (add_le_add h₁ h₂).trans (by nlinarith [norm_nonneg (x-y),i.gap.coe_nonneg])

section Zero

variable {ι : Type} {δ : ι → ℝ≥0} {R S : ι → Field}

namespace Data
variable (h : Data δ 0 a b R S)
include h

/-- In order zero the comparison of inverse labels uses no closeness
of the derivatives. -/
theorem shift_zero :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i x y, dist ((band (h.left i)).invY x) ((band (h.right i)).invY y)
      ≤ K * (δ i + dist x y) := by
  obtain ⟨C,hC,_,_,hc⟩ := h.jets.base
  refine ⟨2*(1+C),by positivity,?_⟩
  intro i x y
  let A := band (h.left i)
  let B := band (h.right i)
  let v := A.clip (A.invY x)
  have hv := A.clip_mem (A.invY x)
  have hd := (B.contract (u := y) trivial).dist_le_of_fixedPoint (A.invY x)
    (y := B.invY y) (B.fixed trivial)
  have h₁ : dist (A.invY x) (B.extH (y,A.invY x)) ≤ (1+C)*(δ i+dist x y) := by
    have hh : x.2 - R i (x.1,v) = A.invY x := A.fixed trivial
    change dist (A.invY x) (y.2 - S i (y.1,v)) ≤ _
    rw [← hh]
    have he := hc i (x.1,v) (y.1,v) ⟨trivial,hv⟩ ⟨trivial,hv⟩
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at he
    refine (dist_sub_sub_le _ _ _ _).trans ?_
    rw [Prod.dist_eq] at *
    exact (add_le_add (le_max_right _ _) he).trans (by
      nlinarith [(δ i).coe_nonneg,le_max_left (dist x.1 y.1) (dist x.2 y.2)])
  change _ ≤ _ / (1-((1/2 : ℝ≥0):ℝ)) at hd
  norm_num at hd
  change dist (A.invY x) (B.invY y) ≤ _
  linarith

theorem close_zero (hp : Continuous p)
    (hs : ∀ y, y ∉ interior (Icc a b) → p y = 0) :
    Close δ univ (fun i ↦ scalar p (R i)) (fun i ↦ scalar p (S i)) := by
  have hs' (y) (hy : y ∉ Icc a b) := hs y (fun h ↦ hy (interior_subset h))
  have hc : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (Icc a b) from isCompact_Icc)
    (fun y hy ↦ by_contra fun h ↦ hy (hs' y h))
  have hi := hp.integrable_of_hasCompactSupport hc (μ := volume)
  obtain ⟨L,hL,hd⟩ := bounded_support hp hc
  have h₁ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖tail p x‖ ≤ M := by
    refine ⟨∫ x, ‖p x‖,integral_nonneg (fun _ ↦ norm_nonneg _),fun x ↦ ?_⟩
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hi.norm
      (Filter.Eventually.of_forall fun x ↦ norm_nonneg (p x)))
  have h₂ (x) : HasDerivAt (tail p) (deriv (tail p) x) x ∧ ‖deriv (tail p) x‖ ≤ L := by
    rw [(tail_deriv hi hp x).deriv,norm_neg]
    exact ⟨tail_deriv hi hp x,hd _⟩
  exact (Close.post h.shift_zero h₁ ⟨L,hL,h₂⟩).congr
    (fun i _ hx ↦ (band (h.left i)).levels_eq hx hs') (fun i _ hx ↦ (band (h.right i)).levels_eq hx hs')

end Data

theorem two_bands_zero (h : Data δ 0 (1-e) (1+e) R S)
    (h' : Data δ 0 (-1-e) (-1+e) R S) (he : e ≤ 1/10)
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (plus e) ∪ interior (minus e) → p y = 0) :
    Close δ univ (fun i ↦ scalar p (R i)) (fun i ↦ scalar p (S i)) := by
  have hd : Disjoint (plus e) (minus e) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hz
    linarith [show 1-e ≤ y from hy.1,show y ≤ -1+e from hz.2]
  have heq : (plus e).indicator p + (minus e).indicator p = p := by
    rw [Pi.add_def,← indicator_union_of_disjoint hd]
    ext y
    by_cases hy : y ∈ plus e ∪ minus e
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      exact (hs y (fun h' ↦ hy (h'.elim (fun h ↦ Or.inl (interior_subset h))
        (fun h ↦ Or.inr (interior_subset h))))).symm
  have h₁ : Close δ univ (fun i ↦ scalar ((plus e).indicator p) (R i))
      (fun i ↦ scalar ((plus e).indicator p) (S i)) := by
    apply h.close_zero (smooth_part isClosed_Icc isClosed_Icc hd heq hp).continuous
    intro y hy
    by_cases hℓ : y ∈ plus e
    · change (plus e).indicator p y = 0
      rw [indicator_of_mem hℓ]
      exact hs y (fun h ↦ h.elim hy (fun h ↦ Set.disjoint_left.mp hd hℓ (interior_subset h)))
    · exact indicator_of_notMem hℓ _
  have h₂ : Close δ univ (fun i ↦ scalar ((minus e).indicator p) (R i))
      (fun i ↦ scalar ((minus e).indicator p) (S i)) := by
    apply h'.close_zero
      (smooth_part isClosed_Icc isClosed_Icc hd.symm ((add_comm _ _).trans heq) hp).continuous
    intro y hy
    by_cases hℓ : y ∈ minus e
    · change (minus e).indicator p y = 0
      rw [indicator_of_mem hℓ]
      exact hs y (fun h ↦ h.elim (fun h ↦ Set.disjoint_left.mp hd (interior_subset h) hℓ) hy)
    · exact indicator_of_notMem hℓ _
  have he₁ : (fun i ↦ scalar ((plus e).indicator p) (R i) +
      scalar ((minus e).indicator p) (R i)) = fun i ↦ scalar p (R i) :=
    funext fun i ↦ split_scalar (h.left i) (h'.left i) hp.continuous heq
  have he₂ : (fun i ↦ scalar ((plus e).indicator p) (S i) +
      scalar ((minus e).indicator p) (S i)) = fun i ↦ scalar p (S i) :=
    funext fun i ↦ split_scalar (h.right i) (h'.right i) hp.continuous heq
  rw [← he₁,← he₂]
  exact h₁.add h₂

end Zero

theorem comparison_jets (he : 0 < e) (he' : e ≤ 1/10) (m : ℕ) (hB : 0 ≤ B)
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (plus e) ∪ interior (minus e) → p y = 0) :
    Jets (Pair.gap (e := e) (m := m) (B := B)) univ m
      (fun i => scalar p i.left.graph) (fun i => scalar p i.right.graph) := by
  have h₁ := pair_data (m := m) he (a := 1-e) (b := 1+e)
    (by linarith) subset_union_left hB
  have h₂ := pair_data (m := m) he (a := -1-e) (b := -1+e)
    (by linarith) subset_union_right hB
  cases m with
  | zero =>
    obtain ⟨_,_,h⟩ := spatial_bound he he' 0 hB hp hs
    refine Jets.zero (two_bands_zero h₁ h₂ he' hp hs) ?_ ?_
    · exact fun i => (h _ i.left.bound i.left.vertical).reg.continuousOn
    · exact fun i => (h _ i.right.bound i.right.vertical).reg.continuousOn
  | succ n => exact two_bands h₁ h₂ he' hp hs

/-- A uniform Cᵐ difference estimate under a fixed Cᵐ⁺¹ bound. Both
derivative orders refer to physical coordinates (X,y). -/
theorem scalar_comparison (he : 0 < e) (he' : e ≤ 1/10) (m : ℕ) (hB : 0 ≤ B)
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (plus e) ∪ interior (minus e) → p y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : Input e (m+1) B, ∀ d : ℝ, 0 ≤ d →
      Bounded (domain e) m d (f.graph-g.graph) →
      Bounded univ m (C*d) (scalar p f.graph - scalar p g.graph) := by
  obtain ⟨C,hC,h⟩ := (comparison_jets he he' m hB hp hs).difference uniqueDiffOn_univ
  exact ⟨C,hC,fun f g d hd hfg => (h ⟨f,g,⟨d,hd⟩,hfg⟩).2.2⟩

end GsqgSingular.GraphLevel.Estimates

namespace GsqgSingular.GraphLevel
open Set Estimates
open scoped ContDiff

/-- Statement (nl:profilediff), also valid for two different times and
scales. In particular the right side only uses derivatives through m. -/
theorem profile_difference {e B : ℝ} {φ : ℝ → ℝ} (h : Band.Bump e φ)
    (he : 0 < e) (he' : e ≤ 1/10) (m : ℕ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I J : Set ℝ) (Z Z' : Event → ℝ) (lam lam' : ℝ → ℝ) (t t' : ℝ),
      Admissible e I (signedDensity φ) Z → t ∈ I →
      Admissible e J (signedDensity φ) Z' → t' ∈ J →
      Bounded (domain e) (m+1) B (rescale Z t (lam t)) →
      Bounded (domain e) (m+1) B (rescale Z' t' (lam' t')) →
      ∀ d : ℝ, 0 ≤ d →
      Bounded (domain e) m d (rescale Z t (lam t) - rescale Z' t' (lam' t')) →
      let v := scalarPath (signedDensity φ) lam Z t - scalarPath (signedDensity φ) lam' Z' t'
      ContDiff ℝ m v ∧ ∀ k ≤ m, ∀ z, ‖iteratedFDeriv ℝ k v z‖ ≤ C*d := by
  obtain ⟨C,hC,hfg⟩ := scalar_comparison he he' m hB
    (signedDensity_smooth h) (signedDensity_support h)
  refine ⟨C,hC,?_⟩
  intro I J Z Z' lam lam' t t' A ht A' ht' hf hg d hd hδ v
  have hv : Bounded univ m (C*d) v :=
    hfg ⟨_,hf,fun z hz => (A.scaled_vertical ht (lam t) z hz).trans (by norm_num)⟩
      ⟨_,hg,fun z hz => (A'.scaled_vertical ht' (lam' t') z hz).trans (by norm_num)⟩ d hd hδ
  refine ⟨contDiffOn_univ.mp hv.reg,fun k hk z => ?_⟩
  simpa only [iteratedFDerivWithin_univ] using hv.bound k hk z (mem_univ z)

end GsqgSingular.GraphLevel
