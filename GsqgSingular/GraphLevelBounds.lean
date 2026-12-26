/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/LevelComparison.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   Only the vertical partial derivative is required to be small. -/
module

public import GsqgSingular.GraphLevelProfile
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-!
# Uniform bounds and comparison for level set profiles

The parameter δ allows simultaneous estimates of a family of graphs and
of their perturbations. In particular taking δ identically one controls
the full jet of a graph with arbitrary finite horizontal derivative bounds.
-/

noncomputable section
namespace GsqgSingular.GraphLevel.Estimates

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal

variable {ι : Type} {δ : ι → ℝ≥0} {n : ℕ}
  {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {s : Set E} {f g : ι → E → F} {u v : ι → E → G}

/-- Compare values at different points, in one fixed norm. -/
def Close (δ : ι → ℝ≥0) (s : Set E) (f g : ι → E → F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ (∀ i x, x ∈ s → ‖f i x‖ ≤ C) ∧ (∀ i x, x ∈ s → ‖g i x‖ ≤ C) ∧
    ∀ i x y, x ∈ s → y ∈ s → dist (f i x) (g i y) ≤ C * (δ i + dist x y)

/-- Close through order n. The final order need not be Lipschitz for
the perturbed graph. -/
structure Jets (δ : ι → ℝ≥0) (s : Set E) (n : ℕ) (f g : ι → E → F) : Prop where
  left : ∀ i, ContDiffOn ℝ n (f i) s
  right : ∀ i, ContDiffOn ℝ n (g i) s
  bound : ∀ k ≤ n, Close δ s (fun i ↦ iteratedFDerivWithin ℝ k (f i) s)
    (fun i ↦ iteratedFDerivWithin ℝ k (g i) s)

namespace Close

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem congr {f' g' : ι → E → F} (h : Close δ s f g)
    (hf : ∀ i, EqOn (f' i) (f i) s) (hg : ∀ i, EqOn (g' i) (g i) s) :
    Close δ s f' g' := by
  obtain ⟨C,hC,ha,hb,h⟩ := h
  exact ⟨C,hC,fun i x hx ↦ (hf i hx).symm ▸ ha i x hx,fun i x hx ↦ (hg i hx).symm ▸ hb i x hx,
    fun i x y hx hy ↦ by rw [hf i hx,hg i hy]; exact h i x y hx hy⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem const (a : F) : Close δ s (fun _ _ ↦ a) (fun _ _ ↦ a) :=
  ⟨‖a‖,norm_nonneg _,fun _ _ _ ↦ le_rfl,fun _ _ _ ↦ le_rfl,
    fun _ _ _ _ _ ↦ by rw [dist_self]; positivity⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem add {p q : ι → E → F} (hf : Close δ s f g) (hp : Close δ s p q) :
    Close δ s (fun i x ↦ f i x + p i x) (fun i x ↦ g i x + q i x) := by
  obtain ⟨A,hA,ha,hb,hf⟩ := hf
  obtain ⟨B,hB,hc,hd,hp⟩ := hp
  refine ⟨A+B,by positivity,fun i x hx ↦ (norm_add_le _ _).trans (add_le_add (ha i x hx) (hc i x hx)),
    fun i x hx ↦ (norm_add_le _ _).trans (add_le_add (hb i x hx) (hd i x hx)),?_⟩
  intro i x y hx hy
  rw [add_mul]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add (hf i x y hx hy) (hp i x y hx hy))

omit [NormedSpace ℝ E] in
theorem bilinear (hf : Close δ s f g) (hu : Close δ s u v)
    (L : F →L[ℝ] G →L[ℝ] H) :
    Close δ s (fun i x ↦ L (f i x) (u i x)) (fun i x ↦ L (g i x) (v i x)) := by
  obtain ⟨A,hA,ha,hb,hf⟩ := hf
  obtain ⟨B,hB,hc,hd,hu⟩ := hu
  have h (x : F) (y : G) (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) :
      ‖L x y‖ ≤ ‖L‖ * A * B := (L.le_opNorm₂ x y).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hx (norm_nonneg L)) hy (norm_nonneg _) (by positivity))
  refine ⟨2 * (‖L‖ * A * B),by positivity,
    fun i x hx ↦ by linarith [h _ _ (ha i x hx) (hc i x hx),norm_nonneg (L (f i x) (u i x))],
    fun i x hx ↦ by linarith [h _ _ (hb i x hx) (hd i x hx),norm_nonneg (L (g i x) (v i x))],?_⟩
  intro i x y hx hy
  specialize hf i x y hx hy
  specialize hu i x y hx hy
  rw [dist_eq_norm] at hf hu ⊢
  refine (norm_sub_le_norm_sub_add_norm_sub _ (L (f i x) (v i y)) _).trans ?_
  rw [← map_sub,show L (f i x) (v i y) - L (g i y) (v i y) = L (f i x-g i y) (v i y)
    by rw [map_sub]; rfl]
  have h₁ := (L.le_opNorm₂ (f i x) _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (ha i x hx) (norm_nonneg L)) hu (norm_nonneg _) (by positivity))
  have h₂ := (L.le_opNorm₂ _ (v i y)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hf (norm_nonneg L)) (hd i y hy) (norm_nonneg _) (by positivity))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Close

namespace Jets

theorem base (h : Jets δ s n f g) : Close δ s f g := by
  simpa only [Close,norm_iteratedFDerivWithin_zero,dist_iteratedFDerivWithin_zero] using
    h.bound 0 (Nat.zero_le _)

theorem zero (h : Close δ s f g) (hf : ∀ i, ContinuousOn (f i) s)
    (hg : ∀ i, ContinuousOn (g i) s) : Jets δ s 0 f g := by
  refine ⟨fun i ↦ contDiffOn_zero.mpr (hf i),fun i ↦ contDiffOn_zero.mpr (hg i),?_⟩
  rintro _ hk
  obtain rfl := Nat.eq_zero_of_le_zero hk
  simpa only [Close,norm_iteratedFDerivWithin_zero,dist_iteratedFDerivWithin_zero] using h

theorem down (h : Jets δ s (n+1) f g) : Jets δ s n f g :=
  ⟨fun i ↦ (h.left i).of_le (by simp),fun i ↦ (h.right i).of_le (by simp),
    fun k hk ↦ h.bound k (Nat.le_succ_of_le hk)⟩

theorem deriv (h : Jets δ s (n+1) f g) (hs : UniqueDiffOn ℝ s) :
    Jets δ s n (fun i ↦ fderivWithin ℝ (f i) s) (fun i ↦ fderivWithin ℝ (g i) s) := by
  refine ⟨fun i ↦ (h.left i).fderivWithin hs (by simp),
    fun i ↦ (h.right i).fderivWithin hs (by simp),?_⟩
  intro k hk
  obtain ⟨C,hC,ha,hb,hd⟩ := h.bound (k+1) (Nat.succ_le_succ hk)
  refine ⟨C,hC,fun i x hx ↦ by rw [norm_iteratedFDerivWithin_fderivWithin hs hx]; exact ha i x hx,
    fun i x hx ↦ by rw [norm_iteratedFDerivWithin_fderivWithin hs hx]; exact hb i x hx,?_⟩
  intro i x y hx hy
  specialize hd i x y hx hy
  dsimp only at hd
  rw [iteratedFDerivWithin_succ_eq_comp_right hs hx,
    iteratedFDerivWithin_succ_eq_comp_right hs hy,Function.comp_apply,Function.comp_apply,
    LinearIsometryEquiv.dist_map] at hd
  exact hd

theorem step {D D₀ : ι → E → E →L[ℝ] F} (hs : UniqueDiffOn ℝ s)
    (h : Close δ s f g) (hD : Jets δ s n D D₀)
    (hf : ∀ i x, x ∈ s → HasFDerivWithinAt (f i) (D i x) s x)
    (hg : ∀ i x, x ∈ s → HasFDerivWithinAt (g i) (D₀ i x) s x) :
    Jets δ s (n+1) f g := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs]
    exact ⟨by simp,D i,hD.left i,hf i⟩
  · intro i
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs]
    exact ⟨by simp,D₀ i,hD.right i,hg i⟩
  rintro (_|k) hk
  · simpa only [Close,norm_iteratedFDerivWithin_zero,dist_iteratedFDerivWithin_zero] using h
  obtain ⟨C,hC,ha,hb,hd⟩ := hD.bound k (Nat.le_of_succ_le_succ hk)
  have he (i) (x) (hx : x ∈ s) :
      iteratedFDerivWithin ℝ (k+1) (f i) s x =
        (continuousMultilinearCurryRightEquiv' ℝ k E F).symm (iteratedFDerivWithin ℝ k (D i) s x) := by
    rw [iteratedFDerivWithin_succ_eq_comp_right hs hx,Function.comp_apply]
    exact congrArg _ (iteratedFDerivWithin_congr
      (show EqOn (fderivWithin ℝ (f i) s) (D i) s from fun y hy ↦
        (hf i y hy).fderivWithin (hs y hy)) hx k)
  have he' (i) (x) (hx : x ∈ s) :
      iteratedFDerivWithin ℝ (k+1) (g i) s x =
        (continuousMultilinearCurryRightEquiv' ℝ k E F).symm (iteratedFDerivWithin ℝ k (D₀ i) s x) := by
    rw [iteratedFDerivWithin_succ_eq_comp_right hs hx,Function.comp_apply]
    exact congrArg _ (iteratedFDerivWithin_congr
      (show EqOn (fderivWithin ℝ (g i) s) (D₀ i) s from fun y hy ↦
        (hg i y hy).fderivWithin (hs y hy)) hx k)
  exact ⟨C,hC,fun i x hx ↦ by simp only [he i x hx,LinearIsometryEquiv.norm_map]; exact ha i x hx,
    fun i x hx ↦ by simp only [he' i x hx,LinearIsometryEquiv.norm_map]; exact hb i x hx,
    fun i x y hx hy ↦ by
      simp only [he i x hx,he' i y hy,LinearIsometryEquiv.dist_map]; exact hd i x y hx hy⟩

theorem const (hs : UniqueDiffOn ℝ s) (a : F) :
    Jets δ s n (fun _ _ ↦ a) (fun _ _ ↦ a) := by
  induction n generalizing F with
  | zero => exact zero (.const a) (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const)
  | succ n ih =>
    exact step hs (.const a) (ih (0 : E →L[ℝ] F))
      (fun _ _ _ ↦ hasFDerivWithinAt_const ..) (fun _ _ _ ↦ hasFDerivWithinAt_const ..)

theorem has (h : Jets δ s (n+1) f g) (i : ι) (x : E) (hx : x ∈ s) :
    HasFDerivWithinAt (f i) (fderivWithin ℝ (f i) s x) s x ∧
      HasFDerivWithinAt (g i) (fderivWithin ℝ (g i) s x) s x :=
  ⟨((h.left i).differentiableOn (by simp) _ hx).hasFDerivWithinAt,
    ((h.right i).differentiableOn (by simp) _ hx).hasFDerivWithinAt⟩

theorem add {p q : ι → E → F} (hf : Jets δ s n f g) (hp : Jets δ s n p q)
    (hs : UniqueDiffOn ℝ s) :
    Jets δ s n (fun i x ↦ f i x + p i x) (fun i x ↦ g i x + q i x) := by
  induction n generalizing F with
  | zero =>
    exact zero (hf.base.add hp.base)
      (fun i ↦ (hf.left i).continuousOn.add (hp.left i).continuousOn)
      (fun i ↦ (hf.right i).continuousOn.add (hp.right i).continuousOn)
  | succ n ih =>
    exact step hs (hf.base.add hp.base) (ih (hf.deriv hs) (hp.deriv hs))
      (fun i x hx ↦ (hf.has i x hx).1.add (hp.has i x hx).1)
      (fun i x hx ↦ (hf.has i x hx).2.add (hp.has i x hx).2)

theorem bilinear (hf : Jets δ s n f g) (hu : Jets δ s n u v) (hs : UniqueDiffOn ℝ s)
    (L : F →L[ℝ] G →L[ℝ] H) :
    Jets δ s n (fun i x ↦ L (f i x) (u i x)) (fun i x ↦ L (g i x) (v i x)) := by
  induction n generalizing F G H with
  | zero =>
    exact zero (hf.base.bilinear hu.base L)
      (fun i ↦ (L.continuous.comp_continuousOn (hf.left i).continuousOn).clm_apply
        (hu.left i).continuousOn)
      (fun i ↦ (L.continuous.comp_continuousOn (hf.right i).continuousOn).clm_apply
        (hu.right i).continuousOn)
  | succ n ih =>
    exact step hs (hf.base.bilinear hu.base L)
      ((ih hf.down (hu.deriv hs) (L.precompR E)).add
        (ih (hf.deriv hs) hu.down (L.precompL E)) hs)
      (fun i x hx ↦ L.hasFDerivWithinAt_of_bilinear (hf.has i x hx).1 (hu.has i x hx).1)
      (fun i x hx ↦ L.hasFDerivWithinAt_of_bilinear (hf.has i x hx).2 (hu.has i x hx).2)

theorem comp {A B : ι → E → G →L[ℝ] H} {P Q : ι → E → F →L[ℝ] G}
    (h : Jets δ s n A B) (hp : Jets δ s n P Q) (hs : UniqueDiffOn ℝ s) :
    Jets δ s n (fun i x ↦ (A i x).comp (P i x)) (fun i x ↦ (B i x).comp (Q i x)) :=
  h.bilinear hp hs (compL ℝ F G H)

theorem neg (hf : Jets δ s n f g) (hs : UniqueDiffOn ℝ s) :
    Jets δ s n (fun i x ↦ -f i x) (fun i x ↦ -g i x) := by
  have h := (const (δ := δ) (n := n) hs (-(ContinuousLinearMap.id ℝ F))).bilinear hf hs
    (ContinuousLinearMap.apply ℝ F (E' := F)).flip
  simpa using h

end Jets

section Inverse

variable {V : Type} [NormedRing V] [HasSummableGeomSeries V] [NormedAlgebra ℝ V]
  {a b : ι → E → V}

def InvertibleBounded (s : Set E) (a : ι → E → V) : Prop :=
  ∀ i x, x ∈ s → IsUnit (a i x) ∧ ‖Ring.inverse (a i x)‖ ≤ 2

omit [NormedSpace ℝ E] [NormedAlgebra ℝ V] [HasSummableGeomSeries V] in
theorem Close.inv (h : Close δ s a b) (ha : InvertibleBounded s a) (hb : InvertibleBounded s b) :
    Close δ s (fun i x ↦ Ring.inverse (a i x)) (fun i x ↦ Ring.inverse (b i x)) := by
  obtain ⟨C,hC,_,_,he⟩ := h
  refine ⟨max 2 (4*C),by positivity,fun i x hx ↦ (ha i x hx).2.trans (le_max_left ..),
    fun i x hx ↦ (hb i x hx).2.trans (le_max_left ..),?_⟩
  intro i x y hx hy
  specialize he i x y hx hy
  rw [dist_eq_norm] at he ⊢
  rw [Ring.inverse_sub_inverse (iff_of_true (ha i x hx).1 (hb i y hy).1)]
  refine (norm_mul_le ..).trans ?_
  have hi := (norm_mul_le ..).trans (mul_le_mul (ha i x hx).2
    ((norm_sub_rev _ _).le.trans he) (norm_nonneg _) (by norm_num))
  exact (mul_le_mul hi (hb i y hy).2 (norm_nonneg _) (by positivity)).trans
    ((le_of_eq (by ring : 2 * (C * (↑(δ i) + dist x y)) * 2 =
      4*C*(↑(δ i) + dist x y))).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))

theorem Jets.inv (h : Jets δ s n a b) (hs : UniqueDiffOn ℝ s)
    (ha : InvertibleBounded s a) (hb : InvertibleBounded s b) :
    Jets δ s n (fun i x ↦ Ring.inverse (a i x)) (fun i x ↦ Ring.inverse (b i x)) := by
  have hi (z : V) (hz : IsUnit z) : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ V (Ring.inverse z) (Ring.inverse z)) z := by
    obtain ⟨r,hr⟩ := hz
    rw [← hr,Ring.inverse_unit]
    exact hasFDerivAt_ringInverse r
  induction n with
  | zero =>
    apply zero (h.base.inv ha hb)
    · intro i x hx
      exact (hi _ (ha i x hx).1).continuousAt.comp_continuousWithinAt
        ((h.left i).continuousOn x hx)
    · intro i x hx
      exact (hi _ (hb i x hx).1).continuousAt.comp_continuousWithinAt
        ((h.right i).continuousOn x hx)
  | succ n ih =>
    have h₁ := ih h.down
    exact step hs (h.base.inv ha hb)
      ((h₁.bilinear h₁ hs (-ContinuousLinearMap.mulLeftRight ℝ V)).comp (h.deriv hs) hs)
      (fun i x hx ↦ (hi _ (ha i x hx).1).comp_hasFDerivWithinAt x (h.has i x hx).1)
      (fun i x hx ↦ (hi _ (hb i x hx).1).comp_hasFDerivWithinAt x (h.has i x hx).2)

end Inverse
/-- A supremum bound, in the standard iterated Fréchet derivative
notation. In particular the order-zero bound controls the values. -/
structure Bounded (s : Set E) (n : ℕ) (C : ℝ) (u : E → F) : Prop where
  reg : ContDiffOn ℝ n u s
  bound : ∀ k ≤ n, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ k u s x‖ ≤ C

theorem Bounded.mono {s' : Set E} {C : ℝ} {u : E → F} (h : Bounded s n C u)
    (hsub : s' ⊆ s) (hs : UniqueDiffOn ℝ s') (ht : UniqueDiffOn ℝ s) : Bounded s' n C u := by
  refine ⟨h.reg.mono hsub,fun k hk x hx ↦ ?_⟩
  rw [iteratedFDerivWithin_subset hsub hs ht (h.reg.of_le (by exact_mod_cast hk)) hx]
  exact h.bound k hk x (hsub hx)

theorem Jets.of_difference (hs : UniqueDiffOn ℝ s) (hv : Convex ℝ s)
    (hd : ∀ i, δ i ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (h₀ : ∀ i, Bounded s (n+1) K (g i))
    (he : ∀ i, Bounded s n (δ i) (f i - g i)) : Jets δ s n f g := by
  have hg (i) := (h₀ i).reg.of_le (show (n : ℕ∞ω) ≤ ↑(n+1:ℕ) by simp)
  have hf (i) : ContDiffOn ℝ n (f i) s := by
    simpa using ((he i).reg.add (hg i))
  refine ⟨hf,hg,?_⟩
  intro k hk
  have h₁ (i) (x) (hx : x ∈ s) :
      ‖iteratedFDerivWithin ℝ k (f i) s x - iteratedFDerivWithin ℝ k (g i) s x‖ ≤ δ i := by
    rw [← iteratedFDerivWithin_sub_apply ((hf i).of_le (by exact_mod_cast hk) x hx)
      ((hg i).of_le (by exact_mod_cast hk) x hx) hs hx]
    exact (he i).bound k hk x hx
  have hb (i) (x) (hx : x ∈ s) := (h₀ i).bound k (Nat.le_succ_of_le hk) x hx
  refine ⟨1+K,by positivity,?_,fun i x hx ↦ (hb i x hx).trans (by linarith),?_⟩
  · intro i x hx
    exact (norm_le_norm_sub_add _ _).trans (add_le_add ((h₁ i x hx).trans
      (show (δ i : ℝ) ≤ 1 by exact_mod_cast hd i)) (hb i x hx))
  intro i x y hx hy
  have h₂ := hv.norm_image_sub_le_of_norm_fderivWithin_le
    ((h₀ i).reg.differentiableOn_iteratedFDerivWithin
      (m := k) (by exact_mod_cast Nat.lt_succ_of_le hk) hs)
    (fun z hz ↦ (norm_fderivWithin_iteratedFDerivWithin (𝕜 := ℝ)).le.trans
      ((h₀ i).bound (k+1) (Nat.succ_le_succ hk) z hz)) hy hx
  rw [dist_eq_norm,dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (iteratedFDerivWithin ℝ k (g i) s x) _).trans ?_
  exact (add_le_add (h₁ i x hx) h₂).trans (by nlinarith [norm_nonneg (x-y),(δ i).coe_nonneg])

theorem Jets.difference (h : Jets δ s n f g) (hs : UniqueDiffOn ℝ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Bounded s n C (f i) ∧ Bounded s n C (g i) ∧
      Bounded s n (C*δ i) (f i-g i) := by
  have hb (k : Fin (n+1)) := h.bound k (Nat.le_of_lt_succ k.isLt)
  choose A hA ha hb hd using hb
  let C := ∑ k, A k
  have hC (j : Fin (n+1)) : A j ≤ C :=
    Finset.single_le_sum (fun k _ ↦ hA k) (Finset.mem_univ j)
  refine ⟨C,Finset.sum_nonneg (fun k _ ↦ hA k),?_⟩
  intro i
  refine ⟨⟨h.left i,fun k hk x hx ↦ (ha ⟨k,Nat.lt_succ_of_le hk⟩ i x hx).trans (hC _)⟩,
    ⟨h.right i,fun k hk x hx ↦ (hb ⟨k,Nat.lt_succ_of_le hk⟩ i x hx).trans (hC _)⟩,
    ⟨(h.left i).sub (h.right i),?_⟩⟩
  intro k hk x hx
  rw [iteratedFDerivWithin_sub_apply (((h.left i).of_le (by exact_mod_cast hk)) x hx)
    (((h.right i).of_le (by exact_mod_cast hk)) x hx) hs hx,← dist_eq_norm]
  let j : Fin (n+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  exact (hd j i x x hx hx).trans (by
    rw [dist_self,add_zero]
    exact mul_le_mul_of_nonneg_right (hC j) (δ i).coe_nonneg)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem Close.pull {t : Set G} {r r₀ : ι → G → E} (h : Close δ s f g)
    (hm : ∀ i, MapsTo (r i) t s) (hm₀ : ∀ i, MapsTo (r₀ i) t s)
    {K : ℝ} (hK : 0 ≤ K)
    (hr : ∀ i x y, x ∈ t → y ∈ t → dist (r i x) (r₀ i y) ≤ K * (δ i + dist x y)) :
    Close δ t (fun i x ↦ f i (r i x)) (fun i x ↦ g i (r₀ i x)) := by
  obtain ⟨C,hC,ha,hb,hd⟩ := h
  have hck : C ≤ C*(1+K) := le_mul_of_one_le_right hC (by linarith)
  refine ⟨C*(1+K),by positivity,
    fun i _ hx ↦ (ha i _ (hm i hx)).trans hck,fun i _ hx ↦ (hb i _ (hm₀ i hx)).trans hck,?_⟩
  intro i x y hx hy
  apply (hd i _ _ (hm i hx) (hm₀ i hy)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [hr i x y hx hy,dist_nonneg (x := x) (y := y)]) hC

theorem Jets.precomp {t : Set G} (h : Jets δ s n f g) (hs : UniqueDiffOn ℝ s)
    (ht : UniqueDiffOn ℝ t) (P : G →L[ℝ] E) (hm : MapsTo P t s) :
    Jets δ t n (fun i x ↦ f i (P x)) (fun i x ↦ g i (P x)) := by
  have hc := h.base.pull (fun _ ↦ hm) (fun _ ↦ hm) (norm_nonneg P)
    (fun i x y _ _ ↦ (P.lipschitzWith.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (δ i).coe_nonneg) (norm_nonneg P)))
  induction n generalizing F with
  | zero =>
    exact zero hc (fun i ↦ (h.left i).continuousOn.comp P.continuous.continuousOn hm)
      (fun i ↦ (h.right i).continuousOn.comp P.continuous.continuousOn hm)
  | succ n ih =>
    have hd := h.deriv hs
    have hd' := ih hd (hd.base.pull (fun _ ↦ hm) (fun _ ↦ hm) (norm_nonneg P)
      (fun i x y _ _ ↦ (P.lipschitzWith.dist_le_mul x y).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (δ i).coe_nonneg) (norm_nonneg P))))
    exact step ht hc (hd'.comp (const ht P) ht)
      (fun i x hx ↦ (h.has i _ (hm hx)).1.comp x P.hasFDerivWithinAt hm)
      (fun i x hx ↦ (h.has i _ (hm hx)).2.comp x P.hasFDerivWithinAt hm)




variable {a b : ℝ} {p : ℝ → ℝ}

abbrev Slab (a b : ℝ) : Set (Point × ℝ) := univ ×ˢ Icc a b
abbrev SpatialSheet (a b : ℝ) := Sheet (univ : Set Point) a b

/-- The inverse estimate is proved from the displacement below. Its
successive derivatives are compared by propagating the linearizations. -/
structure Comparison (δ : ι → ℝ≥0) (n : ℕ) (A B : ι → SpatialSheet a b) : Prop where
  width : a < b
  small : ∀ i, (A i).K ≤ 1/2 ∧ (B i).K ≤ 1/2
  shift : ∃ K : ℝ, 0 ≤ K ∧ ∀ i x y, dist ((A i).invY x) ((B i).invY y) ≤ K * (δ i + dist x y)
  jets : Jets δ (Slab a b) n (fun i ↦ (A i).A) (fun i ↦ (B i).A)

theorem invertible {A : ι → SpatialSheet a b} (ha : ∀ i, (A i).K ≤ 1/2) :
    InvertibleBounded (Slab a b) (fun i z ↦ 1-((A i).A z).comp (inr ℝ Point ℝ)) := by
  intro i z hz
  let L := ((A i).A z).comp (inr ℝ Point ℝ)
  have hL : ‖L‖ ≤ 1/2 := ((A i).bound z hz).trans (by exact_mod_cast ha i)
  have hu : IsUnit (1-L) := IsUnit.one_sub_of_norm_lt_one (by linarith)
  let P := Ring.inverse (1-L)
  have hp : P * (1-L) = 1 := Ring.inverse_mul_cancel _ hu
  rw [mul_sub,mul_one] at hp
  have ht : ‖P‖ ≤ ‖P - P*L‖ + ‖P*L‖ := norm_le_norm_sub_add _ _
  rw [hp,norm_one] at ht
  have hb := (norm_mul_le P L).trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
  exact ⟨hu,show ‖P‖ ≤ 2 by linarith⟩

omit [NormedSpace ℝ E] in
theorem Close.smul {p q : ι → E → ℝ} (hp : Close δ s p q) (h : Close δ s f g) :
    Close δ s (fun i x ↦ p i x • f i x) (fun i x ↦ q i x • g i x) :=
  hp.bilinear h (lsmul ℝ ℝ)

theorem Close.post {R S : ι → Point → ℝ}
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ i x y, dist (R i x) (S i y) ≤ K * (δ i + dist x y))
    (hp : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖p x‖ ≤ M)
    (hd : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, HasDerivAt p (deriv p x) x ∧ ‖deriv p x‖ ≤ L) :
    Close δ univ (fun i x ↦ p (R i x)) (fun i x ↦ p (S i x)) := by
  obtain ⟨K,hK,h⟩ := h
  obtain ⟨M,hM,hp⟩ := hp
  obtain ⟨L,hL,hd⟩ := hd
  refine ⟨max M (L*K),by positivity,fun _ _ _ ↦ (hp _).trans (le_max_left ..),
    fun _ _ _ ↦ (hp _).trans (le_max_left ..),?_⟩
  intro i x y _ _
  have h₁ := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hd x).1.differentiableAt) (fun x _ ↦ (hd x).2)
    (mem_univ (S i y)) (mem_univ (R i x))
  rw [← dist_eq_norm,← dist_eq_norm] at h₁
  apply h₁.trans
  exact (mul_le_mul_of_nonneg_left (h i x y) hL).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

theorem bounded_support (hp : Continuous p) (hc : HasCompactSupport p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖p x‖ ≤ M := by
  obtain ⟨M,hM⟩ := hc.isCompact.exists_bound_of_continuousOn hp.continuousOn
  refine ⟨max 0 M,le_max_left ..,fun x ↦ ?_⟩
  by_cases h : x ∈ tsupport p
  · exact (hM x h).trans (le_max_right ..)
  · rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
    exact le_max_left ..

namespace Comparison

variable {A B : ι → SpatialSheet a b} (h : Comparison δ n A B)
include h

omit h in
theorem down (h : Comparison δ (n+1) A B) : Comparison δ n A B :=
  ⟨h.width,h.small,h.shift,h.jets.down⟩

theorem unique : UniqueDiffOn ℝ (Slab a b) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc h.width)

theorem linearization :
    Jets δ (Slab a b) n (fun i z ↦ FlowImplicit.linearization ((A i).A z))
      (fun i z ↦ FlowImplicit.linearization ((B i).A z)) := by
  have r := h.jets.comp (Jets.const h.unique (inr ℝ Point ℝ)) h.unique
  have l := h.jets.comp (Jets.const h.unique (inl ℝ Point ℝ)) h.unique
  have d := (Jets.const h.unique (1 : ℝ →L[ℝ] ℝ)).add (r.neg h.unique) h.unique
  exact (d.inv h.unique (invertible (A := A) (fun i ↦ (h.small i).1))
    (invertible (A := B) (fun i ↦ (h.small i).2))).comp l h.unique

theorem tangent :
    Jets δ (Slab a b) n (fun i ↦ (A i).tangentLift) (fun i ↦ (B i).tangentLift) :=
  (Jets.const h.unique (inl ℝ Point ℝ)).add
    ((Jets.const h.unique (inr ℝ Point ℝ)).comp h.linearization h.unique) h.unique

omit [NormedSpace ℝ F] in
theorem atLabel {f g : ι → Point × ℝ → F} (hf : Close δ (Slab a b) f g) :
    Close δ univ (fun i x ↦ f i ((A i).atLabel x)) (fun i x ↦ g i ((B i).atLabel x)) := by
  obtain ⟨K,hK,hη⟩ := h.shift
  refine hf.pull (fun i _ hx ↦ (A i).atLabel_mem hx) (fun i _ hx ↦ (B i).atLabel_mem hx)
    (show 0 ≤ 1+K by positivity) ?_
  intro i x y _ _
  rw [Prod.dist_eq]
  have hp : dist ((A i).clip ((A i).invY x)) ((B i).clip ((B i).invY y)) ≤
      dist ((A i).invY x) ((B i).invY y) := by
    simpa only [NNReal.coe_one,one_mul] using!
      (LipschitzWith.projIcc h.width.le).dist_le_mul ((A i).invY x) ((B i).invY y)
  exact max_le (show dist x y ≤ _ by nlinarith [(δ i).coe_nonneg,dist_nonneg (x := x) (y := y)])
    ((hp.trans (hη i x y)).trans (by nlinarith [(δ i).coe_nonneg,dist_nonneg (x := x) (y := y)]))

theorem weighted_base {f g : ι → Point × ℝ → F} (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (Icc a b) → p y = 0)
    (hf : Close δ (Slab a b) f g) :
    Close δ univ (fun i ↦ (A i).weighted p (f i)) (fun i ↦ (B i).weighted p (g i)) := by
  have hc : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (Icc a b) from isCompact_Icc)
    (fun y hy ↦ by_contra fun h ↦ hy (hs y (fun hz ↦ h (interior_subset hz))))
  obtain ⟨L,hL,hd⟩ := bounded_support (contDiff_infty_iff_deriv.mp hp).2.continuous hc.deriv
  exact (Close.post h.shift (bounded_support hp.continuous hc)
    ⟨L,hL,fun x ↦ ⟨((contDiff_infty_iff_deriv.mp hp).1 x).hasDerivAt,hd x⟩⟩).smul (h.atLabel hf)

theorem weighted {f g : ι → Point × ℝ → F} (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (Icc a b) → p y = 0)
    (hf : Jets δ (Slab a b) n f g) :
    Jets δ univ n (fun i ↦ (A i).weighted p (f i)) (fun i ↦ (B i).weighted p (g i)) := by
  induction n generalizing F p with
  | zero =>
    exact Jets.zero (h.weighted_base hp hs hf.base)
      (fun i ↦ ((A i).weighted_smooth uniqueDiffOn_univ h.width 0 (h.jets.left i)
        hp hs (hf.left i)).continuousOn)
      (fun i ↦ ((B i).weighted_smooth uniqueDiffOn_univ h.width 0 (h.jets.right i)
        hp hs (hf.right i)).continuousOn)
  | succ n ih =>
    have h₁ := (hf.deriv h.unique).comp h.down.tangent h.unique
    have h₂ := h.down.linearization.bilinear hf.down h.unique (smulRightL ℝ ℝ ℝ Point F)
    have hw := (ih h.down hp hs h₁).add (ih h.down (contDiff_infty_iff_deriv.mp hp).2
      (support_deriv isClosed_Icc hp hs) h₂) uniqueDiffOn_univ
    exact Jets.step uniqueDiffOn_univ (h.weighted_base hp hs hf.base) hw
      (fun i _ hx ↦ (A i).weighted_deriv hx hp hs ((hf.left i).differentiableOn (by simp)))
      (fun i _ hx ↦ (B i).weighted_deriv hx hp hs ((hf.right i).differentiableOn (by simp)))

theorem levels_base (hp : Continuous p)
    (hs : ∀ y, y ∉ interior (Icc a b) → p y = 0) :
    Close δ univ (fun i ↦ levels (A i).H p) (fun i ↦ levels (B i).H p) := by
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
  exact (Close.post h.shift h₁ ⟨L,hL,h₂⟩).congr
    (fun i _ hx ↦ (A i).levels_eq hx hs') (fun i _ hx ↦ (B i).levels_eq hx hs')

/-- The differentiated primitives satisfy the same comparison on the
entire plane, whether the two inverses are inside their bands or not. -/
theorem levels_jets (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (Icc a b) → p y = 0) :
    Jets δ univ (n+1) (fun i ↦ levels (A i).H p) (fun i ↦ levels (B i).H p) := by
  have hc : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (Icc a b) from isCompact_Icc)
    (fun y hy ↦ by_contra fun h ↦ hy (hs y (fun hz ↦ h (interior_subset hz))))
  have hi := hp.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  exact Jets.step uniqueDiffOn_univ (h.levels_base hp.continuous hs)
    (h.weighted hp.neg (fun y hy ↦ by simp [hs y hy]) h.linearization)
    (fun i _ hx ↦ (A i).levels_deriv hx hi hp.continuous hs)
    (fun i _ hx ↦ (B i).levels_deriv hx hi hp.continuous hs)

end Comparison

section Construction

/-- Spatial graph functions are already expressed in (X,y) coordinates,
so the physical scale has been paid in their C^m estimates. -/
def strip (a b : ℝ) : Set Point := univ ×ˢ Icc a b

def projection : Point × ℝ →L[ℝ] Point :=
  ((fst ℝ ℝ ℝ).comp (fst ℝ Point ℝ)).prod (snd ℝ Point ℝ)

def height : Point × ℝ →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (fst ℝ Point ℝ)

def displacement (f : Point → ℝ) (z : Point × ℝ) := height z - f (projection z)

theorem project : MapsTo projection (Slab a b) (strip a b) :=
  fun _ hz ↦ ⟨trivial,hz.2⟩

theorem unique_strip (hab : a < b) : UniqueDiffOn ℝ (strip a b) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)

structure Regular (a b : ℝ) (f : Point → ℝ) : Prop where
  width : a < b
  smooth : ContDiffOn ℝ 1 f (strip a b)
  small : ∀ x ∈ strip a b, ‖fderivWithin ℝ f (strip a b) x (0,1)‖ ≤ 1/2

variable {r : Point → ℝ}

theorem Bounded.first {K : ℝ} (h : Bounded (strip a b) (n+1) K r)
    (hab : a < b) (x : Point) (hx : x ∈ strip a b) :
    ‖fderivWithin ℝ r (strip a b) x‖ ≤ K := by
  have he := h.bound 1 (Nat.succ_le_succ (Nat.zero_le _)) x hx
  rwa [← norm_iteratedFDerivWithin_fderivWithin (n := 0) (unique_strip hab) hx,
    norm_iteratedFDerivWithin_zero] at he

def band (h : Regular a b r) : SpatialSheet a b where
  le := h.width.le
  H := displacement r
  A := fun z ↦ height + -((fderivWithin ℝ r (strip a b) (projection z)).comp projection)
  smooth := continuousOn_const.add (((h.smooth.continuousOn_fderivWithin
    (unique_strip h.width) le_rfl).comp projection.continuous.continuousOn project).clm_comp
      continuousOn_const).neg
  deriv := by
    intro z hz
    exact height.hasFDerivWithinAt.sub
      (((h.smooth.differentiableOn one_ne_zero _ (project hz)).hasFDerivWithinAt).comp z
        projection.hasFDerivWithinAt project)
  K := 1/2
  small := by norm_num
  bound := by
    intro z hz
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    let D := fderivWithin ℝ r (strip a b) (projection z)
    change ‖(0:ℝ) + -(D (0,v))‖ ≤ _
    rw [zero_add,norm_neg]
    rw [show ((0,v) : Point) = v • ((0,1) : Point) by simp, map_smul,norm_smul]
    have hd : ‖D (0,1)‖ ≤ 1/2 := h.small _ (project hz)
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

variable {R S : ι → Point → ℝ} {m : ℕ}

/-- The order-m jets may have large horizontal derivatives. -/
structure Data (δ : ι → ℝ≥0) (m : ℕ) (a b : ℝ) (R S : ι → Point → ℝ) : Prop where
  width : a < b
  left : ∀ i, Regular a b (R i)
  right : ∀ i, Regular a b (S i)
  jets : Jets δ (strip a b) m R S

namespace Data

variable (h : Data δ (n+1) a b R S)
include h

theorem shift :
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

theorem compare : Comparison δ n (fun i ↦ band (h.left i)) (fun i ↦ band (h.right i)) := by
  have hs : UniqueDiffOn ℝ (Slab a b) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc h.width)
  have hu := unique_strip h.width
  have hd := (h.jets.deriv hu).precomp hu hs projection project
  exact ⟨h.width,fun _ ↦ ⟨le_rfl,le_rfl⟩,h.shift,
    (Jets.const hs height).add ((hd.comp (Jets.const hs projection) hs).neg hs) hs⟩

end Data
end Construction
section TwoBands

variable {e : ℝ} {R S : ι → Point → ℝ}

/-- The terminal scalar with horizontal rescaling already applied. -/
def scalar (p : ℝ → ℝ) (r : Point → ℝ) := levels (displacement r) p

def rescale (Z : Event → ℝ) (t l : ℝ) (u : Point) := Z ((t,l*u.1),u.2)

theorem scalar_eq (p : ℝ → ℝ) (Z : Event → ℝ) (t : ℝ) (lam : ℝ → ℝ) :
    scalar p (rescale Z t (lam t)) = slice (W p lam Z) t := by
  funext z
  rfl

theorem split_integrable {r : Point → ℝ} (h : Regular a b r) (hp : Integrable p)
    (hs : ∀ y, y ∉ Icc a b → p y = 0) (z : Point) :
    Integrable ({y | displacement r (z,y) < y}.indicator p) := by
  let A := band h
  refine (hp.indicator (measurableSet_Ioi (a := A.invY z))).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Icc a b
  · change (Ioi (A.invY z)).indicator p y = {v | A.H (z,v)<v}.indicator p y
    simp only [indicator,mem_Ioi,mem_ofPred_eq,A.threshold_iff trivial hy]
  · simp [indicator,hs y hy]

theorem split_scalar {r : Point → ℝ} (ha : Regular (1-e) (1+e) r)
    (hb : Regular (-1-e) (-1+e) r) (hp : Continuous p)
    (hs : (plus e).indicator p + (minus e).indicator p = p) :
    scalar ((plus e).indicator p) r + scalar ((minus e).indicator p) r = scalar p r := by
  have h₁ (z) := split_integrable (p := (plus e).indicator p) ha
    ((integrable_indicator_iff (show MeasurableSet (plus e) from measurableSet_Icc)).mpr
      hp.integrableOn_Icc) (fun _ hy ↦ indicator_of_notMem hy _) z
  have h₂ (z) := split_integrable (p := (minus e).indicator p) hb
    ((integrable_indicator_iff (show MeasurableSet (minus e) from measurableSet_Icc)).mpr
      hp.integrableOn_Icc) (fun _ hy ↦ indicator_of_notMem hy _) z
  funext z
  simp only [Pi.add_apply,scalar,levels]
  rw [← integral_add' (h₁ z) (h₂ z),← indicator_add',hs]

theorem two_bands (h : Data δ (n+1) (1-e) (1+e) R S)
    (h' : Data δ (n+1) (-1-e) (-1+e) R S) (he : e ≤ 1/10)
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (plus e) ∪ interior (minus e) → p y = 0) :
    Jets δ univ (n+1) (fun i ↦ scalar p (R i)) (fun i ↦ scalar p (S i)) := by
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
  have h₁ : Jets δ univ (n+1) (fun i ↦ scalar ((plus e).indicator p) (R i))
      (fun i ↦ scalar ((plus e).indicator p) (S i)) := by
    apply h.compare.levels_jets (smooth_part isClosed_Icc isClosed_Icc hd heq hp)
    intro y hy
    by_cases hℓ : y ∈ plus e
    · change (plus e).indicator p y = 0
      rw [indicator_of_mem hℓ]
      exact hs y (fun h ↦ h.elim hy (fun h ↦ Set.disjoint_left.mp hd hℓ (interior_subset h)))
    · exact indicator_of_notMem hℓ _
  have h₂ : Jets δ univ (n+1) (fun i ↦ scalar ((minus e).indicator p) (R i))
      (fun i ↦ scalar ((minus e).indicator p) (S i)) := by
    apply h'.compare.levels_jets
      (smooth_part isClosed_Icc isClosed_Icc hd.symm ((add_comm _ _).trans heq) hp)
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
  exact h₁.add h₂ uniqueDiffOn_univ

def domain (e : ℝ) : Set Point := univ ×ˢ bands e


end TwoBands

end GsqgSingular.GraphLevel.Estimates
