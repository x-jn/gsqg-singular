/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/JointSmooth.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Velocity
public import GsqgSingular.UniformDecay
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

/-!
# Joint smoothness up to both time endpoints

For the velocity in `in:eq` and Lemma 6.3, sum the Fourier series on the
closed time slab. Differentiate first on its open interior and pass to the
boundary using the continuous sum of the derivatives there. No regularity of
the input outside the closed time interval enters this argument.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section
namespace GsqgSingular.JointSmooth

section Series

variable {ι : Type*} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} {f : ι → E → F}

/-- Termwise first derivative on the closure of an open convex domain. -/
theorem hasFDerivWithinAt_sum
    (ho : IsOpen s) (hc : Convex ℝ s) (hu : UniqueDiffOn ℝ (closure s))
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (closure s))
    {u v : ι → ℝ} (hu₀ : Summable u) (hv : Summable v)
    (hb : ∀ j x, x ∈ closure s → ‖f j x‖ ≤ u j)
    (hd : ∀ j x, x ∈ closure s → ‖fderivWithin ℝ (f j) (closure s) x‖ ≤ v j)
    (x : E) (hx : x ∈ closure s) :
    HasFDerivWithinAt (fun y => ∑' j, f j y)
      (∑' j, fderivWithin ℝ (f j) (closure s) x) (closure s) x := by
  let d (j : ι) := fderivWithin ℝ (f j) (closure s)
  have h₀ : ContinuousOn (fun y => ∑' j, f j y) (closure s) :=
    continuousOn_tsum (fun j => (hf j).continuousOn) hu₀ hb
  have h₁ : ContinuousOn (fun y => ∑' j, d j y) (closure s) :=
    continuousOn_tsum (fun j => (hf j).continuousOn_fderivWithin hu (by simp)) hv hd
  have h (y : E) (hy : y ∈ s) :
      HasFDerivAt (fun z => ∑' j, f j z) (∑' j, d j y) y := by
    refine hasFDerivAt_tsum_of_isPreconnected (f' := d) hv ho hc.isPreconnected
      (fun j z hz => ?_) (fun j z hz => hd j z (subset_closure hz))
      hy (.of_norm_bounded hu₀ fun j => hb j y (subset_closure hy)) hy
    exact (((hf j).differentiableOn (by simp)) z
      (subset_closure hz)).hasFDerivWithinAt.hasFDerivAt
        (mem_of_superset (ho.mem_nhds hz) subset_closure)
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (h y hy).differentiableAt.differentiableWithinAt) hc ho
    (fun y hy => (h₀ y hy).mono subset_closure) ?_
  exact ((h₁ x hx).mono subset_closure).tendsto.congr'
    (eventuallyEq_of_mem self_mem_nhdsWithin fun y hy => (h y hy).fderiv.symm)

/-- Uniform summable bounds on all within-derivatives suffice on a closed slab.
The induction also applies to operator-valued summands at each derivative order. -/
theorem smooth_sum
    (ho : IsOpen s) (hc : Convex ℝ s) (hu : UniqueDiffOn ℝ (closure s))
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (closure s))
    (hb : ∀ n : ℕ, ∃ b : ι → ℝ, Summable b ∧
      ∀ j x, x ∈ closure s → ‖iteratedFDerivWithin ℝ n (f j) (closure s) x‖ ≤ b j) :
    ContDiffOn ℝ ∞ (fun x => ∑' j, f j x) (closure s) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero =>
    obtain ⟨b, hbs, h⟩ := hb 0
    simp only [norm_iteratedFDerivWithin_zero] at h
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_tsum (fun j => (hf j).continuousOn) hbs h
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
    let d (j : ι) := fderivWithin ℝ (f j) (closure s)
    have hfd (j : ι) : ContDiffOn ℝ ∞ (d j) (closure s) :=
      (hf j).fderivWithin hu (by simp)
    have hbd (m : ℕ) : ∃ b : ι → ℝ, Summable b ∧
        ∀ j x, x ∈ closure s → ‖iteratedFDerivWithin ℝ m (d j) (closure s) x‖ ≤ b j := by
      obtain ⟨b, hbs, h⟩ := hb (m + 1)
      refine ⟨b, hbs, fun j x hx => ?_⟩
      unfold d
      rw [norm_iteratedFDerivWithin_fderivWithin hu hx]
      exact h j x hx
    obtain ⟨u, hus, hv₀⟩ := hb 0
    obtain ⟨v, hvs, hv₁⟩ := hbd 0
    simp only [norm_iteratedFDerivWithin_zero] at hv₀ hv₁
    exact ⟨by simp, _, ih hfd hbd,
      hasFDerivWithinAt_sum ho hc hu hf hus hvs hv₀ hv₁⟩

end Series

section Slab

open Synthesis

/-- Closed slab used in the definition of `Solves`. -/
def slab (S : ℝ) : Set (ℝ × Point) := Icc 0 S ×ˢ (univ : Set Point)

variable {S : ℝ}

theorem slab_unique (hS : 0 < S) : UniqueDiffOn ℝ (slab S) :=
  (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ

theorem smooth_sum_slab {f : Mode → ℝ × Point → ℂ} (hS : 0 < S)
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) (slab S))
    (hb : ∀ n : ℕ, ∃ b : Mode → ℝ, Summable b ∧
      ∀ k p, p ∈ slab S → ‖iteratedFDerivWithin ℝ n (f k) (slab S) p‖ ≤ b k) :
    ContDiffOn ℝ ∞ (fun p => ∑' k, f k p) (slab S) := by
  have he : closure (Ioo 0 S ×ˢ (univ : Set Point)) = slab S := by
    rw [closure_prod_eq, closure_Ioo hS.ne, closure_univ, slab]
  have hu := slab_unique hS
  rw [← he] at hu hf hb ⊢
  exact smooth_sum (isOpen_Ioo.prod isOpen_univ)
    ((convex_Ioo _ _).prod convex_univ) hu hf hb

/-- Lifting a time coefficient to the slab incurs no derivative cost. -/
theorem time_bound (hS : 0 < S) {a : ℝ → ℂ} (ha : ContDiffOn ℝ ∞ a (Icc 0 S))
    {p : ℝ × Point} (hp : p ∈ slab S) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun z : ℝ × Point => a z.1) (slab S) p‖ ≤
      ‖iteratedDerivWithin n a (Icc 0 S) p.1‖ := by
  let T := ContinuousLinearMap.fst ℝ ℝ Point
  have he : T ⁻¹' Icc 0 S = slab S := by
    ext r
    simp [slab, T]
  have hu : UniqueDiffOn ℝ (T ⁻¹' Icc 0 S) := he.symm ▸ slab_unique hS
  have hcomp := T.iteratedFDerivWithin_comp_right ha (uniqueDiffOn_Icc hS)
    hu (x := p) hp.1 (by simp : (n : WithTop ℕ∞) ≤ ∞)
  rw [he] at hcomp
  change ‖iteratedFDerivWithin ℝ n (a ∘ T) (slab S) p‖ ≤ _
  rw [hcomp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ Point))

/-- Twice-periodic Fourier characters, lifted as functions of space-time. -/
theorem space_bound (hS : 0 < S) (k : Mode)
    {p : ℝ × Point} (hp : p ∈ slab S) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun z : ℝ × Point => basis k z.2) (slab S) p‖ ≤
      weight k ^ n := by
  let X := ContinuousLinearMap.snd ℝ ℝ Point
  have hs : ContDiff ℝ ∞ (basis k ∘ X) := (basis_smooth k).comp_continuousLinearMap
  change ‖iteratedFDerivWithin ℝ n (basis k ∘ X) (slab S) p‖ ≤ _
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (slab_unique hS)
    (hs.of_le (by simp)).contDiffAt hp, X.iteratedFDeriv_comp_right (basis_smooth k) p
    (by simp : (n : WithTop ℕ∞) ≤ ∞)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ Point))).trans
      (basis_bound k n _)

/-- Joint derivatives of the real synthesis under a bounded Fourier multiplier.
The order `i` in the binomial sum counts time derivatives. Every spatial
derivative costs at most one power of the weight. -/
theorem smooth_realSeries
    (hS : 0 < S) {a : Mode → ℝ → ℂ} (ha : ∀ k, ContDiffOn ℝ ∞ (a k) (Icc 0 S))
    (hm : ∀ m n : ℕ, ∃ B : Mode → ℝ, Summable B ∧ ∀ k, ∀ t ∈ Icc 0 S,
      weight k ^ m * ‖iteratedDerivWithin n (a k) (Icc 0 S) t‖ ≤ B k)
    {c : Mode → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point => realSeries (fun k => c k * a k p.1) p.2)
      (slab S) := by
  let F := fun (k : Mode) (p : ℝ × Point) => a k p.1
  let G := fun (k : Mode) (p : ℝ × Point) => basis k p.2
  let U := fun k p => c k * F k p * G k p
  have hf (k) : ContDiffOn ℝ ∞ (F k) (slab S) :=
    (ha k).comp contDiffOn_fst (fun _ hp => hp.1)
  have hg (k) : ContDiffOn ℝ ∞ (G k) (slab S) :=
    (basis_smooth k).comp_contDiffOn contDiffOn_snd
  have hcf (k) : ContDiffOn ℝ ∞ (fun p => c k * F k p) (slab S) :=
    contDiffOn_const.mul (hf k)
  refine Complex.reCLM.contDiff.comp_contDiffOn (smooth_sum_slab (f := U)
    hS (fun k => (hcf k).mul (hg k)) ?_)
  intro n
  choose B hB hb using hm
  refine ⟨fun k => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B (n-i) i k,
    summable_sum (f := fun i k => (n.choose i : ℝ) * B (n-i) i k)
      (fun i _ => (hB (n-i) i).mul_left _), ?_⟩
  intro k p hp
  have hu := slab_unique hS
  refine (norm_iteratedFDerivWithin_mul_le (hcf k) (hg k) hu hp (n := n)
    (by simp)).trans (Finset.sum_le_sum fun i _ => ?_)
  have ht : ‖iteratedFDerivWithin ℝ i (fun y => c k * F k y) (slab S) p‖ ≤
      ‖iteratedDerivWithin i (a k) (Icc 0 S) p.1‖ := by
    change ‖iteratedFDerivWithin ℝ i (c k • F k) (slab S) p‖ ≤ _
    rw [iteratedFDerivWithin_const_smul_apply (((hf k).of_le (by simp)) p hp)
      hu hp, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc k)).trans
      (time_bound hS (ha k) hp i)
  rw [mul_assoc, mul_comm _ (‖iteratedFDerivWithin ℝ (n - i) (G k) (slab S) p‖)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact (mul_le_mul (space_bound hS k hp (n - i)) ht (norm_nonneg _)
    (pow_nonneg (weight_pos _).le _)).trans (hb (n - i) i k p.1 hp.1)

end Slab

section Path

open Synthesis UniformDecay

variable {S α : ℝ} {θ : Path}

/-- The zero-mode-normalized stream function is regular on the same slab.
This only uses the symbol estimate for the potential. -/
theorem potential_regular (hα : α ≤ 2) (h : Regular S θ) :
    Regular S (fun t => potential α (θ t)) := by
  refine ⟨h.positive, ?_, fun _ ht => (Synthesis.potential_regular hα (h.slice ht)).2⟩
  refine smooth_realSeries (a := fun k t => fourier (θ t) k)
    (c := fun k => (symbol α k : ℂ)) h.positive h.coeff_smooth h.moments ?_
  intro k
  simpa only [Complex.norm_real, Real.norm_eq_abs] using Synthesis.symbol_bound α hα k

end Path

end GsqgSingular.JointSmooth
