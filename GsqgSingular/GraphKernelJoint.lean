/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelResult
public import GsqgSingular.GraphKernelBaseline
public import GsqgSingular.GraphKernelRows
public import GsqgSingular.GraphKernelCompatibility

@[expose] public section

/-!
# Joint Fréchet differentiability of the nonlinear graph potential

The vertical coordinate functions are compatible jets, including at the
four endpoints. Horizontal differentiation preserves compatibility in
the complete space of continuous functions on the two closed intervals.
This gives joint total order on the product domain.
-/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet
open GraphLevel (signedDensity)

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {α ε σ a : ℝ} {φ : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {f : Field}

theorem joint_of_vertical {F : ℝ → ℝ → ℂ}
    (hl : LocalPieces E) (hd : UniqueDiffOn ℝ E)
    (hf : ∀ x, ContDiffOn ℝ m (F x) E)
    (hv : ∀ j : Fin (m+1), ∃ V : ℝ → C(E,ℂ), ContDiff ℝ (m-j.val : ℕ) V ∧
      ∀ x : ℝ, ∀ y : E, V x y = iteratedDerivWithin j.val (F x) E y) :
    ContDiffOn ℝ m (fun z : Point => F z.1 z.2) (univ ×ˢ E) := by
  choose V hV hE using hv
  let W : ℕ → ℝ → C(E,ℂ) := fun j => if hj : j ≤ m then V ⟨j,by omega⟩ else 0
  have hW (j : ℕ) (hj : j ≤ m) : ContDiff ℝ (m-j : ℕ) (W j) := by
    rw [show W j = V ⟨j,by omega⟩ by simp [W,hj]]
    exact hV ⟨j,by omega⟩
  have he (j : ℕ) (hj : j ≤ m) (x : ℝ) :
      EqOn (Compactness.rep (W j x)) (iteratedDerivWithin j (F x) E) E := by
    intro y hy
    rw [Compactness.rep_of_mem _ hy,show W j = V ⟨j,by omega⟩ by simp [W,hj]]
    exact hE _ x ⟨y,hy⟩
  have hp (j : ℕ) (hj : j < m) (x : ℝ) : Pair E (W j x) (W (j+1) x) := by
    intro A hA _ _ y hy
    have hD := ((hf x).differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hj) hd
      y (hA hy)).hasDerivWithinAt
    rw [he _ hj x (hA hy),iteratedDerivWithin_succ]
    exact (hD.congr_of_mem (fun _ hz => he j hj.le x hz) (hA hy)).mono hA
  have hprod := joint_of_rows (m := m) uniqueDiffOn_univ hd convex_univ (mixedRow W)
    (fun _ _ h => mixedRow_continuous hW h)
    (fun _ _ h x _ _ hy => (mixedRow_first hW h x hy).hasDerivWithinAt)
    (fun _ _ h x _ _ hy => mixedRow_second hl hW hp h x hy)
  refine hprod.congr ?_
  rintro ⟨x,y⟩ hy
  rw [mixedRow,iteratedDeriv_zero]
  simpa only [iteratedDerivWithin_zero] using (he 0 (Nat.zero_le _) x hy.2).symm

/-- The mixed estimates give joint derivatives within the product with
the actual disconnected two-band label set. -/
theorem Regular.joint (h : Regular ε m σ K φ f) (h₀ : 0 < ε) (hε : ε ≤ 1/10) :
    ContDiffOn ℝ m (fun z : Point => graphDifference K σ (signedDensity φ) f (σ*z.1) z.2)
      (univ ×ˢ domain ε) := by
  obtain ⟨hc,_,_,hV⟩ := h
  let F := fun X => graphDifference K σ (signedDensity φ) f (σ*X)
  obtain ⟨hl,hd⟩ := domain_geometry h₀ hε
  have hh : ContDiffOn ℝ m (fun z : Point => (F z.1 z.2:ℂ)) (univ ×ˢ domain ε) := by
    refine joint_of_vertical (F := fun X y => (F X y:ℂ)) hl hd (fun X =>
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hc X)) ?_
    intro j
    obtain ⟨V,hv,he,_⟩ := hV j
    exact ⟨V,hv,he⟩
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re,F] using
    Complex.reCLM.contDiff.comp_contDiffOn hh

theorem joint_infty (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (h : ∀ m : ℕ, 0 < m → Regular ε m σ K φ f) :
    ContDiffOn ℝ ∞ (fun z : Point => graphDifference K σ (signedDensity φ) f (σ*z.1) z.2)
      (univ ×ˢ domain ε) := by
  rw [contDiffOn_infty]
  intro m
  exact ((h (m+1) (Nat.succ_pos _)).joint h₀ hε).of_le (Nat.cast_le.mpr (Nat.le_succ _))

/-- Restoring the undisturbed potential costs no derivative. -/
theorem Regular.potential_joint (hr : Regular ε m σ K φ f)
    (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    {χ : ℝ → ℝ} (hK : Agrees K α (greenConstant α) χ)
    (hχ : Measurable χ) (hbχ : ∀ r, |χ r| ≤ 1) :
    ContDiffOn ℝ m (fun z : Point =>
      GraphLevel.graphPotential K σ (signedDensity φ) f (σ*z.1,z.2)) (univ ×ˢ domain ε) := by
  have hB := baseline_joint ha hb h hε hK hχ hbχ σ
  simpa only [graphDifference,sub_add_cancel] using
    (hr.joint h₀ hε).add (hB.of_le (by simp))

theorem potential_infty (ha : 1 < α) (hb : α < 2)
    (h : Band.Bump ε φ) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    {χ : ℝ → ℝ} (hK : Agrees K α (greenConstant α) χ)
    (hχ : Measurable χ) (hbχ : ∀ r, |χ r| ≤ 1)
    (hr : ∀ m : ℕ, 0 < m → Regular ε m σ K φ f) :
    ContDiffOn ℝ ∞ (fun z : Point =>
      GraphLevel.graphPotential K σ (signedDensity φ) f (σ*z.1,z.2)) (univ ×ˢ domain ε) := by
  simpa only [graphDifference,sub_add_cancel] using
    (joint_infty h₀ hε hr).add (baseline_joint ha hb h hε hK hχ hbχ σ)

/-- Smoothness on the whole two-band product for the real harmonic.
The radius is chosen before all derivatives, cutoffs and positions. -/
theorem firstWave_joint {g : ℝ → ℂ} (ha : 1 < α) (hb : α < 2)
    (h : Band.Bump ε φ) (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hσ : 0 ≤ σ)
    (he : Band.GraphMode (Band.density φ) (α-1) σ 0 a g) (hg : ContDiff ℝ ∞ g) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, |r| ≤ R →
      let F := fun K (z : Point) =>
        GraphLevel.graphPotential K σ (signedDensity φ) (r • firstWave g) (σ*z.1,z.2)
      ContDiffOn ℝ ∞ (F (potential α (greenConstant α))) (univ ×ˢ domain ε) ∧
      ∀ ρ : ℝ → ℝ, Window ρ → ∀ d : ℝ, 8 ≤ d →
        ContDiffOn ℝ ∞ (F (cutoff ρ d α (greenConstant α))) (univ ×ˢ domain ε) := by
  obtain ⟨R,hR,hreg⟩ := firstWave_regular ha hb h h₀ hε hσ he hg
  refine ⟨R,hR,fun r hr => ?_⟩
  intro F
  constructor
  · exact potential_infty ha hb h h₀ hε (agrees_full α (greenConstant α)) measurable_const
      (by simp) fun m hm => (hreg r hr m hm).1
  · intro ρ hρ d hd
    exact potential_infty ha hb h h₀ hε (agrees_cutoff α (greenConstant α) hρ.one hd)
      (hρ.smooth.continuous.measurable.comp (measurable_id.div_const d))
      (fun _ => hρ.bound _) fun m hm => (hreg r hr m hm).2 ρ hρ d hd

end GsqgSingular.GraphKernel
