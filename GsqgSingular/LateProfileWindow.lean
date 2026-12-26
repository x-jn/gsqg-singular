/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileSupport

@[expose] public section

/-!
# The ordinary derivative bounds on a periodic cutoff

The selector agrees locally with a translate of the smooth central
window, also at either seam. Only the inverse width of the transition
enters the constants. In particular they do not grow with the length
of the plateau, the number of corrections, or the period.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.LateProfile.Window
open GraphLevel GraphLevel.Estimates

variable {P r Δ B e : ℝ} {f g u : ℝ → ℝ} {m : ℕ}

theorem local_shift (hr : 0 ≤ r) (hp : r < P)
    (hf : Function.Periodic f (2*P)) (he : ∀ x, |x| ≤ P → f x = g x)
    (hg : ∀ x, r < |x| → g x = 0) (x : ℝ) :
    ∃ z : ℝ, f =ᶠ[𝓝 x] (fun y => g (y-z)) := by
  have hP : 0 < 2*P := by linarith
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hP x (-P)
  let z := k • (2*P)
  have hx : |x-z| < 2*P-r := abs_lt.mpr
    ⟨by unfold z; linarith [hk.1],by unfold z; linarith [hk.2]⟩
  refine ⟨z,?_⟩
  have hc : Continuous (fun y => |y-z|) := (continuous_id.sub continuous_const).abs
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  rw [← hf.sub_zsmul_eq (x := y) k]
  rcases le_or_gt |y-z| P with h | h
  · exact he _ h
  · exact (Primitive.seam hr hf (fun s hs hs' => (he s hs').trans (hg s hs))
      (hp.trans h) hy).trans (hg _ (hp.trans h)).symm

theorem periodic_regular (hr : 0 ≤ r) (hp : r < P)
    (hf : Function.Periodic f (2*P)) (he : ∀ x, |x| ≤ P → f x = g x)
    (hg : ∀ x, r < |x| → g x = 0)
    (hs : ContDiff ℝ ∞ g) (hb : ∀ j ≤ m, ∀ x, ‖iteratedDeriv j g x‖ ≤ B) :
    ContDiff ℝ ∞ f ∧ ∀ j ≤ m, ∀ x, ‖iteratedDeriv j f x‖ ≤ B := by
  constructor
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    obtain ⟨z,hz⟩ := local_shift hr hp hf he hg x
    have h : ContDiff ℝ ∞ (fun y => g (y-z)) := hs.comp (contDiff_id.sub contDiff_const)
    exact h.contDiffAt.congr_of_eventuallyEq hz
  · intro j hj x
    obtain ⟨z,hz⟩ := local_shift hr hp hf he hg x
    rw [hz.iteratedDeriv_eq j,iteratedDeriv_comp_sub_const]
    exact hb _ hj _

theorem dilate (hΔ : 1 ≤ Δ) (hs : ContDiff ℝ ∞ f)
    (hb : ∀ j ≤ m, ∀ x, ‖iteratedDeriv j f x‖ ≤ B) :
    ∀ j ≤ m, ∀ x, ‖iteratedDeriv j (fun z => f (z/Δ)) x‖ ≤ B := by
  intro j hj x
  have hd := zero_lt_one.trans_le hΔ
  have h : (fun z => f (z/Δ)) = fun z => f (Δ⁻¹*z) := by simp [div_eq_inv_mul]
  rw [h,iteratedDeriv_comp_const_mul (n := j) (hs.of_le (by simp)),norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
    exact inv_le_one_of_one_le₀ hΔ))).trans (hb j hj _)

theorem derivative_formula (M : ℝ) (hs : ContDiff ℝ ∞ u)
    (hd : ∀ x, HasDerivAt f (u (x+M) - u (x-M)) x) (j : ℕ) (x : ℝ) :
    iteratedDeriv (j+1) f x = iteratedDeriv j u (x+M) - iteratedDeriv j u (x-M) := by
  have h : deriv f = (fun s => u (s+M)) - (fun s => u (s-M)) :=
    funext fun s => (hd s).deriv
  have h₁ : ContDiff ℝ j (fun s => u (s+M)) :=
    (hs.of_le (by simp)).comp (contDiff_id.add contDiff_const)
  have h₂ : ContDiff ℝ j (fun s => u (s-M)) :=
    (hs.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  rw [iteratedDeriv_succ',h,iteratedDeriv_sub h₁.contDiffAt h₂.contDiffAt,
    iteratedDeriv_comp_add_const,iteratedDeriv_comp_sub_const]

theorem horizontal_bound (he : 0 < e) (hs : ContDiff ℝ ∞ f)
    (hb : ∀ j ≤ m, ∀ x, ‖iteratedDeriv j f x‖ ≤ B) :
    Bounded (domain e) m B (fun z => f z.1) := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hX : ‖X‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun z => by rw [one_mul]; exact norm_fst_le z)
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have h : ContDiff ℝ ∞ (f ∘ X) := hs.comp_continuousLinearMap
  change Bounded (domain e) m B (f ∘ X)
  refine ⟨(h.of_le (by simp)).contDiffOn,fun j hj z hz => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (h.of_le (by simp)).contDiffAt hz,
    X.iteratedFDeriv_comp_right hs z (by simp : (j : ℕ∞ω) ≤ ∞)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hX)).trans
    (hb j hj _)

end GsqgSingular.LateProfile.Window
