/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentCell
public import GsqgSingular.BareTangentCore
public import GsqgSingular.BareTangentConcrete

@[expose] public section

/-!
# The true periodic initial profile at arbitrary width and length

Compact support is imposed on the central lift and then copied to
every lattice translate. The initial derivative budget is independent
of the number of iterates, of the width and of the enlargement factor.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology Real
namespace GsqgSingular.BareTangent
open PV.Convolution.Growth (Gevrey)
open Band (Bump b)

variable {w R r h A e : ℝ} {φ : ℝ → ℝ}

def zoom (w r : ℝ) : Point →L[ℝ] Point :=
  ((w*r)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)

def patch (φ : ℝ → ℝ) (w r : ℝ) := core φ ∘ zoom w r

def seed (φ : ℝ → ℝ) (w r : ℝ) := fold (patch φ w r)

theorem zoom_eval (w r : ℝ) (z : Point) : zoom w r z = (z.1 / (w*r), z.2 / w) := by
  change ((w*r)⁻¹ * z.1,w⁻¹ * z.2) = _
  rw [div_eq_inv_mul,div_eq_inv_mul]

theorem patch_eq (φ : ℝ → ℝ) (w r : ℝ) (z : Point) :
    patch φ w r z = cutoff (z.1/(w*r)) * b φ (z.2/w) := by
  rw [patch,Function.comp_apply,zoom_eval,core]

theorem patch_support (hp : Bump e φ) (he : e ≤ 1/10)
    (hw : 0 < w) (hr : 2 ≤ r) (z : Point) (hz : w*r ≤ ‖z‖) : patch φ w r z = 0 := by
  have hr' : 0 < r := by linarith
  rw [Prod.norm_def, Real.norm_eq_abs,Real.norm_eq_abs,le_max_iff] at hz
  rw [patch_eq]
  rcases hz with hz|hz
  · refine (congrArg (fun t => t * b φ (z.2/w)) (cutoff_zero ?_)).trans (zero_mul _)
    rw [abs_div,abs_of_pos (mul_pos hw hr'),le_div_iff₀ (mul_pos hw hr')]
    nlinarith
  · rw [hp.outer_zero he, mul_zero]
    rw [abs_div,abs_of_pos hw,le_div_iff₀ hw]
    exact (mul_le_mul_of_nonneg_right (by linarith : 1+e ≤ r) hw.le).trans
      ((mul_comm r w).le.trans hz)

theorem patch_small (hp : Bump e φ) (he : e ≤ 1/10)
    (hw : 0 < w) (hr : 2 ≤ r) (hs : w*r ≤ 1) :
    ∀ z, 1 ≤ ‖z‖ → patch φ w r z = 0 :=
  fun z hz => patch_support hp he hw hr z (hs.trans hz)

theorem seed_support (hp : Bump e φ) (he : e ≤ 1/10) (hw : 0 < w) (hr : 2 ≤ r) :
    tsupport (seed φ w r) ⊆ copies (Metric.closedBall 0 (w*r)) := by
  refine fold_support (isCompact_closedBall _ _) ?_
  intro z hz
  exact mem_closedBall_zero_iff.mpr
    (le_of_not_gt (fun h => hz (patch_support hp he hw hr z h.le)))

theorem seed_regular (hp : Bump e φ) (he : e ≤ 1/10) (hg : Gevrey univ φ)
    (hw : 0 < w) (hr : 2 ≤ r) (hs : w*r ≤ 1) :
    SmoothPeriodic (seed φ w r) :=
  fold_regular (patch_small hp he hw hr hs)
    ((contDiffOn_univ.mp (core_gevrey hp he hg).1).comp (zoom w r).contDiff)

theorem seed_even (hp : Bump e φ) (he : e ≤ 1/10)
    (hw : 0 < w) (hr : 2 ≤ r) (hs : w*r ≤ 1) : Function.Even (seed φ w r) := by
  apply fold_even (patch_small hp he hw hr hs)
  intro z
  rw [patch,Function.comp_apply,Function.comp_apply,map_neg,core_even φ _]

theorem seed_central (hp : Bump e φ) (he : e ≤ 1/10)
    (hw : 0 < w) (hr : 2 ≤ r) (hs : w*r ≤ 1) {z : Point} (hz : z ∈ cell) :
    seed φ w r z = cutoff (z.1/(w*r)) * b φ (z.2/w) :=
  (fold_cell (patch_small hp he hw hr hs) ((cell_norm hz).trans_lt
    (by linarith))).trans (patch_eq _ _ _ _)

theorem seed_plateau (hp : Bump e φ) (he : e ≤ 1/10)
    (hw : 0 < w) (hr : 2 ≤ r) (hs : w*r ≤ 1) {z : Point} (hz : z ∈ cell)
    (hx : |z.1| ≤ (3/5)*(w*r)) (hy : |z.2| ≤ (1-e)*w) : seed φ w r z = 1 := by
  have hr' : 0 < r := by linarith
  rw [seed_central hp he hw hr hs hz,
    cutoff_one (by rwa [abs_div,abs_of_pos (mul_pos hw hr'),div_le_iff₀ (mul_pos hw hr')]),
    hp.plateau he (by rwa [abs_div,abs_of_pos hw,div_le_iff₀ hw]),one_mul]

theorem zoom_test (hw : 0 < w) (hr : 2 ≤ r) (hs : h*R ≤ r)
    {v : Point} (hv : v ∈ initialTests w R h) : ‖zoom w r v‖ ≤ 1 := by
  have hr' : 0 < r := by linarith
  rw [zoom_eval,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [abs_div,abs_of_pos hw,abs_of_pos (mul_pos hw hr'),
    max_le_iff,div_le_iff₀ hw,div_le_iff₀ (mul_pos hw hr'),one_mul]
  exact ⟨hv.1.trans ((mul_le_mul_of_nonneg_right hs hw.le).trans_eq (mul_comm _ _)),hv.2⟩

theorem seed_bound (hp : Bump e φ) (he : e ≤ 1/10) (hg : Gevrey univ φ)
    (hw : 0 < w) (hr : 2 ≤ r) (hs : w*r ≤ 1) (hR : h*R ≤ r)
    {C : ℝ} (hC : 1 ≤ C) (hA : C ≤ A)
    (hcore : ∀ k : ℕ, ∀ x, ‖iteratedFDeriv ℝ k (core φ) x‖ ≤ weight C k)
    (S : Set Point) (L : ℕ) :
    Bound S (fun _ => initialTests w R h) A L (seed φ w r) 1 := by
  intro k _ z _ v hv
  have hc := contDiffOn_univ.mp (core_gevrey hp he hg).1
  obtain ⟨j,hj⟩ := fold_local (patch_small hp he hw hr hs) z
  rw [seed, (hj.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_comp_sub,patch,
    (zoom w r).iteratedFDeriv_comp_right hc _ (by simp), one_mul]
  let P := iteratedFDeriv ℝ k (core φ) (zoom w r (z-lattice j))
  change |P (fun i => zoom w r (v i))| ≤ _
  rw [← Real.norm_eq_abs]
  refine (P.le_opNorm _).trans ?_
  have hp' : (∏ i, ‖zoom w r (v i)‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => zoom_test hw hr hR (hv i))
  refine (mul_le_of_le_one_right (norm_nonneg P) hp').trans ((hcore k _).trans ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hC) hA k)
    (by positivity)

end GsqgSingular.BareTangent
