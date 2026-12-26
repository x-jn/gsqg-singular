/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowMarked
public import GsqgSingular.TrialChoicePrefix

@[expose] public section

/-!
# Excluding late windows on surviving compact families

A single matched time in the terminal interval forces a large measured
shear. All sufficiently high labels are excluded at once, irrespective
of the number of younger labels. A fixed label thus provides a strictly
positive gap to the horizon.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter MovingFrame Scales FrameChain
open TrialUpdate (Domain)
open TrialChoice (Observation)
open Causal.Observed (matrix)
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {α b first c C τ B S T M t u Λ : ℝ} {K : ℕ → ℝ}
    {i n : ℕ} {x : Domain α b first c C K} {y : ℕ → Stage b}

theorem log_stretch_bound {A : ℝ → Mat} (F : Frame T A) (hs : S ≤ T)
    (hm : ∀ s ∈ Icc 0 S, ‖A s‖ ≤ M) (ht : t ∈ Icc 0 S) (hu : u ∈ Icc 0 S) :
    |Real.log (F.g t) - Real.log (F.g u)| ≤ 2*M*|t-u| := by
  have hsub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hs
  have hd (s : ℝ) (h : s ∈ Icc 0 S) :
      HasDerivWithinAt (fun r => Real.log (F.g r))
        (chi (A s) (F.e s)) (Icc 0 S) s := by
    have hp := (F.positive s (hsub h)).ne'
    exact ((((F.dg s (hsub h)).log hp).mono hsub).congr_deriv (mul_div_cancel_right₀ _ hp))
  have hnorm (s : ℝ) (h : s ∈ Icc 0 S) : ‖chi (A s) (F.e s)‖ ≤ 2*M := by
    rw [Real.norm_eq_abs]
    have he := FirstStretch.unit_norm (F.unit s (hsub h))
    exact (FirstStretch.dot_matrix (A s) (F.e s) (F.e s)).trans ((mul_le_of_le_one_right (by positivity) he).trans
      ((mul_le_of_le_one_right (by positivity) he).trans
        (mul_le_mul_of_nonneg_left (hm s h) (by norm_num))))
  simpa only [Real.norm_eq_abs] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hnorm hu ht

theorem stretch_bounds {A : ℝ → Mat} (F : Frame T A) (hs : S ≤ T)
    (hm : ∀ s ∈ Icc 0 S, ‖A s‖ ≤ M) (ht : t ∈ Icc 0 S) :
    F.g t ∈ Icc (Real.exp (-(2*M*t))) (Real.exp (2*M*t)) := by
  have h := log_stretch_bound F hs hm ht (left_mem_Icc.mpr (ht.1.trans ht.2))
  rw [F.g_zero,Real.log_one,sub_zero,sub_zero,abs_of_nonneg ht.1] at h
  have hp := F.positive _ (Icc_subset_Icc_right hs ht)
  exact ⟨(Real.le_log_iff_exp_le hp).mp (abs_le.mp h).1,
    (Real.log_le_iff_le_exp hp).mp (abs_le.mp h).2⟩

theorem before_shear {p : Stage b} (h : p.admissible c C τ i)
    (hM : 4*M < c*H b i) (ht : t ∈ Icc 0 (Scales.T b)) (hm : ‖p.M t‖ ≤ M) :
    t < Scales.T b - τ*L b i^40 / H b i := by
  by_contra! hle
  have hshear : c*H b i ≤ shear (p.M t) (p.F.e t) := (h.shear t ⟨hle,ht.2⟩).1
  exact hM.not_ge (hshear.trans ((le_abs_self _).trans
    ((Stretch.shear_opNorm _ (p.F.unit _ ht)).trans
      (mul_le_mul_of_nonneg_left hm (by norm_num)))))

def gap (b τ : ℝ) (i : ℕ) : ℝ := τ*L b i^40 / H b i

theorem gap_pos (b : ℝ) (ht : 0 < τ) (i : ℕ) : 0 < gap b τ i :=
  div_pos (mul_pos ht (pow_pos (L_pos _ _) _)) (H_pos _ _)

def Quiet (b τ M S : ℝ) (N n : ℕ) (y : ℕ → Stage b) : Prop :=
  (∀ i ≤ n, ∀ t ∈ Icc 0 S, ‖(y i).M t‖ ≤ M ∧
      (y i).F.g t ∈ Icc (Real.exp (-(2*M*t))) (Real.exp (2*M*t)) ∧
      ∀ u ∈ Icc 0 S, |Real.log ((y i).F.g t) - Real.log ((y i).F.g u)| ≤ 2*M*|t-u|) ∧
    ∀ i ≥ N, i ≤ n → S < Scales.T b - gap b τ i

/-- No assumptions on trial error or support shape are used in obtaining
the time gap. The comparison of the *actual* and prescribed matrices
is needed on the indicated prefix. -/
theorem Survives.quiet (h : Survives α b first c C K) (ha : 1 < α) (hu : α < 2)
    (hb : 0 < b) (hf : 0 < first) (hc : 0 < c) (τ : ℝ) :
    ∃ M > 0, ∃ N : ℕ, 0 < N ∧ ∀ {B S Λ : ℝ} {n : ℕ}
      {x : Domain α b first c C K} {y : ℕ → Stage b},
      S ∈ Icc 0 (Scales.T b) → (∀ i ≤ n, (y i).admissible c C τ i) →
      Observation ha hu B S Λ n x y → Quiet b τ M S N n y := by
  obtain ⟨M,hM,hmat⟩ := h.matrices ha hu.le hb hf hc
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((tendsto_H hb).eventually (eventually_gt_atTop (4*M/c))).and
      (eventually_gt_atTop (0:ℕ)))
  refine ⟨M,hM,N,(hN N le_rfl).2,?_⟩
  intro B S Λ n x y hS had ho
  have hm (i : ℕ) (hi : i ≤ n) (s : ℝ) (hs : s ∈ Icc 0 S) : ‖(y i).M s‖ ≤ M := by
    rw [(ho.2 i hi).1 hs]
    exact hmat B n x i s (Icc_subset_Icc_right hS.2 hs)
  refine ⟨fun i hi t ht => ⟨hm i hi t ht,stretch_bounds (y i).F hS.2 (hm i hi) ht,
    fun u hu => log_stretch_bound (y i).F hS.2 (hm i hi) ht hu⟩,?_⟩
  intro i hi hin
  exact before_shear (had i hin) ((div_lt_iff₀' hc).mp (hN i hi).1) hS
    (hm i hin S (right_mem_Icc.mpr hS.1))

end GsqgSingular.OldFlow
end
