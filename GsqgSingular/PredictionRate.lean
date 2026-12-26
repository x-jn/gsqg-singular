/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/PredictionRate.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.EarlyStretch

@[expose] public section

/-!
# The norm and variation of the matrix before projection

Lemma 6.8, Step 6 and Lemma 6.22, Step 4. The product norm on the
physical plane costs at most a factor of two for each rotation. Difference
estimates use the same angular variable in the two conjugating factors.
-/
noncomputable section
namespace GsqgSingular.PredictionRate
open Set MovingFrame FirstStretch

variable {T : ℝ} {M : ℝ → Mat}

theorem axes (e : Point) : ‖rotation e‖ ≤ 2*‖e‖ ∧ ‖transpose e‖ ≤ 2*‖e‖ := by
  have h₁ : |e.1| ≤ ‖e‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le e
  have h₂ : |e.2| ≤ ‖e‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le e
  have hr : Box (rotation e) ‖e‖ := by
    constructor <;> simp [Stretch.entries,rotation_apply,h₁,h₂]
  have ht : Box (transpose e) ‖e‖ := by
    constructor <;> simp [Stretch.entries,transpose_apply,dot,J_apply,h₁,h₂]
  exact ⟨hr.opNorm,ht.opNorm⟩

def conjugate (e : Point) (A : Mat) (f : Point) :=
  (rotation e).comp (A.comp (transpose f))

theorem conjugate_le {e f : Point} {A : Mat} {r s B : ℝ}
    (he : ‖e‖ ≤ r) (hA : ‖A‖ ≤ B) (hf : ‖f‖ ≤ s) :
    ‖conjugate e A f‖ ≤ 4 * r * B * s := by
  have hr := (norm_nonneg _).trans he
  have hb := (norm_nonneg _).trans hA
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hl := (axes e).1.trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  have ht := (axes f).2.trans (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 2))
  refine (mul_le_mul hl ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hA ht (norm_nonneg _) hb)) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem conjugate_sub {e f : Point} {A B : Mat} {E : ℝ}
    (he : ‖e‖ ≤ 1) (hf : ‖f‖ ≤ 1) (hA : ‖A‖ ≤ E) (hB : ‖B‖ ≤ E) :
    ‖conjugate e A e - conjugate f B f‖ ≤ 4*‖A-B‖ + 8*E*‖e-f‖ := by
  have heq : conjugate e A e - conjugate f B f =
      conjugate (e-f) A e + conjugate f (A-B) e + conjugate f B (e-f) := by
    unfold conjugate
    rw [map_sub,map_sub,ContinuousLinearMap.sub_comp,ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub,ContinuousLinearMap.comp_sub,ContinuousLinearMap.comp_sub]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (conjugate_le le_rfl hA he)
      (conjugate_le hf le_rfl he))) (conjugate_le hf hB le_rfl)).trans_eq ?_)
  ring

def predicted (F : Frame T M) (ν : ℝ → ℝ) (A : ℝ → Mat) (t : ℝ) : Mat :=
  M t + ν t • (rotation (F.e t)).comp ((A t).comp (transpose (F.e t)))

def bound (C : ℝ) := 1 + 72 * (C+2) + 16*C

theorem bound_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ bound C := by unfold bound; positivity

variable (F : Frame T M) (ν : ℝ → ℝ) (A : ℝ → Mat)

theorem norm_bound {C H β t : ℝ} (ht : t ∈ Icc 0 T)
    (hM : ‖M t‖ ≤ H) (hν : |ν t| ≤ 4*H) (hA : ‖A t‖ ≤ 2*(C+2+β)) :
    ‖predicted F ν A t‖ ≤ (1+32*(C+2+β))*H := by
  have hu := unit_norm (F.unit t ht)
  have hH := (norm_nonneg _).trans hM
  unfold predicted
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  refine (add_le_add hM (mul_le_mul hν (conjugate_le hu hA hu) (norm_nonneg _)
    (by positivity))).trans_eq ?_
  ring

theorem diff {I : Set ℝ} {C H L : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) (hi : I ⊆ Icc 0 T)
    (he : ∀ v ∈ I, ∀ w ∈ I, ‖F.e v-F.e w‖ ≤ 2*H*(L⁻¹)^78*|v-w|)
    (hν : ∀ t ∈ I, |ν t| ≤ 2*H)
    (hdν : ∀ v ∈ I, ∀ w ∈ I, |ν v-ν w| ≤ H^2*(L⁻¹)^78*|v-w|)
    (hA : ∀ t ∈ I, ‖A t‖ ≤ 2*(C+2))
    (hdA : ∀ v ∈ I, ∀ w ∈ I, ‖A v-A w‖ ≤ 2*C*H*(L⁻¹)^78*|v-w|)
    (hdM : ∀ v ∈ I, ∀ w ∈ I, ‖M v-M w‖ ≤ H^2*(L⁻¹)^78*|v-w|)
    {v w : ℝ} (hv : v ∈ I) (hw : w ∈ I) :
    ‖predicted F ν A v - predicted F ν A w‖ ≤ bound C*H^2*(L⁻¹)^78*|v-w| := by
  let B := fun t ↦ conjugate (F.e t) (A t) (F.e t)
  have hu := unit_norm (F.unit v (hi hv))
  have hu' := unit_norm (F.unit w (hi hw))
  have heq : predicted F ν A v - predicted F ν A w =
      M v - M w + ((ν v-ν w) • B v + ν w • (B v-B w)) := by
    change M v + ν v • B v - (M w + ν w • B w) = _
    have ea : (ν v-ν w) • B v = ν v • B v - ν w • B v := _root_.sub_smul (ν v) (ν w) (B v)
    have eb : ν w • (B v-B w) = ν w • B v - ν w • B w := _root_.smul_sub (ν w) (B v) (B w)
    rw [ea,eb]
    abel
  have hdB := (conjugate_sub hu hu' (hA v hv) (hA w hw)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hdA v hv w hw) (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left (he v hv w hw) (by positivity)))
  have h₁ := mul_le_mul (hdν v hv w hw) (conjugate_le hu (hA v hv) hu)
    (norm_nonneg _) ((abs_nonneg _).trans (hdν v hv w hw))
  have h₂ := mul_le_mul (hν w hw) hdB (norm_nonneg _) (by positivity)
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (add_le_add (hdM v hv w hw) (add_le_add h₁ h₂)).trans_eq ?_
  unfold bound
  ring

end GsqgSingular.PredictionRate
