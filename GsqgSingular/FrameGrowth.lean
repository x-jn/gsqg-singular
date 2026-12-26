/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.FrameChain

@[expose] public section

/-!
# The length estimates of a chain of admissible stages
-/

noncomputable section
open Set Real
namespace GsqgSingular.FrameChain
open MovingFrame Scales LayerScale

variable {d : WaveBounds} {α b c C τ c₀ : ℝ} {n i : ℕ}

def lengths (y : ℕ → Stage b) : Lengths := fun i => (y i).F.g

theorem growth (hl : laws d α b c C τ c₀)
    {y : ℕ → Stage b} (h : ∀ i ≤ n, (y i).admissible c C τ i)
    (hp : ∀ i, i+1 ≤ n →
      follows b (budget d c₀ C) i (y i).F.g (y (i+1)).F.g) :
    Growth b c (budget d c₀ C) n (lengths y) := by
  refine ⟨fun i _ => (y i).F.g_zero, ?_, ?_, fun i hi => hp i hi⟩
  · intro i hi
    have h₁ : C ≤ budget d c₀ C := le_max_left _ _
    have hm : LaterStretch.Member c C τ (L b i) (H b i)
        (Ladder.p (L b 0) i) (y i).F (y i).ref := h i hi
    exact ⟨hm.grow.1, hm.grow.2.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h₁ (L_pos b i).le))⟩
  · intro i hi s t hs hst ht
    have hm : LaterStretch.Member c C τ (L b i) (H b i)
        (Ladder.p (L b 0) i) (y i).F (y i).ref := h i hi
    exact (hm.ratio s t hs hst ht).trans (mul_le_mul_of_nonneg_right
      (Ladder.p_bound hl.2.1 (L_pos b 0) i) ((y i).F.positive t ⟨hs.trans hst,ht⟩).le)

/- Joint continuity of the finite coefficients in a family of
trials. Frame dependence is derived from the differential equations. -/
variable {X : Type*} [TopologicalSpace X]

structure Family (y : X → Stage b) : Prop where
  matrix : Continuous fun z : X × Icc 0 (T b) => (y z.1).M z.2
  ref : Continuous fun z : X × Icc 0 (T b) => (y z.1).ref z.2

variable {y : X → Stage b}

theorem Family.frame (h : Family y) :
    FrameExistence.ContinuousFrame (m := fun x => (y x).M) (fun x => (y x).F) :=
  FrameExistence.frame_continuous (T_pos b).le h.matrix _

theorem Family.final (h : Family y) :
    Continuous fun x => (y x).F.g (T b) :=
  h.frame.g.comp (continuous_id.prodMk
    (continuous_const (y := (⟨T b, right_mem_Icc.mpr (T_pos b).le⟩ : Icc 0 (T b)))))

theorem Family.speed (h : Family y) (hα : 0 < α) (i : ℕ) :
    Continuous fun z : X × Icc 0 (T b) => (y z.1).speed α i z.2 := by
  have ht : Continuous fun z : X × Icc 0 (T b) => (y z.1).F.g (T b) :=
    h.final.comp continuous_fst
  exact continuous_const.mul ((h.frame.g.div ht (fun z =>
    ((y z.1).F.positive _ (right_mem_Icc.mpr (T_pos b).le)).ne')).rpow_const
      (fun _ => Or.inr hα.le))

theorem Family.amplitude (h : Family y) (hα : 0 < α) (i : ℕ) :
    Continuous fun x => H b (i+1) * (w b i / (y x).F.g (T b)) ^ α :=
  continuous_const.mul ((continuous_const.div h.final
    (fun x => ((y x).F.positive _ (right_mem_Icc.mpr (T_pos b).le)).ne')).rpow_const
      (fun _ => Or.inr hα.le))

structure WaveFamily (b : ℝ) (U : X → Wave) : Prop where
  A : Continuous fun z : X × Icc 0 (T b) => (U z.1).A z.2
  R : Continuous fun z : X × Icc 0 (T b) => (U z.1).R z.2

variable {U : X → Wave}

theorem families {A M : X → ℝ → Mat}
    (hc : Continuous fun z : X × Icc 0 (T b) => M z.1 z.2)
    (ha : Continuous fun z : X × Icc 0 (T b) => A z.1 z.2)
    (F : ∀ x, Frame (T b) (M x)) :
    Family (fun x => (⟨_, F x, FirstStretch.b₀ (A x) (F x)⟩ : Stage b)) := by
  have he := (FrameExistence.frame_continuous (T_pos b).le hc F).e
  have hj := J.continuous.comp he
  exact ⟨hc,(FrameExistence.dot_continuous he (ha.clm_apply hj)).add
    (FrameExistence.dot_continuous hj (ha.clm_apply he))⟩

theorem WaveFamily.seed (h : WaveFamily b U) (G : ∀ x, Frame (T b) ((U x).A+(U x).R)) :
    Family (fun x => (U x).seed (b := b) (G x)) :=
  families (M := fun x => (U x).A + (U x).R) (A := fun x => (U x).A) (h.A.add h.R) h.A G

theorem Family.predicted (h : Family y) (hα : 0 < α) (i : ℕ)
    (hw : WaveFamily b U) :
    Continuous fun z : X × Icc 0 (T b) =>
      PredictionRate.predicted (y z.1).F ((y z.1).speed α i) (U z.1).A z.2 :=
  h.matrix.add ((h.speed hα i).smul ((rotation.continuous.comp h.frame.e).clm_comp
    (hw.A.clm_comp (transpose.continuous.comp h.frame.e))))

theorem Family.advance (h : Family y) (hα : 0 < α) (i : ℕ)
    (hw : WaveFamily b U) (G : ∀ x, Frame (T b) ((U x).coeff α i (y x))) :
    Family (fun x => (U x).advance α i (y x) (G x)) :=
  families (M := fun x => (U x).coeff α i (y x))
    (A := fun x => PredictionRate.predicted (y x).F ((y x).speed α i) (U x).A)
    ((h.predicted hα i hw).add hw.R) (h.predicted hα i hw) G

end GsqgSingular.FrameChain
