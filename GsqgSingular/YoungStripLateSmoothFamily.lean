/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateCell

@[expose] public section

/-!
# Joint continuity of the spatial jets on a moving horizontal period
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Filter MeasureTheory
open scoped ContDiff Topology
open Horizontal.Capped (Grid)
open PreparedYoung (potential blend size Source collar packetGrid)
open GraphLevel (center_translates abs_center)
open PacketBudget (radius)
open StripTimes (q)

namespace Late

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {G : Grid} {d α k R T : ℝ} {a : X → Path}
    {u : Y → X} {t : Y → Icc 0 T} {p : Y → Point}

/-- Compactness supplies a finite constant at each fixed order. No
uniformity in the cutoff is needed in the continuity assertion. -/
theorem kernel_price {f : Field} (hf : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ PreparedYoung.Bound (fun x => ‖iteratedFDeriv ℝ n f x‖) A := by
  obtain ⟨C,_,hc⟩ := hf.exists_bound_iteratedFDeriv hs n
  let w := fun x => ‖iteratedFDeriv ℝ n f x‖
  have hi : Integrable w :=
    (hs.continuous_iteratedFDeriv (show (n : ℕ∞ω) ≤ ∞ by simp)).norm.integrable_of_hasCompactSupport
      (hf.iteratedFDeriv (𝕜:=ℝ) n).norm
  exact ⟨max 1 (max C (∫ x, w x)),zero_lt_one.trans_le (le_max_left _ _),
    fun _ => norm_nonneg _,fun x => (hc n le_rfl x).trans
      ((le_max_left _ _).trans (le_max_right _ _)),hi,
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem potential_joint (ha : TrialYoung.UniformL1 T a) (hd : 1 ≤ d)
    (α : ℝ) (hu : Continuous u) (ht : Continuous t) (hp : Continuous p) (n : ℕ) :
    Continuous fun y => iteratedFDeriv ℝ n (potential α d (a (u y) (t y))) (p y) := by
  let F := fun y => a (u y) (t y)
  have hi (y : Y) : Integrable (F y) := ha.1 (u y) _ (t y).property
  have h₀ := PreparedYoung.collar_compact α hd
  have h₁ := PreparedYoung.collar_smooth α (zero_lt_one.trans_le hd)
  obtain ⟨A,hA,h⟩ := kernel_price h₀ h₁ n
  refine continuous_iff_continuousAt.mpr fun y => Metric.continuousAt_iff'.mpr ?_
  intro ε hε
  have hc : Continuous fun z => iteratedFDeriv ℝ n (potential α d (F y)) (p z) :=
    ((PreparedYoung.potential_smooth α hd (hi y)).continuous_iteratedFDeriv
      (by simp)).comp hp
  filter_upwards [PreparedYoung.source_joint ha (hu.continuousAt (x:=y))
    (ht.continuousAt (x:=y)) (div_pos (half_pos hε) hA),
    Metric.continuousAt_iff'.mp (hc.continuousAt (x:=y)) _ (half_pos hε)]
    with z hz hdist
  refine (dist_triangle _ (iteratedFDeriv ℝ n (potential α d (F y)) (p z)) _).trans_lt
    ((add_lt_add ?_ hdist).trans_eq (add_halves ε))
  rw [dist_eq_norm]
  exact ((PreparedYoung.blend_derivative_sub (hi z) (hi y) n h₀ h₁ h).uniform (p z)).trans_lt
    ((lt_div_iff₀' hA).mp hz)

variable {L : Y → ℝ} {φ : Y → Field}

/-- A fixed horizontal translate works in a neighborhood of each
sample. This covers parameters where the canonical representative
jumps from one side of the cell to the other. -/
theorem repeated_joint (hL : Continuous L) (hl : ∀ y, 0 < L y)
    (hw : ∀ y, R < G.period/L y/2)
    (hs : ∀ y, ∀ x : Point, R ≤ |x.1| → φ y x = 0)
    (hp : Continuous p) (n : ℕ)
    (hc : ∀ r : Y → Point, Continuous r →
      Continuous (fun y => iteratedFDeriv ℝ n (φ y) (r y))) :
    Continuous fun y => iteratedFDeriv ℝ n (repeated G (L y) (φ y)) (p y) := by
  have hP : Continuous (fun z => G.period/L z) :=
    continuous_const.div hL (fun z => (hl z).ne')
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have he := div_pos G.period_pos (hl y)
  obtain ⟨j,hj⟩ := center_translates he (p y).1
  have ht : Continuous fun z => j • (G.period/L z) := by
    simp only [zsmul_eq_mul]
    exact continuous_const.mul hP
  have h₀ : Continuous fun z => |(p z).1 - j • (G.period/L z)| - (G.period/L z - R) :=
    (hp.fst.sub ht).abs.sub (hP.sub continuous_const)
  have h₁ : |(p y).1 - j • (G.period/L y)| - (G.period/L y - R) < 0 := by
    rw [hj]
    linarith only [hw y,abs_center he (p y).1]
  have h₂ := hc _ (hp.sub (ht.prodMk (continuous_const (y:=(0:ℝ)))))
  apply (h₂.continuousAt (x:=y)).congr_of_eventuallyEq
  filter_upwards [h₀.continuousAt.eventually (gt_mem_nhds h₁)] with z hz
  have heq := repeated_local (z:=p z) (hl z) (hw z) (hs z) j (sub_neg.mp hz)
  rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_comp_sub]
  rfl

theorem potential_repeated_joint (ha : TrialYoung.UniformL1 T a)
    (hd : 1 ≤ d) (α : ℝ) (hu : Continuous u) (ht : Continuous t)
    (hL : Continuous L) (hl : ∀ y, 0 < L y)
    (hw : ∀ y, R < G.period/L y/2)
    (hs : ∀ y, ∀ x : Point, R ≤ |x.1| → potential α d (a (u y) (t y)) x = 0)
    (hp : Continuous p) (n : ℕ) :
    Continuous fun y => iteratedFDeriv ℝ n
      (repeated G (L y) (potential α d (a (u y) (t y)))) (p y) :=
  repeated_joint hL hl hw hs hp n (fun _ hr => potential_joint ha hd α hu ht hr n)

open Scales FrameChain
open TrialUpdate (Trials)

/-- Simultaneous continuity in space, time and the trial parameter, at
all derivative orders. Y can include both a moving chart and a point. -/
theorem repeated_trial_joint {lo c C : ℝ} (ha : 1 < α) (hu : α < 2) (hc : 0 < c)
    (hC : 1 ≤ C) (hl : 0 < lo) (Cₘ A : ℝ) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ δ : ℝ, 0 < δ →
    ∀ (Ω : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials Ω α b δ c C → Stage b), FrameChain.Family y →
    ∀ s : ℝ, (∀ z, (y z).admissible c C s i) →
      let l := Scales.L b i
      let G := packetGrid C l
      let f := fun z => TrialYoung.movingData ha hu.le B n i z (y z)
      ∀ {Y : Type*} [TopologicalSpace Y]
        (u : Y → Trials Ω α b δ c C) (t : Y → Icc 0 (Scales.T b))
        (L : Y → ℝ) (p : Y → Point), Continuous u → Continuous t → Continuous L →
        (∀ w, L w ∈ Icc lo (q l ^ A)) → Continuous p → ∀ j : ℕ,
        Continuous fun w => iteratedFDeriv ℝ j
          (repeated G (L w) (potential α (radius α 20 l) (f (u w) (t w)))) (p w) := by
  filter_upwards [PreparedYoung.trial_source ha hu hc hC hl Cₘ A m,
    eventually_all_L (seam_room ha hu (zero_le_one.trans hC) A)] with b hs hp
  intro δ hδ Ω B n i y hy s had l G f Y _ u t L p h₁ h₂ h₃ h₄ h₅ j
  obtain ⟨hr,hf⟩ := hs δ hδ Ω B n i y hy s had
  have hk : ∀ w, 0 < L w := fun w => hl.trans_le (h₄ w).1
  have hw : ∀ w, radius α 25 l < G.period/L w/2 := by
    intro w
    have he : 4 * radius α 25 l < G.period/L w := hp i _ (hk w) (h₄ w).2
    linarith only [he,PacketBudget.radius_pos α 25 l]
  exact potential_repeated_joint hf.1 (le_trans (by norm_num) hr.2.1) α h₁ h₂ h₃ hk hw
    (fun w x hx => ((hf.accurate ha hu hr (u w) (t w).property).2.2.2.2.1 x hx).1) h₅ j

/-- Joint continuity on the whole physical interval, including when
the terminal frequency is varied at the same time as the trial, the
physical time and the evaluation point. -/
theorem trial_cell_joint {lo hi c C τ : ℝ} (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo ≤ hi) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials W α b first c C → Stage b), FrameChain.Family y →
    (∀ z, (y z).admissible c C τ i) →
      let l := Scales.L b i
      let G := packetGrid C l
      let a := fun z => TrialYoung.movingData ha hu.le B n i z (y z)
      ∀ {Y : Type*} [TopologicalSpace Y]
        (u : Y → Trials W α b first c C) (t : Y → Icc 0 (Scales.T b))
        (f : Y → Icc lo hi) (p : Y → Point),
        Continuous u → Continuous t → Continuous f → Continuous p → ∀ j : ℕ,
        Continuous fun w => iteratedFDeriv ℝ j
          (repeated G (TimeChange.freq (f w) (Scales.T b) (y (u w)).F.g (t w))
            (potential α (radius α 20 l) (a (u w) (t w)))) (p w) := by
  filter_upwards [trial_cell ha hu hc hC ht ht' hlo hhi,
    PreparedYoung.trial_preparation ha hu hc hC ht ht' hlo hhi 1 0]
    with b he hs first hf W B n i y hy had l G a Y _ u t f p h₁ h₂ h₃ h₄ j
  let k := fun w => TimeChange.freq (f w) (Scales.T b) (y (u w)).F.g (t w)
  have hk : Continuous k := by
    have hn : Continuous fun w => (y (u w)).F.g (t w) := hy.frame.g.comp (h₁.prodMk h₂)
    exact ((continuous_subtypeVal.comp h₃).mul ((hy.final.comp h₁).pow 2)).div
      (hn.pow 2) (fun w => pow_ne_zero _ ((y (u w)).F.positive _ (t w).property).ne')
  have hcell (w : Y) : PhysicalCell G (k w) α l (a (u w) (t w)) :=
    he first hf W B n i y hy had _ (f w).property (u w) _ (t w).property
  obtain ⟨hr,hθ,_⟩ := hs first hf W B n i y hy had
  exact potential_repeated_joint hθ.1 (le_trans (by norm_num) hr.2.1) α h₁ h₂ hk
    (fun w => (hcell w).positive) (fun w => (hcell w).half)
    (fun w x hx => ((hcell w).accurate.2.2.2.2.1 x hx).1) h₄ j

end Late
end GsqgSingular.YoungStrip

