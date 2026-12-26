/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueBudget
public import GsqgSingular.CausalObservedBudget

@[expose] public section

/-!
# The actual comparison object

A single plane correction V is read on several closed pieces. Its
value is the same on the two traces at every joint. Each piece uses
its own one-sided derivative. The residual is defined by the physical
equation with the outer field and the current and younger compact
velocities.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology Real
namespace GsqgSingular.BareGlue
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate RecoveryEnergy
open GlobalEnergy (shifted SupBound FinReg)
open UniformDecay (time)
open EarlyProfile (Spatial)

variable {α b c C first B S m K : ℝ} {i n N : ℕ} {Ω : ℕ → Window}
  {hα : 1 < α} {hu : α < 2} {z : Trials Ω α b first c C} {y : ℕ → Stage b}
  {τ ℓ : ℕ → ℝ} {P V W Wb : Path}

def frameRadius (α b : ℝ) (i : ℕ) : ℝ := StripTimes.width α (L b i)

def division (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (i N : ℕ)
    (τ ℓ : ℕ → ℝ) (P V : Path) : Division where
  N := N
  τ := τ
  ℓ := ℓ
  G l := slab (y i).F (w b i) (τ l) P (shifted (τ l) V)
  r l t :=
    let G := slab (y i).F (w b i) (τ l) P (shifted (τ l) V)
    let s := t + τ l
    let d := lengthAt α first y i s
    let Y := PV.Convolution.squareVelocity α d (turn y (i+1) s)
      (TrialYoung.younger hα hu.le B n z (i+1) s)
    actual α d (Schauder.amplitude z (i+1)) (TrialUpdate.axis y (i+1) s)
      (outerVelocity hα hu B n z y i s) Y (G t) (time (ℓ l) G t)
  U := region α first y

theorem division_G (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (i N : ℕ)
    (τ ℓ : ℕ → ℝ) (P V : Path) (l : ℕ) (t : ℝ) :
    (division hα hu B n z y i N τ ℓ P V).G l t =
      paste (span y first (t+τ l) (i+1)) (TrialUpdate.axis y (i+1) (t+τ l))
        (P (t+τ l)) (V (t+τ l)) := rfl

theorem division_trace (htime : Divided N S τ ℓ) :
    ∀ l < N+1, (division hα hu B n z y i N τ ℓ P V).G (l+1) 0 =
      (division hα hu B n z y i N τ ℓ P V).G l (ℓ l) := by
  intro l hl
  rw [division_G,division_G,zero_add,htime.2.2.1 l hl]

theorem division_initial (htime : Divided N S τ ℓ) :
    (division hα hu B n z y i N τ ℓ P V).G 0 0 = paste (w b i) (1,0) (P 0) (V 0) := by
  rw [division_G,htime.1,zero_add]
  change paste ((y i).F.δ (w b i) 0) ((y i).F.e 0) (P 0) (V 0) = _
  rw [MovingFrame.Frame.δ,(y i).F.g_zero,div_one,(y i).F.e_zero]

theorem division_gluedEquation :
    (division hα hu B n z y i N τ ℓ P V).gluedEquation hα hu B n z y i := by
  intro l _ t _ x
  rfl

theorem division_equation (hp : physical hα hu n B z S) (hs : S ≤ T b)
    (hf : 0 < first) (hi : i+1 ≤ n) (htime : Divided N S τ ℓ) :
    (division hα hu B n z y i N τ ℓ P V).equation hα hu B n z y i :=
  division_gluedEquation.equation hp hs hf hi htime

/-- Physical regularity of a translated piece, with the original
clock's endpoint allowed in every hypothesis. -/
theorem division_track (htime : Divided N S τ ℓ) (hs : S ≤ T b)
    (hM : ContinuousOn (y i).M (Icc 0 S)) (hP : Track S 6 P (time S P))
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (V s))
    (hR : ∀ s ∈ Icc 0 S, 2*span y first s (i+1)*frameRadius α b i < 1)
    {l : ℕ} (hl : l < N+1)
    (hv : Track (ℓ l) 6 (shifted (τ l) V) (time (ℓ l) (shifted (τ l) V))) :
    Track (ℓ l) 6 ((division hα hu B n z y i N τ ℓ P V).G l)
      (slabRate (y i).F (w b i) (τ l) (time S P)
        (shifted (τ l) V) (time (ℓ l) (shifted (τ l) V))) := by
  have ht := htime.2.2.2 l hl
  have h₀ : 0 < S := (add_pos_of_pos_of_nonneg ht.1 ht.2.1).trans_le ht.2.2
  let F := (y i).F
  let G : MovingFrame.Frame S (y i).M :=
    ⟨F.g,F.e,F.g_zero,F.e_zero,fun s ht => F.positive s (Icc_subset_Icc_right hs ht),
      fun s ht => F.unit s (Icc_subset_Icc_right hs ht),
      fun s ht => F.trace s (Icc_subset_Icc_right hs ht),
      fun s ht => (F.dg s (Icc_subset_Icc_right hs ht)).mono (Icc_subset_Icc_right hs),
      fun s ht => (F.de s (Icc_subset_Icc_right hs ht)).mono (Icc_subset_Icc_right hs)⟩
  exact slab_track G hM h₀ (w_pos b i) ht.1 ht.2.1 le_rfl ht.2.2 hP hv
    (fun s hs => hconf _ (htime.mem hl hs)) (fun s hs => hR _ (htime.mem hl hs))

theorem division_regular (htime : Divided N S τ ℓ) (hs : S ≤ T b)
    (hM : ContinuousOn (y i).M (Icc 0 S)) (hP : Track S 6 P (time S P))
    (hPπ : ∀ s ∈ Icc 0 S, Periodic (P s))
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (V s))
    (hR : ∀ s ∈ Icc 0 S, 2*span y first s (i+1)*frameRadius α b i < 1)
    (hv : ∀ l < N+1, Track (ℓ l) 6 (shifted (τ l) V) (time (ℓ l) (shifted (τ l) V)))
    (hU : Spatial S 6 (outerVelocity hα hu B n z y i))
    (hUπ : ∀ s ∈ Icc 0 S, Periodic (outerVelocity hα hu B n z y i s))
    (hθ : Spatial S 7 (TrialYoung.younger hα hu.le B n z (i+1))) :
    (division hα hu B n z y i N τ ℓ P V).regular S := by
  let A := division hα hu B n z y i N τ ℓ P V
  have hG (l : ℕ) (hl : l < N+1) : Track (ℓ l) 6 (A.G l) (time (ℓ l) (A.G l)) :=
    (division_track htime hs hM hP hconf hR hl (hv l hl)).with_time (htime.2.2.2 l hl).1
  have hπ (l : ℕ) (hl : l < N+1) (s : ℝ) (ht : s ∈ Icc 0 (ℓ l)) :
      Periodic (A.G l s) := paste_periodic _ _ (hPπ _ (htime.mem hl ht)) _
  have hr (l : ℕ) (hl : l<N+1) :
      (∀ t∈Icc 0 (ℓ l), FinReg 6 (A.r l t)) ∧
      ∀ v:GlobalEnergy.Word, v.length ≤ 6 →
      ContinuousOn (Function.uncurry (GlobalEnergy.FiniteTime.trajectory v (A.r l)))
        (Icc 0 (ℓ l) ×ˢ cell) := by
    have h := htime.2.2.2 l hl
    have ht := h.2.2.trans hs
    have hy := square_spatial (y i).F hα hu (Causal.Observed.cutoff_pos α b i) (w_pos b i)
      h.2.1 ht (n := 6) (spatial_slide hθ h.2.1 h.2.2)
    exact actual_regular (y i).F hα hu (Causal.Observed.cutoff_pos α b i) (w_pos b i)
      h.2.1 ht h.1 (hG l hl) (spatial_slide hU h.2.1 h.2.2) hy (Schauder.amplitude z (i+1))
      (fun s hs' => ⟨hπ l hl s hs',hUπ _ (htime.mem hl hs'),square_periodic
        (younger_periodic hα hu.le B n z (i+1) (Icc_subset_Icc_right hs (htime.mem hl hs'))) _ _ _⟩)
  exact ⟨htime,fun l hl => (hG l hl).classical (htime.2.2.2 l hl).1 (hπ l hl), division_trace htime,
    fun l hl => (hr l hl).1,fun l hl => (hr l hl).2⟩



theorem division_glue (htime : Divided N S τ ℓ) (hs : S ≤ T b)
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (W s - Wb s))
    (hR : ∀ s ∈ Icc 0 S, 2*span y first s (i+1)*frameRadius α b i < 1)
    (herror : ∀ s ∈ Icc 0 S,
      JetBound (2*frameRadius α b i) 4 ((P s ∘ (y i).F.A (w b i) s) - Wb s)
        (Real.exp (-100 * Q b (i+1)^m))) :
    (division hα hu B n z y i N τ ℓ P (W-Wb)).glue α first m y i W := by
  intro l hl t ht s δ O v hv x hx
  have ht' : s ∈ Icc 0 S := htime.mem hl ht
  have hS := Icc_subset_Icc_right hs ht'
  have he := (y i).F.unit _ hS
  have hδ := (y i).F.δ_pos (w_pos b i) hS
  have hD : 2*δ*(2*frameRadius α b i) ≤ π := by
    have hk : 2*δ*frameRadius α b i < 1 := hR s ht'
    linarith [Real.pi_gt_three]
  exact le_trans (le_of_eq (congrArg (|·|) (paste_error_jet
    (hconf s ht') hδ he (hR s ht') hD hx (P s) v))) (herror s ht' v hv x (norm_box hx))

theorem division_residual_eq (htime : Divided N S τ ℓ) (hs : S ≤ T b)
    (hM : ContinuousOn (y i).M (Icc 0 S)) (hP : Track S 6 P (time S P))
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (V s))
    (hR : ∀ s ∈ Icc 0 S, 2*span y first s (i+1)*frameRadius α b i < 1)
    {l : ℕ} (hl : l < N+1)
    (hv : Track (ℓ l) 6 (shifted (τ l) V) (time (ℓ l) (shifted (τ l) V)))
    {t : ℝ} (ht : t ∈ Icc 0 (ℓ l)) :
    (division hα hu B n z y i N τ ℓ P V).r l t =
      joinResidual (y i).F α (Causal.Observed.cutoff α b i) (w b i) (t+τ l)
        (Schauder.amplitude z (i+1)) (outerVelocity hα hu B n z y i (t+τ l))
        (TrialYoung.younger hα hu.le B n z (i+1) (t+τ l)) (P (t+τ l))
        (time S P (t+τ l)) (V (t+τ l)) (time (ℓ l) (shifted (τ l) V) t) := by
  have hr := (division_track (hα := hα) (hu := hu) (B := B) (z := z) (n := n)
    htime hs hM hP hconf hR hl hv).actual (htime.2.2.2 l hl).1 ht
  exact congrArg (actual α _ _ _ _ _ _) hr

end GsqgSingular.BareGlue
