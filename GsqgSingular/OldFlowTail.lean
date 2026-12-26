/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowHistory
public import GsqgSingular.OldFlowCell
public import GsqgSingular.RecoveryEnergyNesting

@[expose] public section

/-!
# Strict nesting on a closed physical prefix

No estimates on a fictitious strip beyond the truncation are used.
The final younger sum has empty closed support by definition.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain FiniteHistory LayerScale
open TrialUpdate (Trials)
set_option maxRecDepth 4096

variable {α b first B S c C K J D t : ℝ} {hα : 1 < α} {hu : α < 2}
    {n i : ℕ} {W : ℕ → Schauder.Window} {z : Trials W α b first c C}
    {y : ℕ → Stage b}

/-- Each comparison uses the immediately preceding physical frame. -/
def Comparisons (hα : 1 < α) (hu : α < 2) (B S : ℝ)
    (n : ℕ) (z : Trials W α b first c C) (y : ℕ → Stage b) : Prop :=
  (0 < n → Confines hα hu B S n z y 0 (FirstStretch.trivialFrame (T b)) first 0) ∧
  ∀ i, i+1 < n → ∃ a, Confines hα hu B S n z y (i+1) (y i).F (w b i) a

def Tight (hα : 1 < α) (hu : α < 2) (B S : ℝ)
    (n : ℕ) (z : Trials W α b first c C) (y : ℕ → Stage b) : Prop :=
  let Y := TrialYoung.younger hα hu.le B n z
  (∀ t ∈ Icc 0 S, ∀ x ∈ cell, x ∈ tsupport (Y 0 t) → |x.2| < first/8) ∧
  ∀ t ∈ Icc 0 S, ∀ i, i+1 ≤ n → ∀ x ∈ cell, x ∈ tsupport (Y (i+1) t) →
    let Z := (y i).F.B (w b i) t x
    |Z.1| < Q b (i+1) ∧ |Z.2| < (L b (i+1)^30)⁻¹

def TailScales (α b D : ℝ) : Prop :=
  Antitone (initialRadius α b) ∧
    ∀ i, Range 0 (L b i) (Q b i) (Q b (i+1)) (T b) ∧
      Margins 0 0 (L b i) (Q b i) ∧
      T b * Q b (i+1)^(D+4) ≤ allowance (L b i)/2 ∧
      2*bareRadius α (L b i) (Q b (i+1)) ≤ allowance (L b i)/2

theorem eventually_tail_scales (ha : 0 ≤ α) (D : ℝ) :
    ∀ᶠ b : ℝ in atTop, TailScales α b D := by
  filter_upwards [eventually_nested ha,eventually_range 0,eventually_margins 0 0,
    eventually_force_budget (D+4),eventually_start_budget α] with b hn hr hm he hw
  exact ⟨hn,fun i => ⟨hr i,hm i,he i,hw i⟩⟩

theorem Comparisons.tight (h : Comparisons hα hu B S n z y)
    (hscale : TailScales α b D) (hp : physical hα hu n B z S) (hs : S ≤ T b)
    (hf : 0 < first) (hx : Starts n z) (hv : TailSpeed hα hu B S D n z y)
    (hc : ∀ i, i+1 < n → ∀ t ∈ Icc 0 S, TrialYoung.Inside b (y i) i t) :
    Tight hα hu B S n z y := by
  constructor
  · intro t ht x hx' hy
    obtain ⟨j,_,hj,_⟩ := younger_support (hu := hu) hy
    obtain ⟨hr,hm,he,hw⟩ := hscale.2 0
    obtain ⟨k,hk⟩ := (h.1 (Nat.zero_le j |>.trans_lt hj)).younger
      hp hs hx hscale.1 he hw hv ht hy
    exact hk.initial hx' hf hm hr
  · intro t ht i _ x hx' hy
    obtain ⟨j,hij,hj,_⟩ := younger_support (hu := hu) hy
    have hi := hij.trans_lt hj
    obtain ⟨a,ha⟩ := h.2 i hi
    obtain ⟨hr,hm,he,hw⟩ := hscale.2 (i+1)
    obtain ⟨k,hk⟩ := ha.younger hp hs hx hscale.1 he hw hv ht hy
    exact hk.central hx' (Icc_subset_Icc_right hs ht) (hc i hi t ht) hm hr

theorem Tight.initial (h : Tight hα hu B S n z y) (ht : t ∈ Icc 0 S) :
    ∀ x ∈ cell, TrialYoung.younger hα hu.le B n z 0 t x ≠ 0 →
      |x.2| ≤ 2*(1/16)*first := by
  intro x hx hn
  exact (h.1 t ht x hx (subset_closure hn)).le.trans_eq (by ring)

theorem Tight.trapped (h : Tight hα hu B S n z y) (ht : t ∈ Icc 0 S) (hi : i+1 ≤ n) :
    TrialYoung.Trapped hα hu.le B n z (y i) i t := by
  intro x hx hn
  obtain ⟨h₁,h₂⟩ := h.2 t ht i hi x hx (subset_closure hn)
  exact ⟨h₁.le,h₂.le⟩

theorem Tight.nested (h : Tight hα hu B S n z y) :
    RecoveryEnergy.Nested hα hu B S n z y :=
  ⟨fun t ht x hx hn => (h.1 t ht x hx (subset_closure hn)).le,
    fun _ ht _ hi => h.trapped ht hi⟩

end GsqgSingular.OldFlow
end
