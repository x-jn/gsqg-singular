/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowLadder
public import GsqgSingular.OldFlowTail
public import GsqgSingular.CausalObservedWind

@[expose] public section

/-!
# Physical comparison at a concrete trial

The matrices, frames, times and velocities in this section are fixed by
the same trial. The two local estimates concern derivatives at physical
points and the normalized velocity on a fixed rectangle.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain FiniteHistory LayerScale
open TrialUpdate (Trials)
open Causal.Observed (speed speed_zero speed_solenoidal)
set_option maxRecDepth 4096

variable {α b first B S c C τ c₀ K a v f : ℝ} {hα : 1 < α} {hu : α < 2}
    {n i : ℕ} {W : ℕ → Schauder.Window} {z : Trials W α b first c C}
    {M : ℝ → Mat} {F : Frame (T b) M} {s ν : ℝ → ℝ}
    {y : ℕ → Stage b} {d : WaveBounds}

def lateEntry (α c₀ f : ℝ) (i : ℕ) (p : Stage b) :=
  StretchClock.entry 0 (T b) (FirstScale.duration c₀ f (L b (i+1))) (p.speed α i)

section Output
variable {X E : Type*} [TopologicalSpace X] {o : ℕ → Output X E b}
  {init : (X → Wave) → E → Prop}
  {step : ℕ → (X → Stage b) → (X → Wave) → E → Prop}

theorem ChainBounds.seed (h : ChainBounds d α b c C τ c₀ K)
    (hc : chain init step d α c C τ c₀ n o) (x : X) :
    FrameBounds (FirstStretch.trivialFrame (T b)) ((o 0).y x).F 0 (L b 0) (Q b 0)
      C ((o 0).wave x).f K (fun r => r-T b) (fun _ => 1) := by
  obtain ⟨G,hG⟩ := hc.1.2.2.2
  rw [hG]
  exact h.1 _ (hc.1.2.2.1 x) (G x)

theorem ChainBounds.next (h : ChainBounds d α b c C τ c₀ K)
    (hc : chain init step d α c C τ c₀ n o) (x : X) (hi : i+1 ≤ n) :
    let p := (o i).y x
    let f := ((o (i+1)).wave x).f
    FrameBounds p.F ((o (i+1)).y x).F (lateEntry α c₀ f i p)
      (L b (i+1)) (Q b (i+1)) C f K (TimeChange.clock (T b) (p.speed α i))
        (p.speed α i) := by
  obtain ⟨_,_,hw,G,hG⟩ := hc.2.2.1 i hi
  rw [hG]
  exact h.2 i _ ((hc.2.1 i (Nat.le_of_succ_le hi)).2 x) _ (hw x) (G x)

end Output

def Local (hα : 1 < α) (hu : α < 2) (B S K : ℝ) (n : ℕ)
    (z : Trials W α b first c C) (i : ℕ)
    (F : Frame (T b) M) (v a f : ℝ) (s ν : ℝ → ℝ) : Prop :=
  let U := speed hα hu.le B (T_pos b) n z i
  (∀ r ∈ Ioo 0 (min a S), ∀ x ∈ centre F v r, EarlyDerivative F U v r K (Q b i) x) ∧
    ∃ u, LateVelocity F U v a S (L b i) K f s ν u

theorem Local.confines (h : Local hα hu B S K n z i F v a f s ν)
    (hF : FrameBounds F (y i).F a (L b i) (Q b i) C f K s ν)
    (hr : Range K (L b i) (Q b i) (Q b (i+1)) (T b))
    (hm : Margins K C (L b i) (Q b i))
    (hc : C ≤ K) (hk : 8 ≤ K) (hs : S ∈ Icc 0 (T b)) (hv : 0 < v)
    (hsep : 2*w b i/v ≤ separation (L b i)) :
    Confines hα hu B S n z y i F v a := by
  obtain ⟨he,u,hl⟩ := h
  have hsub : Ioo 0 (min a S) ⊆ Icc 0 (T b) :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ((min_le_right _ _).trans hs.2))
  exact supports hF hr hm hc hk hs hv (w_pos _ _) hsep
    (fun _ ht => speed_zero hα hu B (T_pos b) n z i (hsub ht))
    (fun _ ht => ((speed_solenoidal hα hu B (T_pos b) n z i
      (hsub ht)).smooth.continuous_fderiv (by simp)).continuousOn) he hl

def Locals (hα : 1 < α) (hu : α < 2) (B S c₀ K : ℝ) (n : ℕ)
    (z : Trials W α b first c C) (y : ℕ → Stage b) (f : ℕ → ℝ) : Prop :=
  (0 < n → Local hα hu B S K n z 0 (FirstStretch.trivialFrame (T b))
    first 0 (f 0) (fun r => r-T b) (fun _ => 1)) ∧
  ∀ i, i+1 < n → Local hα hu B S K n z (i+1) (y i).F
    (w b i) (lateEntry α c₀ (f (i+1)) i (y i)) (f (i+1))
      (TimeChange.clock (T b) ((y i).speed α i)) ((y i).speed α i)

def PathBounds (d : WaveBounds) (α b c C τ c₀ K P : ℝ) : Prop :=
  ChainBounds d α b c C τ c₀ K ∧
  (∀ v, L b 0 ^ (-P) ≤ v → 2*w b 0/v ≤ separation (L b 0)) ∧
  ∀ i, Range K (L b i) (Q b i) (Q b (i+1)) (T b) ∧
    Margins K C (L b i) (Q b i) ∧ 2*w b (i+1)/w b i ≤ separation (L b (i+1))

theorem eventually_path_bounds (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hα : 0 < α) (hα' : α < 2) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1) (hk : 1 ≤ K) (hk' : 1 ≤ K*d.lo) (P : ℝ) :
    ∀ᶠ b : ℝ in atTop, PathBounds d α b c C τ c₀ K P := by
  filter_upwards [eventually_chain_bounds hd hc hC hα hα' hτ hτ' h₀ h₀' hk hk',
    eventually_first_separation P,eventually_range K,eventually_margins K C,
    eventually_separation] with b h h₁ hr hm hs
  exact ⟨h,h₁,fun i => ⟨hr i,hm i,hs i⟩⟩

variable {P : ℝ} {X E : Type*} [TopologicalSpace X] {o : ℕ → Output X E b}
  {init : (X → Wave) → E → Prop}
  {step : ℕ → (X → Stage b) → (X → Wave) → E → Prop}

theorem PathBounds.comparisons (h : PathBounds d α b c C τ c₀ K P)
    (hc : C ≤ K) (hk : 8 ≤ K) (hs : S ∈ Icc 0 (T b)) (hf : L b 0 ^ (-P) ≤ first)
    (ho : chain init step d α c C τ c₀ n o) (x : X)
    (hl : Locals hα hu B S c₀ K n z (fun i => (o i).y x) (fun i => ((o i).wave x).f)) :
    Comparisons hα hu B S n z (fun i => (o i).y x) := by
  constructor
  · intro hn
    exact (hl.1 hn).confines (h.1.seed ho x) (h.2.2 0).1 (h.2.2 0).2.1 hc hk hs
      ((rpow_pos_of_pos (L_pos _ _) _).trans_le hf) (h.2.1 _ hf)
  · intro i hi
    exact ⟨_,(hl.2 i hi).confines (h.1.next ho x hi.le) (h.2.2 (i+1)).1 (h.2.2 (i+1)).2.1
      hc hk hs (w_pos _ _) (h.2.2 i).2.2⟩

end GsqgSingular.OldFlow
end
