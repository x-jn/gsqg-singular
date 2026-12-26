/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffInitial
public import GsqgSingular.OffGeometryRows
public import GsqgSingular.OffMaskRows
public import GsqgSingular.OffPropagate

@[expose] public section

/-! # The fixed groups of layers have bounded derivatives at every order -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.OffCenter

open MeasureTheory Metric SmoothLimit SmoothStability
open Scales LayerScale FrameChain TrialUpdate
open FiniteHistory (datum strip caps physical)
open StripLimit (Expansion InitialJets)
open scoped ContDiff ENNReal Topology
variable {α b first c C c' C' S r t : ℝ} {W : ℕ → Schauder.Window}
  {q : StripLimit.Profile} {g : LayerScale.Rows} {a : StripLimit.Amplitude}
  {θ : ℕ → Path} {u : ℕ → Velocity}
  {f : ℕ → Smooth} {i j k n m : ℕ}

set_option maxHeartbeats 2000000
set_option maxRecDepth 7500

variable {z : ℕ → Trials W α b first c C}

def PrefixBounds (α S : ℝ) (a : StripLimit.Amplitude) (q : StripLimit.Profile)
    (θ : ℕ → Path) : Prop :=
  (∃ M ≥ 0, ∀ i n, i ≤ n → ∀ t ∈ Icc 0 S, ∀ x, |rest a q i θ n t x| ≤ M) ∧
  ∀ i,
    (∀ m, JetBound (Ici i) (Icc 0 S) (front a q i) m) ∧
    (∀ m, VectorBound (Ici i) (Icc 0 S)
      (fun n t => Synthesis.velocity α (front a q i n t)) m)

theorem Recovered.prefix_bounds (h : Recovered z q u g) (ha : 1 < α) (hu : α < 2)
    (hb : 40 ≤ b) (hf : 0 < first) (hc : 0 < c') (hC : 0 < C')
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c' C' n (g n))
    (hj : ScaledJets b first g q (Icc 0 (T b)) 4)
    (hq : ∀ n j, j ≤ n → ∀ t ∈ Icc 0 (T b), ∀ x, |q n j t x| ≤ 1) :
    PrefixBounds α (T b) (amplitudes α b first g) q θ := by
  have hb' : 0 < b := by linarith
  obtain ⟨A,hA,hA'⟩ := amplitude_series (zero_lt_one.trans ha) hb' hc hf hg
  have hrest := remainder_bound he hA hA' hq
  have hsep := h.separation hf hb hg
  have hj₀ := h.initial ha hb' hf hc hC hg
  refine ⟨hrest,?_⟩
  obtain ⟨M,hM,hM'⟩ := hrest
  intro i
  obtain ⟨V,hV,hB⟩ := advected_front ha hu hs he hsep i (h.carried _ i) hM (hM' i)
  exact propagate ha hu.le hV (initial_front he (T_pos b) hj₀ i)
    (finite_bound he i (Subset.refl _) hA' (fixed_jets hf hg hj)) hB

end GsqgSingular.OffCenter
