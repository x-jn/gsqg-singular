/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowAllPaths
public import GsqgSingular.OldFlowIntrinsic
public import GsqgSingular.OldFlowRows

@[expose] public section

/-!
# The two path estimates in the physical frame

The entrance time is fixed by the previous row, and the same entrance
applies to both vector fields and to all trajectories. For a fixed
power of the later horizontal reach, the threshold on the base scale is
independent of the history, trial, observation time, row and path.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter MeasureTheory Real MovingFrame Scales FrameChain LayerScale FiniteHistory
open TrialUpdate (Trials Entry phased agrees)
open SmoothStability (Smooth)
open Causal.Observed (matrix first_width speed speed_regular)
open BareTangent (previousStage previousWidth)
open OldField (rowVelocity)
set_option maxRecDepth 4096

variable {α b c C τ c₀ m e κ D A first B S K P : ℝ} {φ : ℝ → ℝ} {d : WaveBounds}
    {ha : 1 < α} {hu : α < 2} {i n j p : ℕ} {Ω : ℕ → Schauder.Window}
    {z : Trials Ω α b first c C} {y : ℕ → Stage b} {f : ℕ → ℝ}

def rowEntry (α c₀ : ℝ) (y : ℕ → Stage b) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => lateEntry α c₀ (f (i+1)) i (y i)

def Controlled (ha : 1 < α) (hu : α < 2) (B S c₀ m : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (f : ℕ → ℝ) (i : ℕ) : Prop :=
  let U := rowVelocity ha hu B n z y i
  let V := speed ha hu.le B (T_pos b) n z i
  let F := (previousStage y i).F
  let k := (y i).F.δ (w b i)
  let v := previousWidth b first i
  let l := L b i
  let a := rowEntry α c₀ y f i
  TorusSupports F v l a S V k (allowance l) ∧
  TorusSupports F v l a S U k (allowance l/2) ∧
  CommonGrowth (samples U V (domain first m y i)) (y i).F.g 0 S (Q b (i+1)^5) ∧
  ∀ A : ℝ → Mat, AEStronglyMeasurable A (volume.restrict (Icc 0 S)) →
    Selected (samples U V (domain first m y i)) 0 S A →
    ∃ Φ, Fundamental A 0 S Φ ∧ ∀ u ∈ Icc 0 S, ∀ v ∈ Icc u S,
      opE (Φ u v) = opE (Φ v u) ∧ opE (Φ u v) ≤ Q b (i+1)^5 * ((y i).F.g v / (y i).F.g u)

section

variable {X E : Type*} [TopologicalSpace X] {o : ℕ → Output X E b}
  {init : (X → Wave) → E → Prop}
  {step : ℕ → (X → Stage b) → (X → Wave) → E → Prop}

theorem PathBounds.scheduled (h : PathBounds d α b c C τ c₀ K P)
    (hc : C ≤ K) (hk : 8 ≤ K) (hs : S ∈ Icc 0 (T b)) (hf : L b 0 ^ (-P) ≤ first)
    (ho : chain init step d α c C τ c₀ n o) (x : X) (hj : j ≤ n+1)
    (hl : MeasuredRows ha hu B S c₀ K n j z (fun i => (o i).y x)
      (fun i => ((o i).wave x).f) p) (hi : i < j) :
    let y := fun i => (o i).y x
    let f := fun i => ((o i).wave x).f
    Confines ha hu B S n z y i (previousStage y i).F (previousWidth b first i)
      (rowEntry α c₀ y f i) := by
  cases i with
  | zero =>
    exact (hl.1 hi).supports (h.1.seed ho x) (h.2.2 0).1 (h.2.2 0).2.1 hc hk hs
      ((rpow_pos_of_pos (L_pos _ _) _).trans_le hf) (h.2.1 _ hf)
  | succ i =>
    have hi' : i+1 ≤ n := by omega
    exact (hl.2 i hi).1.supports (h.1.next ho x hi') (h.2.2 (i+1)).1 (h.2.2 (i+1)).2.1
      hc hk hs (w_pos _ _) (h.2.2 i).2.2

end

set_option maxHeartbeats 1600000 in
theorem uniform_paths (ha : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (hm : 1 ≤ m) (he : 0 < e) (he' : e ≤ 1/10) (hp : Band.Bump e φ)
    (hκ : 0 < κ) (hD : 0 ≤ D) (hA : 0 ≤ A) (P R : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {Ω : ℕ → Schauder.Window} {first B S J : ℝ} {n j : ℕ}
      {z : Trials Ω α b first c C} {W : ℕ → Path}
      {s : Trials Ω α b first c C → Wave → Smooth → Prop}
      {r : ℕ → Trials Ω α b first c C → Stage b → Wave → Smooth → Prop}
      (o : ℕ → Entry (Trials Ω α b first c C) b),
      0 < first → first ≤ 1 → L b 0 ^ (-P) ≤ first^α →
      laws d α b c C τ c₀ → phased Ω s r d α c C τ c₀ n o → agrees n o z →
      S ≤ T b → physical ha hu n B z S → j ≤ n+1 →
      let y := fun i => (o i).y z
      let f := fun i => ((o i).wave z).f
      RecoveryEnergy.Plateaus ha hu B S n z y → RecoveryEnergy.Bounds ha hu B S J m n z y W →
      (∀ i < j, EqOn (y i).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S)) →
      Graphs ha hu B S e D A κ c₀ φ n j z y f W →
      ∀ i < j, Controlled ha hu B S c₀ R n z y f i := by
  obtain ⟨p,hp'⟩ := exists_nat_gt R
  have hR : R ≤ (p:ℝ)+1 := by linarith only [hp']
  obtain ⟨K,hk,hk',hcK,hrows⟩ := measured_rows ha hu hd hc hC hτ hτ' h₀ h₀'
    hm he he' hp hκ hD hA P p
  have hα := zero_lt_one.trans ha
  filter_upwards [hrows,launch_cylinder ha hu hd hc hC hτ hτ' h₀ h₀' he he' hp hκ hD P,
    eventually_exterior ha hu,TrialWidths.eventually_tail hα hc C P,
    eventually_path_bounds hd hc hC hα hu hτ hτ' h₀ h₀' (hC.trans hcK) hk' P]
    with b h hseed hext htail hpath
  intro Ω first B S J n j z W s r o hf hf' hfloor hl ho hz hS hphys hj y f
    hflat hbounds hM hgraphs i hi
  have hmeas := h o hf hf' hfloor hl ho hz hS hphys hj hflat hbounds hM hgraphs
  have hfirst : 0 < j → FirstComparison ha hu B S n z y :=
    fun hj' => hseed o hf hf' hfloor hl ho hz hS hphys (hM 0 hj') (hgraphs.1 hj')
  have hg : LayerScale.Growth b c (budget d c₀ C) n (lengths y) := chain.growth_at hl ho z
  have heq : ∀ i ≤ n, Schauder.amplitude z i = amplitude α b first (lengths y) i :=
    fun i hi => (hz i hi).2
  have ht := htail first hfloor Ω z n
  have hs : S ∈ Icc 0 (T b) := ⟨hphys.2.positive.le,hS⟩
  have hi' : i ≤ n := by omega
  have hV := hpath.scheduled hcK hk hs (first_width ha hf hf' hfloor) ho z hj hmeas hi
  have hU := hext hS hf hg ht heq hi' hV
  have hr := BareTangent.wind_regular ha hu B n z y hi' hphys.2.positive hS
  exact ⟨Supports.on_torus hV (speed_regular hphys hS i).periodic,hU.on_torus hr.periodic,
    hmeas.common hfirst hS hi hR,fun _ hA hsel =>
      hmeas.selection hfirst hphys hS hf hg ht heq hj hi hR hA hsel⟩

end GsqgSingular.OldFlow
end
