/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyDeparture
public import GsqgSingular.RecoveryEnergyResult
public import GsqgSingular.RecoveryEnergy

@[expose] public section

/-!
# Physical recovery from packet motion

The vertical speed is charged only on the active time prefix. Full
interval bounds suffice for every shorter prefix. The support statement,
the glued equations and the strain matrices remain explicit inputs.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

open Geometry

theorem Geometry.Motion.restrict {α b first c C S S' : ℝ} {i : ℕ}
    {Ω : ℕ → Window} {z : Trials Ω α b first c C} {y : ℕ → Stage b} {W : Path}
    (h : Motion z y i W S') (hS : S ∈ Icc 0 S') : Motion z y i W S := by
  obtain ⟨hi,hr,v,hv,hv',ha⟩ := h
  refine ⟨hi,fun t ht => hr t (Icc_subset_Icc_right hS.2 ht),v,
    ⟨hv.sub le_rfl hS.1 hS.2,fun t ht => hv.nonneg t (Icc_subset_Icc_right hS.2 ht)⟩,
    (hv.part le_rfl hS.1 hS.2).trans hv',?_⟩
  filter_upwards [ha] with t ht htime
  exact ht (Ioo_subset_Ioo_right hS.2 htime)

theorem profiles_eventually {α : ℝ} (hα : 1 < α) (hu : α < 2) :
    ∃ K > 0, ∀ {c C C' P k m D : ℝ},
    0 < c → K ≤ k → 1 ≤ m → 0 ≤ D →
    ∀ᶠ b : ℝ in atTop, ∀ {first c' c'' C'' τ β : ℝ} {n : ℕ} {Ω : ℕ → Window}
      (B : ℝ) (z : Trials Ω α b first c C) (y : ℕ → Stage b) (W : ℕ → Path),
      0 < first → first ≤ 1 → L b 0 ^ (-P) ≤ first ^ α →
      0 ≤ β → β+5 ≤ m → β+3 ≤ D →
      Growth b c' C' n (lengths y) → Matched n z y → 4*C'' ≤ b →
      (∀ i < n, (y i).admissible c'' C'' τ i) →
      (∀ i, (0 : Point) ∈ (Ω i).plateau) →
      ModelContinuous α b n W → Initial β m n z W →
      (∀ x : Point, |x.2| < 11/20 * first → (Schauder.profile z 0).val x = 1) →
      (∀ i < n, Motion z y i (W i) (T b)) →
      Confined hα hu B n z y ⟨0,left_mem_Icc.mpr (T_pos b).le⟩ →
      (∀ S, ∀ hS : S ∈ Ioc 0 (T b), physical hα hu n B z S →
        Bounds hα hu B S D m n z y W → Plateaus hα hu B S n z y →
        Nested hα hu B S n z y →
        (∃ F p : Path, Seed hα hu B S β n z F p ∧
          ∀ x : Point, |x.2| < 11/20 * first → F S x = 1) ∧
        (∀ i < n, ∃ P', Comparison hα hu B S k m β n z y i (W i) P') ∧
        (∀ i < n, EqOn (y i).M (Causal.Observed.matrix hα hu.le B (T_pos b) n z i) (Icc 0 S)) ∧
        Confined hα hu B n z y ⟨S,hS.1.le,hS.2⟩) →
      Enlargement hα hu B k m β D n z y W ∧
      recovery hα hu b first D (1/2) 3 n B z (lengths y) ∧
      ∀ S ∈ Ioc 0 (T b), physical hα hu n B z S →
        Margins hα hu B S D m n z y W ∧
        Plateaus hα hu B S n z y ∧ Nested hα hu B S n z y := by
  obtain ⟨K,hK,h⟩ := later hα hu
  refine ⟨K,hK,?_⟩
  intro c C C' P k m D hc hk hm hD
  filter_upwards [eventually_ge_atTop (40:ℝ),eventually_ge_atTop (C'+2),
    eventually_ge_atTop (GlobalEnergy.prefactor α GlobalEnergy.Cut.shape k),
    moving_mass (zero_lt_one.trans hα) hc C, cutoff_horizon hα hu,
    enlargement_eventually hα hu hc hm hD C C' P]
    with b hb hC hp hmss hroom hwide
  intro first c' c'' C'' τ β n Ω B z y W hf hf' hfloor hβ hm' hD' hg ha hstage had
    hΩ hW hi hflat hmotion hs hstep
  have hi' : Enlarged hα hu B n z y ⟨0,left_mem_Icc.mpr (T_pos b).le⟩ := by
    refine enlarged_initial hα hu B hf hflat ?_
    intro i hii x hx hy
    have ht : 0 ≤ T b * (6 * Q b (i+1)^4) :=
      mul_nonneg (T_pos _).le (by positivity)
    exact (hmotion i hii).1 x (by linarith only [hroom i,hx,ht,abs_nonneg x.1]) (by linarith)
  have he : Enlargement hα hu B k m β D n z y W := by
    refine ⟨hW,hi,hi',hs,?_⟩
    intro S hS hphys hB hpl hn
    obtain ⟨⟨F,p,h₁,h₂⟩,hcmp,hM,hconf⟩ := hstep S hS hphys hB hpl hn
    exact ⟨⟨⟨F,p,h₁⟩,hcmp⟩,hconf,
      hwide B z y W F p hf hf' hfloor hS.2 hphys hg ha hstage had hM h₁ h₂
        (fun i hii => (hmotion i hii).restrict ⟨hS.1.le,hS.2⟩) hpl hB⟩
  obtain ⟨E,hprep,_⟩ := he.prepare hf
  have hmass := fun i (_ : i+1 ≤ n) => hmss first Ω z n i
  exact ⟨he,h.recover hk hb hp hC hf hf' hβ hm' hD' hg ha hmass hΩ hprep,
    fun _ hS hphys => h.all_bounds hk hb hp hC hf hf' hβ hm' hD' hg ha hmass he hS hphys⟩

end GsqgSingular.RecoveryEnergy

