/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowMeasuredRows
public import GsqgSingular.OldFlowTrial
public import GsqgSingular.OldFieldSelected

@[expose] public section

/-!
# A single set of constants for all the observations

The constant K is fixed before taking the first scale large and before
choosing the truncation, trial or time prefix.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain LayerScale FiniteHistory
open TrialUpdate (Trials Entry phased agrees)
open SmoothStability (Smooth)
open Causal.Observed (matrix)
set_option maxRecDepth 4096

variable {α c C τ c₀ m e κ D A : ℝ} {φ : ℝ → ℝ} {d : WaveBounds}

theorem comparison_constants (K₀ C D N Y N' Y' : ℝ) (hd : d.good) :
    ∃ K : ℝ, 8 ≤ K ∧ 1 ≤ K*d.lo ∧ C ≤ K ∧ K₀ ≤ K ∧
      2*N+D*(1+Y) ≤ K/8 ∧ 2*N'+D*(1+Y') ≤ K/8 := by
  suffices h : ∀ᶠ K : ℝ in atTop, 8 ≤ K ∧ 1 ≤ K*d.lo ∧ C ≤ K ∧ K₀ ≤ K ∧
      2*N+D*(1+Y) ≤ K/8 ∧ 2*N'+D*(1+Y') ≤ K/8 from h.exists
  filter_upwards [eventually_ge_atTop 8,eventually_ge_atTop (1/d.lo),
    eventually_ge_atTop C,eventually_ge_atTop K₀,eventually_ge_atTop ((2*N+D*(1+Y))*8),
    eventually_ge_atTop ((2*N'+D*(1+Y'))*8)] with K h₀ h₁ h₂ h₃ h₄ h₅
  exact ⟨h₀,(div_le_iff₀ hd.2.2.1).mp h₁,h₂,h₃,
    (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr h₄,
    (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr h₅⟩


set_option maxHeartbeats 1600000 in
theorem measured_rows (ha : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (hm : 1 ≤ m) (he : 0 < e) (he' : e ≤ 1/10) (hp : Band.Bump e φ)
    (hκ : 0 < κ) (hD : 0 ≤ D) (hA : 0 ≤ A) (P : ℝ) (p : ℕ) :
    ∃ K : ℝ, 8 ≤ K ∧ 1 ≤ K*d.lo ∧ C ≤ K ∧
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
      MeasuredRows ha hu B S c₀ K n j z y f p := by
  obtain ⟨K₀,_,hcoef⟩ := OldField.uniform_coefficients ha hu hd.2.2.1 hd.2.2.2.1
    hκ he he' hp
  obtain ⟨N,Y,hN,hY,hseed⟩ := seed_observed ha hu hc hp he' hd.2.2.1 hd.2.2.2.1 hD C P
  obtain ⟨N',Y',hN',hY',hnext⟩ := moving_trial ha hu hc hm he he' hp hA
    (zero_le_one : (0:ℝ) ≤ 1) C (budget d c₀ C) P (p+1)
  obtain ⟨D₀,hD₀⟩ := OldField.control ha
  obtain ⟨K,hk,hk',hcK,hK,hcost,hcost'⟩ := comparison_constants K₀ C D₀ N Y N' Y' hd
  have hbase := OldField.strip_shear hp he'
  have hα := zero_lt_one.trans ha
  refine ⟨K,hk,hk',hcK,?_⟩
  filter_upwards [hseed,hnext,TrialWidths.eventually_tail hα hc C P,
    eventually_path_bounds hd hc hC hα hu hτ hτ' h₀ h₀' (hC.trans hcK) hk' P]
      with b hseed hnext htail hpaths
  intro Ω first B S J n j z W s r o hf hf' hfloor hl ho hz hS hphys hj y f
    hflat hbound hM hgraph
  have hg : LayerScale.Growth b c (budget d c₀ C) n (lengths y) := chain.growth_at hl ho z
  have heq : ∀ i ≤ n, Schauder.amplitude z i = amplitude α b first (lengths y) i :=
    fun i hi => (hz i hi).2
  have ht := htail first hfloor Ω z n
  have hs : S ∈ Icc 0 (T b) := ⟨hphys.2.positive.le,hS⟩
  constructor
  · intro h₁
    obtain ⟨P₁,hP,β,μ,E,u,F',a,Z,J₀,hπ,hfreq,hW,hG,hreg,hw,hre⟩ := hgraph.1 h₁
    have hfq : f 0 ∈ Icc d.lo d.hi := (ho.1.2.2.1 z).1
    have hobs := hseed hP hf hf' hfloor hπ hfq hfreq hg heq hS hphys hW hG hreg hw
    exact hobs.measured (hpaths.1.seed ho z) (hpaths.2.2 0).1 hbase hD₀
      (hcoef K hK hfq hw hre) hs hf hN hY.le hk hcK hcost hf hg ht heq (Nat.zero_le _) (hM 0 h₁)
  · intro i hi
    have hi' : i+1 ≤ n := by omega
    have hF := hpaths.1.next ho z hi'
    have hR := (hpaths.2.2 (i+1)).1
    obtain ⟨μ,u,hw,hjet,hre,hchart⟩ := hgraph.2 i hi
    obtain ⟨_,_,hwave,_,_⟩ := ho.2.2.1 i hi'
    have hfq : f (i+1) ∈ Icc d.lo d.hi := (hwave z).1
    have hobs := hnext hf hf' hfloor hg heq hS hflat hbound i hi'
      (hM i (by omega)) hw hjet hF hR hchart
    have hL : 1 ≤ L b (i+1) := by linarith only [hR.large]
    have hroom : L b (i+1)^6 ≤ Q b (i+1)^(p+1) := by
      refine ((pow_le_pow_right₀ hL (by decide : 6 ≤ 201)).trans hR.room).trans ?_
      exact le_self_pow₀ (one_le_Q _ _) (Nat.succ_ne_zero _)
    refine ⟨?_,?_⟩
    · exact (hobs.observed hroom).measured hF hR hbase hD₀ (hcoef K hK hfq hw hre) hs (w_pos b i)
        hN' hY'.le hk hcK hcost' hf hg ht heq hi' (hM (i+1) hi)
    · exact hobs.growth ((pow_nonneg (L_pos _ _).le _).trans hroom) hF hR hbase hD₀
        (hcoef K hK hfq hw hre) hs (w_pos b i) hN' hY'.le hk hcK hcost' hf hg ht heq hi'
        (hM (i+1) hi)

end GsqgSingular.OldFlow
end
