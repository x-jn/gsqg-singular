/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowCommon
public import GsqgSingular.OldFlowClosure
public import GsqgSingular.OldFlowLifted
public import GsqgSingular.TrialChoiceGraph
public import GsqgSingular.TrialChoicePrefix
public import GsqgSingular.TrialChoiceEnd
public import GsqgSingular.TrialInitialRows
public import GsqgSingular.RecoveryEnergyCosts

@[expose] public section

/-!
# Old-row estimates for genuine fixed trials

A projected system supplies a nonempty set of agreeing trials. For every
one of them the graph and width data can be read from the same model row.
On prefixes satisfying the closed tests this gives strict confinement,
the uniform two-velocity growth estimate and intrinsic stability for
measurable time-dependent mixtures. No choice of a singular datum is made.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter MeasureTheory MovingFrame FrameChain Scales LayerScale FiniteHistory
open TrialUpdate (Domain Entry agrees box)
open TrialChoice (Projected Row spectral charts price Observation seed_width)
open Causal.Observed (speed)
open OldField (rowVelocity)
open BareTangent (previousStage previousWidth)
set_option maxRecDepth 4096

variable {α b first c C τ c₀ m A e D κ U J₀ M B : ℝ} {d : WaveBounds} {φ : ℝ → ℝ}

def ActualPaths {K : ℕ → ℝ}
    (ha : 1 < α) (hu : α < 2) (B S c₀ R : ℝ) (n : ℕ)
    (x : Domain α b first c C K) (y : ℕ → Stage b) (f : ℕ → ℝ) : Prop :=
  ∀ i ≤ n, Covered ha hu B S n x y i ∧ Controlled ha hu B S c₀ R n x y f i ∧
    ∀ η : ℝ → ℝ, Measurable η → (∀ t ∈ Icc 0 S, η t ∈ Icc 0 1) →
    let W := blend (rowVelocity ha hu B n x y i) (speed ha hu.le B (T_pos b) n x i) η
    let k := (y i).F.δ (w b i)
    (∃ a, TorusSupports (previousStage y i).F (previousWidth b first i) (L b i) a S W k
      (allowance (L b i)/2)) ∧ TorusSuffixes W k S (L b i) (Q b (i+1)^5)

set_option maxHeartbeats 750000 in
theorem projected_agrees {K H J : ℕ → ℝ} {n : ℕ}
    {ha : 1 < α} {hu : α < 2}
    {s : Domain α b first c C K → ℝ → Path → Prop}
    {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
    {o : ℕ → Entry (Domain α b first c C K) b}
    (hb : 0 < b) (hr : room α b c) (hc' : c ≤ 1) (hC : 1 ≤ C)
    (hf : 0 < first) (hf' : first ≤ 1) (hK : ∀ i, 1 ≤ K i)
    (ho : Projected ha hu B n s r M A m τ c₀ d H J o) : ∃ x, agrees n o x := by
  have hα := zero_lt_one.trans ha
  obtain ⟨F,hfc,hfa,happ⟩ := TrialUpdate.makeUpdate hα hb hC hr ho
  obtain ⟨x,hx⟩ := Schauder.trial_fixed_point (TrialUpdate.box_nonempty hf hf' hK b)
    (lower_le_upper (b:=b) (first:=first) hα hc' hC) F hfc hfa
  exact ⟨x,happ x hx⟩

set_option maxHeartbeats 2200000 in
theorem projected_paths (ha : 1 < α) (hu : α < 2) (hd : d.good)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C) (hA : 1 ≤ A)
    (ht : 0 < τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (hm : 1 ≤ m) (he : 0 < e) (he' : e ≤ 1/10) (hp : Band.Bump e φ)
    (hκ : 0 < κ) (hD : 0 ≤ D) (hU : 0 ≤ U) (hJ : 0 ≤ J₀) (R : ℝ) :
    ∃ Λ > 0, ∀ᶠ b : ℝ in atTop,
    ∀ {first M : ℝ} {n : ℕ} (B : ℝ) {K H J : ℕ → ℝ}
      {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
      (o : ℕ → Entry (Domain α b first c C K) b),
      laws d α b c C τ c₀ → 0 < first → first ≤ 1 → (∀ i, 1 ≤ K i) → M ≤ 2*A →
      Projected ha hu B n (spectral ha hu B e D κ φ n) (charts e U κ c₀ φ r)
        M A m τ c₀ d H J o →
      (∃ x, agrees n o x) ∧ ∀ x, agrees n o x →
      let y := fun i => (o i).y x
      let f := fun i => ((o i).wave x).f
      ∃ g W, Row ha hu B n (spectral ha hu B e D κ φ n) (charts e U κ c₀ φ r)
        M A m d H J o x g W ∧
        RecoveryEnergy.Geometry.Confined ha hu B n x y ⟨0,left_mem_Icc.mpr (T_pos _).le⟩ ∧
        ∀ S ≤ T b, physical ha hu n B x S →
          RecoveryEnergy.Bounds ha hu B S J₀ m n x y W →
          RecoveryEnergy.Plateaus ha hu B S n x y → RecoveryEnergy.Nested ha hu B S n x y →
          Observation ha hu B S Λ n x y ∧ Tight ha hu B S n x y ∧
          (∀ t : RecoveryEnergy.Geometry.Time b, t.val ≤ S →
            RecoveryEnergy.Geometry.Confined ha hu B n x y t) ∧
          ActualPaths ha hu B S c₀ R n x y f := by
  obtain ⟨Λ,hΛ,hobs⟩ := TrialChoice.observe ha hu hm hJ hA hc d C (price α) c₀
  refine ⟨Λ,hΛ,?_⟩
  have hα := zero_lt_one.trans ha
  filter_upwards [hobs,strict_prefix ha hu hd hc hC ht ht' h₀ h₀' hm he he' hp hκ hD hU hJ
    (price α),uniform_paths ha hu hd hc hC ht ht' h₀ h₀' hm he he' hp hκ hD hU (price α) R,
    covered_intrinsic ha hu,seed_width ha hu hd,TrialWidths.eventually_tail hα hc C (price α),
    eventual_room hα hc,eventually_ge_atTop 1,eventually_ge_atTop (2*A),
    eventually_all_L (eventually_ge_atTop (4*d.hi))] with b hobs hstrict hpaths hint hwidth
      htail hr hb hb' hhi
  intro first M n B K H J r o hl hf hf' hK hM ho
  have hb₀ := zero_lt_one.trans_le hb
  refine ⟨projected_agrees hb₀ hr hc' hC hf hf' hK ho,?_⟩
  intro x hx y f
  obtain ⟨g,W,hrow⟩ := TrialChoice.at_fixed_point ho hx
  have hfreq := hrow.first_rule.width
  have hfq : f 0 ∈ Icc d.lo d.hi := (ho.1.2.2.1 x).1
  have hfloor : L b 0 ^ (-price α) ≤ first^α := by
    rw [hfreq]
    exact (hwidth _ hfq).2.2
  have hsmall := (first_period_cost ha hu (one_lt_L hb₀ 0).le (hhi 0)
    (hd.2.2.1.trans_le hfq.1) hfq.2 hfreq).1
  obtain ⟨hstart,hstep⟩ := hstrict B x o hf hf' hfloor hl ho hx hrow.placed.starts
  refine ⟨g,W,hrow,hstart,?_⟩
  intro S hS hphys hbounds hpl hn
  have hM' : M ≤ Q b 0 ^ (1:ℝ) := by
    rw [Real.rpow_one]
    exact (hM.trans hb').trans (RecoveryEnergy.Geometry.Qlarge hb 0)
  have hgraphs := hrow.graphs hS (hrow.true_seed hf hf' hS hM' hn)
  have hob := hobs B x o hd ht.le ht' h₀ hl hf hf' hfloor ho hx hrow hM hM' hS hphys
    hbounds hpl hn
  have heq := fun i (hi : i < n+1) => (hob.2 i (Nat.le_of_lt_succ hi)).1
  obtain ⟨htight,hconf,hbare⟩ := hstep S hS hphys hpl W hbounds (n+1) (Nat.le_succ n)
    le_rfl heq hgraphs
  have hpath := hpaths o hf hf' hfloor hl ho hx hS hphys (j:=n+1) le_rfl hpl hbounds
    heq hgraphs
  refine ⟨hob,htight,hconf,?_⟩
  intro i hi
  have hcov := hbare i (Nat.lt_succ_of_le hi)
  refine ⟨hcov,hpath i (Nat.lt_succ_of_le hi),?_⟩
  exact hint hphys hS hf hsmall (ho.growth_at hl x) (htail first hfloor (box b first K) x n)
    (fun j hj => (hx j hj).2) hi hcov

end GsqgSingular.OldFlow
end
