/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceChain
public import GsqgSingular.TrialChoiceStrong
public import GsqgSingular.CausalObservedModels
public import GsqgSingular.TrialChoiceJoined
public import GsqgSingular.BareTangentComparisonBudget

@[expose] public section

/-! # Uniform assembly of all finite trials -/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.TrialChoice
open Scales FrameChain SmoothStability StripMollify TrialInitial Causal.Observed
open TrialUpdate (Domain Entry box phased agrees)

variable {α b first c C τ c₀ m A B M : ℝ} {n : ℕ} {d : WaveBounds}
  {K H J : ℕ → ℝ} {ha : 1 < α} {hu : α < 2}
  {s : Domain α b first c C K → ℝ → Path → Prop}
  {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
  {o : ℕ → Entry (Domain α b first c C K) b} {x : Domain α b first c C K}
  {g : Path} {W : ℕ → Path}

open PV.Convolution.Growth (Gevrey)
open BareTangent (eventually_phased_young eventually_comparison_budget)
open LayerScale (Growth)
open RecoveryEnergy (matched_of_agrees)
open FirstScale (waveCount)
variable {e D κ U : ℝ} {φ : ℝ → ℝ}

set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

def rule (ha : 1 < α) (hu : α < 2) (B e U κ c₀ C' β : ℝ) (φ : ℝ → ℝ)
    (n l : ℕ) (i : ℕ) (x : Domain α b first c C K) (p : Stage b) (f : ℝ) (V : Path) :=
  charts e U κ c₀ φ (joined ha hu B C' β φ n l) i x p f V

/-- The inputs are the first graph and selections on a single arbitrary
stage. Physical matching is performed on each recovered prefix. -/
theorem assembled_models (ha : 1 < α) (hu : α < 2) (hd : d.good)
    (hc : 0 < c) (hC : 1 ≤ C) (hA : 1 ≤ A)
    (ht : 0 < τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (he : 0 < e) (he' : e ≤ 1/10) (hp : Band.Bump e φ) (hg : Gevrey univ φ)
    (hκ : 0 < κ) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∃ k₀ > 0, ∀ {k β : ℝ} {l : ℕ}, k₀ ≤ k → 2*C ≤ k → 493 ≤ β → β+6 ≤ l →
    ∀ (J : ℕ → ℝ), ∀ᶠ b : ℝ in atTop,
      ∀ {M f : ℝ} {K H R : ℕ → ℝ},
        let δ := f / (waveCount α (L b 0) : ℝ)
        laws d α b c C τ c₀ → 0 < δ → δ ≤ 1 → L b 0 ^ (-price α) ≤ δ^α →
        M ≤ 2*A → (∀ j, 1 ≤ K j) → (∀ j, H j ≤ K j) → OutputBound b l R J K →
        Seeds ha hu d b c C e D κ M f φ H →
        (∀ (n : ℕ) (B : ℝ), 0 < B → ∀ i < n,
          Selects (b := b) (first := δ) (c := c) (C := C) (K := K) d τ c₀ A J R
            (rule ha hu B e U κ c₀ (budget d c₀ C) β φ n l) i) →
        Diagonal.Models ha hu d b δ c C (β+1+3) τ c₀ M A l K H J R ∧
        StripLimit.finiteChoices ha hu b δ c C (β+1+3) (1/2) τ c₀ K d := by
  obtain ⟨k₀,hk₀,hh⟩ := with_exterior ha hu hd hc hC hA ht ht' h₀ h₀' he he' hp hg hκ hD hU
  refine ⟨k₀,hk₀,?_⟩
  intro k β l hk hk' hβ hl
  have hm : 2 ≤ l := by exact_mod_cast (by linarith : 2 ≤ (l:ℝ))
  obtain ⟨Λ,_,hfull⟩ := hh (β := β+1) (m := l) hk (by linarith) (by linarith)
  intro J
  filter_upwards [hfull J, nine_budget J, fits ha (show 1 ≤ (l:ℝ) by linarith),
    eventually_ge_atTop (40:ℝ), eventually_comparison_budget ha hu (budget d c₀ C) (price α) β,
    eventually_phased_young ha hu hc hC, MovingProfile.motion ha hu] with b
    hrec hJ hfit hb hbudget hyoung hmove
  intro M f K H R δ hlaws hf hf' hfloor hM hK hw hcap hseed hselect
  suffices hh : Diagonal.Models ha hu d b δ c C (β+1+3) τ c₀ M A l K H J R by
    refine ⟨hh,?_⟩
    apply assemble_strong (M := M) (A := A) ha hu hb ht.le ht' hf hf' hK hw hcap hfit
    intro n B hB
    obtain ⟨s,r,f',g,hg,h₁,h₂,h₃⟩ := hh n B hB
    refine ⟨s,r,f',g,hg,h₁,h₂,?_⟩
    intro o x ho hx g₀ W hrow
    obtain ⟨ha,hb'⟩ := h₃ o x ho hx g₀ W hrow
    exact rectangles hf hf' hb ha hb'
  intro n B hB
  obtain ⟨g₀,hg₀,hs⟩ := hseed K B n
  let s' : Domain α b δ c C K → ℝ → Path → Prop := spectral ha hu B e D κ φ n
  let r' : ℕ → Domain α b δ c C K → Stage b → ℝ → Path → Prop :=
    joined ha hu B (budget d c₀ C) β φ n l
  refine ⟨s',charts e U κ c₀ φ r',f,g₀,hg₀,hs,hselect n B hB,?_⟩
  intro o x ho hx g W hrow
  let y := fun j => (o j).y x
  have hgrowth := ho.growth_at hlaws x
  have hmatch := matched_of_agrees hx
  have hmoving (i : ℕ) (hi : i < n) :
      RecoveryEnergy.Geometry.Motion x y i (W i) (T b) := by
    have hv := hrow.bounds i hi
    exact hmove hf (right_mem_Icc.mpr (T_pos b).le) hgrowth hmatch hrow.placed
      i hi hv.smooth hv.unit hv.core (hrow.next_rule i hi).2.1
  have finish := hrec B x o hlaws hf hf' hfloor ho hx hrow hM hmoving
  refine (fun h => (finish h).2) ?_
  intro S hS hphys _ hpl hn hobs htight i hi hbare
  obtain ⟨_,a,E,P,L',q,U₀,R₀,ha₀,_,hE,hL,hearly,hlate,hU₀,hstart,hcore,hF,htests⟩ :=
    (hrow.next_rule i hi).2
  obtain ⟨gE,gL,gU,hjets⟩ := htests y rfl hgrowth hmatch hi S hS hpl
    (hobs.2 i hi.le).1 hbare
  obtain ⟨hr,hβ',hcost,hwidth⟩ := hbudget
  have hsep := hyoung x o hf (K := β) (by linarith) ho htight hi hbare
  exact stopped hp he' hlaws hf hf' hb hm hk' hβ (hβ' i) hJ hr
    (hcost i l (by omega)) ho hx hrow hi hS hphys ha₀ hE hL hearly hlate hU₀ hstart hcore hF
    gE gL gU hbare hobs hpl hn (hwidth hf hf' hfloor hgrowth hS.2 i hi) hjets hsep

end GsqgSingular.TrialChoice
