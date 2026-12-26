/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceSpectral
public import GsqgSingular.OldFlowData

@[expose] public section

/-! # Recovering the old-support tests from the original wave graphs -/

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

open FirstProfile (scalar GraphData)
open GraphLevel (signedDensity Event)
open FirstScale (waveCount)

variable {e D κ U β S : ℝ} {φ : ℝ → ℝ}

def charts (e U κ c₀ : ℝ) (φ : ℝ → ℝ)
    (r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop)
    (i : ℕ) (x : Domain α b first c C K) (p : Stage b) (f : ℝ) (V : Path) : Prop :=
  OldFlow.NextGraph α (T b) e U κ c₀ f φ p i V ∧ r i x p f V

theorem Row.graphs
    (p : Row ha hu B n (spectral ha hu B e D κ φ n) (charts e U κ c₀ φ r)
      M A m d H J o x g W)
    (hS : S ≤ T b) (hseed : RecoveryEnergy.Seed ha hu B S β n x g (UniformDecay.time (T b) g)) :
    OldFlow.Graphs ha hu B S e D U κ c₀ φ n (n+1) x (fun i => (o i).y x)
      (fun i => ((o i).wave x).f) W := by
  constructor
  · intro _
    obtain ⟨P,hP,μ,E,u,Z,L₀,hg,hf,hδ,hG,hs,hκ⟩ := p.first_rule
    refine ⟨P,hP,β,μ,E,u,UniformDecay.time (T b) g,
      TrialYoung.initialData ha hu.le B n (1/16) x,Z,L₀,hf,hδ,?_,hG,?_,hs,hκ⟩
    · rw [← hg]
      exact hseed
    · rw [← hg]
      exact p.state.regular
  · intro i hi
    obtain ⟨μ,u,hs,hb,hp,hv,he,hl⟩ := (p.next_rule i (Nat.lt_of_succ_lt_succ hi)).1
    refine ⟨μ,u,hs,hb,hp,fun t ht => hv t (Icc_subset_Icc_right hS ht),?_,
      fun t ht => hl t (Icc_subset_Icc_right hS ht)⟩
    intro t ht
    exact he t ⟨ht.1,ht.2.trans_le (min_le_min le_rfl hS)⟩

end GsqgSingular.TrialChoice
