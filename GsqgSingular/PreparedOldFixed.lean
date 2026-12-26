/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldStage
public import GsqgSingular.TrialWidthsFixed

@[expose] public section

/-!
# Preparation on a finite chain

The continuous family and both clocked estimates hold on the full
trial domain. At a trial agreeing with the finite update, only the
plateau and the matrix identification are needed at the time of the
comparison. No singularity is attributed to a fixed trial.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff
namespace GsqgSingular.PreparedOld
open GsqgSingular.Scales FrameChain FiniteHistory SmoothStability
open TrialYoung (outer movingData)
open TrialUpdate (Trials Entry packetRate phased agrees axis)
open PacketBudget Causal.Exterior

variable {α Cₘ c C τ lo hi : ℝ}

theorem finite_chain (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hCₘ : 0 < Cₘ) (m : ℕ)
    (d : WaveBounds) (P₀ : ℝ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ b : ℝ in atTop,
    ∀ first : ℝ, 0 < first → L b 0 ^ (-P₀) ≤ first ^ α →
    laws d α b c C τ (packetRate α c) →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n : ℕ)
      (s : Trials W α b first c C → Wave → Smooth → Prop)
      (r : ℕ → Trials W α b first c C → Stage b → Wave → Smooth → Prop)
      (o : ℕ → Entry (Trials W α b first c C) b),
      phased W s r d α c C τ (packetRate α c) n o →
    ∀ i ≤ n,
    let l := L b i
    let F := fun v : Trials W α b first c C × Causal.Time (T b) =>
      outer ha hu B n i (radius α 20 l) v.1 ((o i).y v.1) v.2
    ∃ P : C(Trials W α b first c C × Causal.Time (T b), Input α C₀ l),
      (∀ v u, sqError (boxSize α l) (coord (P v) []) (coord (P u) []) ≤
        sqError (boxSize α l) (F v) (F u)) ∧
      ∀ f ∈ Icc lo hi, Paired α C₀ f Cₘ c C τ b m i (o i).y
        (fun z => movingData ha hu.le B n i z ((o i).y z)) P ∧
      ∀ z, agrees n o z →
      let y := fun j => (o j).y z
      let δ := LayerScale.width b first (lengths y)
      ∀ t : Causal.Time (T b),
      (∀ j ≤ i, ∀ x ∈ OldField.rectangle (axis y j t) (δ j t / 2) (δ j t / 2),
        strip ha hu.le B (T_pos b) n z j t x = 1) →
      (y i).M t = Causal.Observed.matrix ha hu.le B (T_pos b) n z i t →
      let lam := TimeChange.freq f (T b) (y i).F.g t
      ∀ k ≤ m, ∀ x : Point, |x.1| ≤ boxSize α l → |x.2| ≤ 2 →
        ‖iteratedFDeriv ℝ k (speed Cₘ C lam (P (z,t))) x -
          iteratedFDeriv ℝ k (F (z,t)) x‖ ≤ exp (-50000*mass Cₘ l) := by
  obtain ⟨C₀,hC₀,hprep⟩ := paired_trial ha hu hc hC ht ht' hlo hhi hCₘ m
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [hprep,TrialWidths.fixed_trial ha hu hc d C P₀ τ,
    eventually_ge_atTop 8,eventually_all_L (Real.tendsto_exp_atTop.eventually_ge_atTop (4*hi))]
    with b hs hfixed hb hlarge first hf hfirst hl W B n s r o ho i hiₙ l F
  obtain ⟨hy,had⟩ := ho.2.1 i hiₙ
  obtain ⟨P,hP,hclose,hpair⟩ := hs first hf W B n i (o i).y hy had
  refine ⟨P,hP,fun f hfm => ⟨hpair f hfm,?_⟩⟩
  intro z hz y δ t hpl hM lam
  obtain ⟨_,_,_,_,_,hreal⟩ := hfixed first hf hfirst hl W z B n s r o ho hz
  have hobs : OldField.Realized α (StripTimes.width α l)
      (radius α 20 l) (boxSize α l) (F (z,t)) := by
    rw [show boxSize α l = _ from box_eq α b i]
    exact hreal i hiₙ t hpl hM
  have hfreq := PreparedYoung.stage_frequency hb hlo hfm (had z) (hlarge i) t.property
  have hp := L_pos b i
  have hmin : 0 < lo / (L b i)^2 := by positivity
  exact hclose (z,t) hobs lam (hmin.trans_le hfreq.1) hfreq.2

end GsqgSingular.PreparedOld
