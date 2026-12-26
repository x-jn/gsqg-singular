/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldRows

@[expose] public section

/-!
# One formula for both physical velocities in the chord comparison

The passive older wind and the wind with the younger cutoff have
the same current strip. In the former case the far scalar is zero.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.OldField
open LayerScale Scales FrameChain FiniteHistory TrialYoung TrialWidths Synthesis MovingFrame
open TrialUpdate (Trials)
open Causal.Observed (speed cutoff)
open PV.Convolution (exteriorVelocity)

variable {α b c C c' C' first B t : ℝ} {i n : ℕ}
  {W : ℕ → Schauder.Window} {z : Trials W α b first c C} {y : ℕ → Stage b}

theorem trial_split (ha : 1 < α) (hu : α < 2) (hf : 0 < first)
    (hg : Growth b c' C' n (lengths y))
    (hm : TailBound n z)
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hi : i+1 ≤ n) (ht : t ∈ Icc 0 (T b))
    {V : Point → Point} (hV : V = speed ha hu.le B (T_pos b) n z (i+1) t ∨
      V = rowVelocity ha hu B n z y (i+1) t) :
    let Δ := width b first (lengths y) (i+2) t
    let f := FiniteHistory.strip ha hu.le B (T_pos b) n z (i+1) t
    let e := (y (i+1)).F.e t
    ∃ G : Field, Measurable G ∧ (∀ x, |G x| ≤ 8*H b (i+2)*Δ^α) ∧ (∀ x, G (-x) = G x) ∧
      V = old α (Finset.range (i+1)) (layer ha hu.le B n z t) +
        Schauder.amplitude z (i+1) • velocity α f +
        exteriorVelocity α (Δ*cutoff α b (i+1)) (transpose e) G := by
  intro Δ f e
  let t' : Icc 0 (T b) := ⟨t,ht⟩
  have hspeed : speed ha hu.le B (T_pos b) n z (i+1) t =
      old α (Finset.range (i+1)) (layer ha hu.le B n z t) +
        Schauder.amplitude z (i+1) • velocity α f := by
    change speed ha hu.le B (T_pos b) n z (i+1) t' = _
    rw [speed_sum ha hu.le B n z t',Finset.sum_range_succ,layer,
      GlobalEnergy.velocity_smul hu.le (strip_regular ha hu.le B (T_pos b) n z (i+1) ht)]
    rfl
  rcases hV with rfl|rfl
  · refine ⟨0,measurable_const,fun x => ?_,fun _ => rfl,?_⟩
    · have hΔ : 0 < Δ := positive hg hf (Nat.succ_le_succ hi) ht
      have hH := H_pos b (i+2)
      rw [Pi.zero_apply,abs_zero]
      positivity
    · rw [← hspeed]
      funext x
      simp [exteriorVelocity]
  · have hG : Continuous (younger ha hu.le B n z (i+1) t) :=
      younger_continuous ha hu.le B n (i+1) (z := fun _ : Point => z) (t := fun _ => t')
        (x := id) continuous_const continuous_const continuous_id
    refine ⟨_,hG.measurable,younger_bound (B := B) ha hu.le hf hg hm he hi t',
      younger_even ha hu.le B n z (i+1) t',?_⟩
    rw [rowVelocity,hspeed]

end GsqgSingular.OldField
end
