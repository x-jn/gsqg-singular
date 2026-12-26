/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentMatched
public import GsqgSingular.BareTangentYoung
public import GsqgSingular.BareTangentReady

@[expose] public section

/-!
# Physical data supplied to the division estimate
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.BareTangent

open Scales FrameChain
open SmoothStability (Smooth)
open TrialUpdate (Trials phased agrees Entry)
open TrialYoung (younger)
open BareGlue (separatedYoung frameRadius)

variable {α b first B c C S τ c₀ K : ℝ} {φ : ℝ → ℝ} {d : WaveBounds}
    {W : ℕ → Schauder.Window} {m n i : ℕ}
    {z : Trials W α b first c C} {y : ℕ → Stage b}
    {ha : 1 < α} {hu : α < 2} {hi : i ≤ n} {h₀ : 0 < S} {hS : S ≤ T b}

theorem eventually_phased_young (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hC : 1 ≤ C) :
    ∀ᶠ b : ℝ in atTop, ∀ {W : ℕ → Schauder.Window} {first B S K τ c₀ : ℝ}
      {n : ℕ} {d : WaveBounds} (z : Trials W α b first c C)
      {s : Trials W α b first c C → Wave → Smooth → Prop}
      {r : ℕ → Trials W α b first c C → Stage b → Wave → Smooth → Prop}
      (o : ℕ → Entry (Trials W α b first c C) b),
      0 < first → 3 ≤ K → phased W s r d α c C τ c₀ n o →
      let Y := fun i => (o i).y z
      OldFlow.Tight ha hu B S n z Y →
      ∀ {φ : ℝ → ℝ} {m i : ℕ} {hi : i ≤ n} {h₀ : 0 < S} {hS : S ≤ T b},
        i+1 ≤ n → recoveredEstimate ha hu φ m B n z Y hi h₀ hS →
        separatedYoung α b i S (Y i).F (younger ha hu.le B n z (i+1))
          (prepared ha hu B n z (Y i) i) K := by
  filter_upwards [eventually_separatedYoung ha hu hc hC] with b hb
  intro W first B S K τ c₀ n d z s r o hf hK hchain Y ht φ m i hi h₀ hS hj h
  exact hb hf B n i (o i).y (hchain.2.1 i hi).1 τ (hchain.2.1 i hi).2 z
    hS hK h.small (fun _ hs => ht.trapped hs hj)

theorem recoveredEstimate.flat (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    {P Pb : Path}
    (hp : ∀ s ∈ Icc 0 S, ∀ x : Point, ‖x‖ ≤ 3*frameRadius α b i → |x.2| ≤ 1/2 →
      Pb s x = 1 ∧ P s x = 1) :
    ∀ s ∈ Icc 0 S, ∀ x : Point, ‖x‖ ≤ 3*frameRadius α b i → |x.2| ≤ 1/2 →
      barePath ha hu φ m B n z y hi h₀ hS s ((y i).F.A (w b i) s x) = Pb s x ∧ P s x = 1 := by
  intro s hs x hx hy
  obtain ⟨hpb,hp'⟩ := hp s hs x hx hy
  have hD : 0 < frameRadius α b i := StripTimes.width_pos _ _
  have hn := norm_fst_le x
  rw [norm_eq_abs] at hn
  have hx' : |x.1| ≤ 4*frameRadius α b i := by linarith only [hx,hD,hn]
  exact ⟨(h.2.1 ⟨s,hs⟩ x hx' hy).trans hpb.symm,hp'⟩

end GsqgSingular.BareTangent
