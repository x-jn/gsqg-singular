/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoicePrefix
public import GsqgSingular.TrialChoiceEnd
public import GsqgSingular.RecoveryEnergyClosure

@[expose] public section

/-! # Reducing the full comparison to the recovered model on a physical prefix -/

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

open RecoveryEnergy FiniteHistory LayerScale
open RecoveryEnergy.Geometry (Motion Confined Qlarge)
set_option maxHeartbeats 1200000

/-- First use the model and the jet tests to recover the observed
matrices. Only then are comparisons and closed-support improvements
needed. This ordering avoids any matrix assumption in the bootstrap. -/
theorem prepare (ha : 1 < α) (hu : α < 2) (hd : d.good)
    (hc : 0 < c) (hA : 1 ≤ A) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hc₀ : 0 < c₀)
    (C : ℝ) :
    ∃ k₀ > 0, ∀ {k β m : ℝ}, k₀ ≤ k → 1 ≤ β → β+5 ≤ m →
    ∃ Λ > 0, ∀ (J : ℕ → ℝ), ∀ᶠ b : ℝ in atTop,
    ∀ {first M : ℝ} {n : ℕ} (B : ℝ) {K H : ℕ → ℝ}
      (x : Domain α b first c C K)
      {s : Domain α b first c C K → ℝ → Path → Prop}
      {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
      (o : ℕ → Entry (Domain α b first c C K) b) {g : Path} {W : ℕ → Path},
      laws d α b c C τ c₀ → 0 < first → first ≤ 1 → L b 0 ^ (-price α) ≤ first^α →
      Projected ha hu B n s r M A m τ c₀ d H J o → agrees n o x →
      Row ha hu B n s r M A m d H J o x g W → M ≤ 2*A →
      let y := fun i => (o i).y x
      (∀ i < n, Motion x y i (W i) (T b)) →
      Confined ha hu B n x y ⟨0,left_mem_Icc.mpr (T_pos b).le⟩ →
      (∀ S, ∀ hS : S ∈ Ioc 0 (T b), physical ha hu n B x S →
        Bounds ha hu B S (β+3) m n x y W → Plateaus ha hu B S n x y →
        Nested ha hu B S n x y →
        Seed ha hu B S β n x g (UniformDecay.time (T b) g) →
        Observation ha hu B S Λ n x y →
        (∀ i < n, ∃ P', Comparison ha hu B S k m β n x y i (W i) P') ∧
        Confined ha hu B n x y ⟨S,hS.1.le,hS.2⟩) →
      (∃ E : Fin 1 → ℝ → ℝ, Preparation ha hu B k m β (β+3) n x y W E) ∧
      recovery ha hu b first (β+3) (1/2) 3 n B x (lengths y) ∧
      ∀ S ∈ Ioc 0 (T b), physical ha hu n B x S →
        Margins ha hu B S (β+3) m n x y W ∧
        Plateaus ha hu B S n x y ∧ Nested ha hu B S n x y := by
  obtain ⟨k₀,hk₀,hall⟩ := profiles_eventually ha hu
  refine ⟨k₀,hk₀,?_⟩
  intro k β m hk hβ hm
  have hm' : 1 ≤ m := by linarith
  have hD : 0 ≤ β+3 := by linarith
  obtain ⟨Λ,hΛ,hh⟩ := observe ha hu hm' hD hA hc d C (price α) c₀
  refine ⟨Λ,hΛ,?_⟩
  intro J
  filter_upwards [hh,hall (C := C) (C' := budget d c₀ C) (P := price α) hc hk hm' hD,
    eventually_ge_atTop (10:ℝ),eventually_ge_atTop (2*A),eventually_ge_atTop (4*C),
    seven_budget J] with b hobs hprof hb hb' hC hJ
  intro first M n B K H x s r o g W hl hf hf' hfa ho hx hp hM y hv hstart hstep
  have hM' : M ≤ Q b 0 ^ β := (hM.trans hb').trans ((Qlarge (by linarith) 0).trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (one_le_Q b 0) hβ))
  have hinit := hp.energy_initial hb hf hf' hm' hβ hM' hJ
  have hflat (z : Point) (hz : |z.2| < 11/20*first) :
      (Schauder.profile x 0).val z = 1 := by
    rw [hp.initial]
    exact hp.state.inner (left_mem_Icc.mpr (T_pos _).le) z hz
  have h := hprof B x y W hf hf' hfa (zero_le_one.trans hβ) hm le_rfl
    (ho.growth_at hl x) (matched_of_agrees hx) hC
    (fun i hi => (ho.2.1 i hi.le).2 x) (fun _ => rfl)
    hp.continuous hinit hflat hv hstart
  have hall' := h fun S hS hphys hbnd hpl hn => by
    have hs := hp.true_seed hf hf' hS.2 hM' hn
    have hmeas := hobs B x o hd hτ hτ' hc₀ hl hf hf' hfa ho hx hp hM hM' hS.2
      hphys hbnd hpl hn
    obtain ⟨hc',hsupp⟩ := hstep S hS hphys hbnd hpl hn hs hmeas
    exact ⟨⟨g,_,hs,hp.state.inner (show S ∈ Icc 0 (T b) from ⟨hS.1.le,hS.2⟩)⟩,
      hc',fun i hi => (hmeas.2 i hi.le).1,hsupp⟩
  obtain ⟨E,hE,_⟩ := hall'.1.prepare hf
  exact ⟨⟨E,hE⟩,hall'.2⟩

end GsqgSingular.TrialChoice
