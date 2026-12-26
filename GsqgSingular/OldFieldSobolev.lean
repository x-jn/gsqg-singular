/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldSlices
public import GsqgSingular.EarlyEnergyWeights

@[expose] public section

/-!
# The pre-wave profile bound from the ordinary energy

Only the Sobolev norm of order two of the localized difference is used.
The background need not decay horizontally.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.OldField
open EarlyEnergy (Caps jet_sup sobolev size sumArea weightedArea wt factor)
open GraphLevel StripTimes Scales

variable {e d s A c K q₀ : ℝ} {P F : Field}
    {φ lam : ℝ → ℝ} {Z : Event → ℝ} {I : Set ℝ}

theorem sobolev_point (hp : ContDiff ℝ 2 P) (hs : HasCompactSupport P) (z : Point) :
    |P z| ≤ 2 * sobolev 2 P := by
  have hc : Caps 2 1 1 1 := by
    refine ⟨zero_lt_one,fun _ _ => ?_,fun _ _ => ?_⟩ <;> simp [wt,factor]
  have h := jet_sup (n := 2) (w := []) hc hp hs le_rfl
    (show Continuous (1 : Field) from continuous_const) (fun _ => le_rfl) le_rfl z
  simpa [GlobalEnergy.jet,size,sumArea,weightedArea,wt,factor,sobolev] using h

theorem test_sobolev (hm : EarlyProfile.Margins P) (hr : ContDiff ℝ 2 (P-F))
    (hF : HasCompactSupport (P-F)) (hb : sobolev 2 (P-F) ≤ A)
    (hs : ∀ z ∈ GlobalEnergy.box d, |F z - strip φ z| ≤ K)
    (h : 2*A+K ≤ (q₀⁻¹)^510) (u : ℝ → ℂ) (e f : ℝ) :
    ∃ E ∈ Icc 0 ((q₀⁻¹)^510), Tested e φ u f 0 E P d := by
  refine ⟨(q₀⁻¹)^510,⟨by positivity,le_rfl⟩,Or.inl
    ⟨rfl,fun z _ hz => hm.1 z (by linarith),?_⟩⟩
  intro z hz
  have he : |P z-F z| ≤ 2*A :=
    (sobolev_point hr hF z).trans (mul_le_mul_of_nonneg_left hb zero_le_two)
  exact (abs_sub_le _ _ _).trans ((add_le_add he (hs z hz)).trans h)

theorem test_slow_graph (hp : Band.Bump e φ) (h : Admissible e I (signedDensity φ) Z)
    (hs : s ∈ I) (hK : 0 ≤ K) (hb : ∀ y, |signedDensity φ y| ≤ K)
    (hA : 0 ≤ A) (hz : ∀ x, ∀ y ∈ bands e, |Z ((s,x),y)| ≤ A)
    (hF : EqOn F (slice (GraphLevel.W (signedDensity φ) lam Z) s) (GlobalEnergy.box d)) :
    ∀ z ∈ GlobalEnergy.box d, |F z - strip φ z| ≤ 2*K*A := by
  intro z hm
  rw [hF hm]
  exact graph_small hp h hs hK hA hb hz lam z

theorem eventually_transport (hp : Band.Bump e φ) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ, ∀ {s d f : ℝ} {u : ℝ → ℂ}
      {F P : Field} {lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ},
      Admissible e I (signedDensity φ) Z → s ∈ I →
      (∀ x, ∀ y ∈ bands e, |Z ((s,x),y)| ≤ epsilon (L b i)^2) →
      EqOn F (slice (GraphLevel.W (signedDensity φ) lam Z) s) (GlobalEnergy.box d) →
      EarlyProfile.Margins P → ContDiff ℝ 2 (P-F) → HasCompactSupport (P-F) →
      sobolev 2 (P-F) ≤ exp (-(c/2)*L b (i+1)) →
      ∃ E ∈ Icc 0 (((Q b (i+1))⁻¹)^510), Tested e φ u f 0 E P d := by
  obtain ⟨B,hB,hb,_⟩ := FirstProfile.density_bounds hp
  have hG : 0 < 2+2*B := by positivity
  have hslow := eventually_early hG (by positivity : 0 < c/4)
  filter_upwards [hslow] with b htime
  intro i s d f u F P lam I Z h hs hz hF hm hr hC hN
  refine test_sobolev hm hr hC hN (test_slow_graph hp h hs hB.le hb (sq_nonneg _) hz hF) ?_ u e f
  have h₀ := htime i
  rw [PacketBudget.forcing,show 4*(c/4) = c by ring,PacketBudget.next_scales] at h₀
  linarith only [h₀,sq_nonneg (epsilon (L b i)),
    mul_pos hB (exp_pos (-(c/2)*L b (i+1)))]

theorem eventually_before (hp : Band.Bump e φ) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ, ∀ {s d f : ℝ} {u : ℝ → ℂ}
      {P : Field} {lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ},
      Admissible e I (signedDensity φ) Z → s ∈ I → 1/2 ≤ d →
      EqOn P (slice (GraphLevel.W (signedDensity φ) lam Z) s) (GlobalEnergy.box d) →
      (∀ X : ℝ, |X| ≤ d → ∀ y ∈ bands e,
        |Z ((s,lam s*X),y)| ≤ epsilon (L b i)^2 + exp (-(c/2)*L b (i+1))) →
      ∃ E ∈ Icc 0 (((Q b (i+1))⁻¹)^510), Tested e φ u f 0 E P d := by
  obtain ⟨B,hB,hb,_⟩ := FirstProfile.density_bounds hp
  filter_upwards [eventually_early (mul_pos zero_lt_two hB) (by positivity : 0 < c/4)] with b htime
  intro i s d f u P lam I Z h hs hd hP hz
  have h₀ := htime i
  rw [PacketBudget.forcing,show 4*(c/4) = c by ring,PacketBudget.next_scales] at h₀
  exact test_before hp h hs hd hB.le (by positivity) hb hP hz h₀ u f

end GsqgSingular.OldField
end
