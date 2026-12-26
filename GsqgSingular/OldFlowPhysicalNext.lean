/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowMovingChart
public import GsqgSingular.MovingProfileResult

@[expose] public section

/-!
# One physical graph for the matrix, velocity and support tests

The unique switch is determined by the preceding frame. Neither the
terminal graph nor the derivative test is changed after choosing it.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter Real MovingFrame Scales FrameChain
open StripTimes (q nextScale epsilon)
open TimeChange (Late freq clock)
open GraphLevel (Event signedDensity Admissible scalarPath)
open PacketBudget (radius next_scales q_scales)
open OldField (strip)
open MovingProfile (baseSpeed localGraph terminalVariation Swept amplitude amplitude_eq size wave)
open scoped ContDiff
set_option maxRecDepth 4096

variable {α c C τ c₀ e R D F κ lo hi : ℝ} {φ : ℝ → ℝ}

set_option maxHeartbeats 850000 in
theorem physical_next (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (hp : Band.Bump e φ)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hκ : 0 < κ) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧
      ∀ {d : WaveBounds} {c C τ c₀ E Dg : ℝ}, d.good → d.lo = lo → d.hi = hi →
      d.shear = baseSpeed α φ → d.lower ≤ c₁ → C₁ ≤ d.upper →
      0 < c → 1 ≤ C → 0 < τ → τ ≤ 1 → 0 < c₀ → 0 ≤ E → 0 ≤ Dg →
      ∀ᶠ b : ℝ in atTop, ∀ (i : ℕ) (p : Stage b), p.admissible c C τ i →
        ∀ f ∈ Icc lo hi,
        (∃! a, Crossing α τ f i p a) ∧
        ∀ {a μ U M : ℝ} {u : ℝ → ℂ} {Z : Event → ℝ} {W : Path},
          let l := L b i
          let v := p.speed α i
          let lam := TimeChange.freq f (T b) p.F.g
          let S := FirstScale.duration c₀ f (nextScale l)
          Crossing α τ f i p a →
          Band.SmoothWave e φ (α-1) f μ u → Band.JetBound e u 1 U →
          (∀ x ∈ Band.I e, κ ≤ (u x).re) →
          (∀ t ∈ Icc 0 (T b), ContDiff ℝ 1 (W t)) →
          (∀ t ∈ Icc 0 (T b), ∀ z, W t z ∈ Icc 0 1) →
          (∀ t ∈ Icc 0 (T b), ∀ z : Point, |z.2| ≤ 3/4 → W t z = 1) →
          (∀ t ∈ Icc 0 (T b), ∀ z, ‖fderiv ℝ (W t) z‖ ≤ M) →
          (Continuous fun z : Icc (0:ℝ) (T b) × Point => W z.1.val z.2) →
          Admissible e (Icc a (T b)) (signedDensity φ) Z →
          EqOn W (scalarPath (signedDensity φ) lam Z) (Icc a (T b)) →
          (∀ t ∈ Icc 0 (T b), clock (T b) v t ≤ -S →
            ∀ z : Point, |z.1| ≤ PacketBudget.radius α 20 l → |W t z-strip φ z| ≤ E*epsilon l^2) →
          (∀ t ∈ Icc a (T b), ∀ X, size e lam Z t X
            (Dg * (epsilon l ^ 2 + amplitude l f (clock (T b) v t)))) →
          (∀ t ∈ Icc a (T b), clock (T b) v t ∈ Icc (-S) 0 →
            localGraph α e l D (Icc a (T b)) lam Z u t (amplitude l f (clock (T b) v t))) →
          terminalVariation α l F a (T b) τ v W →
          (wave α l f W).next d α τ c₀ i p ∧
          (∀ t ∈ Icc 0 (T b), Causal.Observed.LaterProfile α b M i
            ((wave α l f W).A t) (W t)) ∧
          Swept α b i p W ∧ NextGraph α (T b) e U κ c₀ f φ p i W := by
  obtain ⟨c₁,C₁,hc₁,hC₁,h⟩ := MovingProfile.moving_strip_split ha hu s hp hlo hhi hκ hD hF
  refine ⟨c₁,C₁,hc₁,hC₁,?_⟩
  intro d c C τ c₀ E Dg hd hd₀ hd₁ he hlow hhigh hc hC hτ hτ' h₀ hE hDg
  filter_upwards [h hd₀ hd₁ he hlow hhigh hτ.le h₀ hE hDg,
    eventually_row_clocks hd ha hu hc hC hτ hτ' h₀, moving_chart ha hu hD E]
    with b hrow hclock hchart
  intro i p hstage f hf
  obtain ⟨huniq,hphase⟩ := hclock i p hstage f (by rw [hd₀,hd₁]; exact hf)
  refine ⟨huniq,?_⟩
  intro a μ U M u Z W l v lam S hcross hmode hjet hr hdif hunit hcore hgrad hcont hZ heq
    hearly hsize hlate hvar
  obtain ⟨ha₀,hsmall,hready,hL⟩ := hphase a hcross
  have hmem : a ∈ Icc 0 (T b) := ⟨ha₀.le,hcross.1.2.le⟩
  have hL' := hL
  rw [← q_scales b i,← next_scales b i] at hL'
  rw [← q_scales b i] at hsmall
  obtain ⟨hnext,hprofile,hswept⟩ :=
    hrow i p hf hmode hr hmem hsmall hL' hdif hunit hcore hgrad hcont hZ heq
      hearly hsize hlate hvar
  have htime : S = FirstScale.duration c₀ f (L b (i+1)) :=
    congrArg (FirstScale.duration c₀ f) (next_scales b i)
  rw [htime] at hearly hlate
  refine ⟨hnext,hprofile,hswept,
    hchart i p hready hL hmode hjet hr ⟨hcont,hunit⟩ hcore hZ heq hearly ?_⟩
  intro t ht hs X hX
  have hlast := hlate t ht hs X hX
  rw [amplitude_eq (L_pos b i),next_scales] at hlast
  rw [next_scales]
  exact hlast.2.2

end GsqgSingular.OldFlow
end
