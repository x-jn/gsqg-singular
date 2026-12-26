/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileSplice
public import GsqgSingular.MovingProfileStage
public import GsqgSingular.OldFlowPhysicalNext

@[expose] public section

/-!
# Closure of the one-strip tests on the physical row

The threshold is simultaneous in the stage index and every admissible
trial. The global graph estimate may have an exterior-dependent
constant. The constants chosen before it come from the density, the
vertical eigenmode jet and the endpoints of the frequency band.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open TimeChange (freq longitudinal transverse clock)
open StripTimes (nextScale epsilon)
open PacketBudget (radius)
open GraphLevel (signedDensity scalarPath Admissible Event)
open OldFlow (Crossing NextGraph)
open OldField (strip)
open TrialInitial (High Bounded)
open StripMollify (Slice)
open TrialChoice (Unscaled central)

variable {α R e lo hi κ K : ℝ} {φ : ℝ → ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000 in
theorem row_closure (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (hp : Band.Bump e φ)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hκ : 0 < κ) (hK : 0 ≤ K) :
    ∃ cA CA M₀ : ℝ, 0 < cA ∧ 0 < CA ∧ 0 < M₀ ∧
      ∀ {d : WaveBounds} {c C τ c₀ C₀ c₁ m D : ℝ},
      d.good → d.lo = lo → d.hi = hi → d.shear = baseSpeed α φ →
      d.lower ≤ cA → CA ≤ d.upper → 0 < c → 1 ≤ C → 0 < τ → τ ≤ 1 →
      0 < c₀ → 1 ≤ C₀ → 0 < c₁ → 0 < m → 1 ≤ D →
      ∀ᶠ b : ℝ in atTop, ∀ i (y : Stage b), y.admissible c C τ i →
      ∀ f ∈ Icc lo hi, (∃! a, Crossing α τ f i y a) ∧
      ∀ {a μ M : ℝ} {J H₀ : ℕ → ℝ} {Z : Event → ℝ} {u : ℝ → ℂ}
        {U V F Wb θ : Path} (O : ℝ → PreparedOld.Input α C₀ (L b i)),
        let l := L b i
        let v := y.speed α i
        let lam := TimeChange.freq f (T b) y.F.g
        let S := FirstScale.duration c₀ f (nextScale l)
        let I := Icc a (T b)
        let W := splice a V U
        Crossing α τ f i y a →
        Band.SmoothWave e φ (α-1) f μ u → Band.JetBound e u 1 K →
        (∀ x ∈ Band.I e, κ ≤ (u x).re) →
        Admissible e I (signedDensity φ) Z → V a = U a →
        EqOn U (scalarPath (signedDensity φ) lam Z) I →
        (∀ t ∈ Icc 0 a, ∀ z, |V t z-Wb t z| ≤ epsilon l^2) →
        (∀ t ∈ Icc 0 a, ∀ z : Point, |z.1| ≤ radius α 20 l →
          |Wb t z-strip φ z| ≤ epsilon l^2) →
        globalPacket e D l a (T b) S f v lam Z →
        packetLocal α e l a (T b) S f v lam Z u →
        (∀ t ∈ I, Integrable (θ t) ∧
          PreparedYoung.size (θ t) ≤ PreparedYoung.sourceMass c₁ l) →
        lateResidual α l a (T b) m v (longitudinal y.F) (transverse y.F)
          (fields α m C₀ C l lam O θ) U F →
        (∀ t ∈ Icc 0 a, Slice (V t)) → (∀ t ∈ I, Slice (U t)) →
        Bounded 9 (V 0) J → High l H₀ J (V 0) →
        (Continuous fun z : Icc (0:ℝ) (T b) × Point => W z.1.val z.2) →
        (∀ t ∈ Icc 0 a, ContDiff ℝ (4:ℕ) (V t)) →
        (∀ t ∈ I, ContDiff ℝ (4:ℕ) (U t)) →
        M₀ ≤ M → (∀ t ∈ Icc 0 a, ∀ z, ‖fderiv ℝ (V t) z‖ ≤ M) →
        Unscaled b M J W ∧ High l H₀ J (W 0) ∧
        (⟨f,central α b i W,0⟩ : Wave).next d α τ c₀ i y ∧
        (∀ t ∈ Icc 0 (T b), Causal.Observed.LaterProfile α b M i
          (central α b i W t) (W t)) ∧
        Swept α b i y W ∧ NextGraph α (T b) e K κ c₀ f φ y i W := by
  obtain ⟨B,hB,hb,hL⟩ := FirstProfile.density_bounds hp
  have hh := hlo.trans_le hhi
  have hD₀ := zero_le_one.trans (localCost_ge (by positivity : 0 ≤ 2*hi) hK)
  have hF₀ := (timeCost_pos ha hB.le (by positivity : 0 ≤ 2*hi) hK).le
  obtain ⟨cA,CA,hcA,hCA,h⟩ := OldFlow.physical_next ha hu s hp hlo hhi hκ hD₀ hF₀
  refine ⟨cA,CA,6*B,hcA,hCA,by positivity,?_⟩
  intro d c C τ c₀ C₀ c₁ m D hd h₁ h₂ h₃ h₄ h₅ hc hC ht ht' h₀ hC₀ hc₁ hm hD
  filter_upwards [h hd h₁ h₂ h₃ h₄ h₅ hc hC ht ht' h₀ (by positivity : 0 ≤ 2+2*B)
      (zero_le_one.trans hD),
    stage_late hd ha hu hc hC ht ht' h₀,
    eventually_all_L (late_tests (K := K) ha hu hp hlo hi hB.le hb hL hc hC hC₀ hm h₀ hc₁ ht.le),
    eventually_all_L (splice_tests ha hu hp hB.le hb hL hD)]
    with b hrow hclock hlate hsplice
  intro i y hy f hf
  obtain ⟨huniq,hnext⟩ := hrow i y hy f hf
  refine ⟨huniq,?_⟩
  intro a μ M J H₀ Z u U V F Wb θ O l v lam S I W hcross hw hj hpos
    A hjoin hU hdif hslow hg hlocal hθ hres hs₁ hs₂ h₉ hhigh hcont hr hr' hM hgrad
  obtain ⟨ha₀,hH,hL'⟩ := hclock i y hy f (by rw [h₁,h₂]; exact hf) a hcross
  have haT := hcross.1.2
  have hfreq := stage_frequency hy ha₀.le f
  obtain ⟨hu',hh',hearly,hsize⟩ := hsplice i ha₀.le haT (hlo.trans_le hf.1)
    hL'.rescale hfreq A hjoin hU hdif hslow hg hs₁ hs₂ h₉ hhigh hcont hr hr' hM hgrad
  have heq := splice_right hjoin (T b)
  obtain ⟨hgraph,hvar,_⟩ := hlate i O haT hf hw hj (one_le_H b i) hH hL'
    hfreq A heq hU hs₂ hθ hres hlocal
  exact ⟨hu',hh',hnext hcross hw hj hpos
    (fun t hmem => (hu'.smooth t hmem).of_le (by norm_num)) hu'.unit hu'.core
    hu'.gradient hcont A (heq.trans hU) hearly hsize hgraph hvar⟩

end GsqgSingular.MovingProfile
end
