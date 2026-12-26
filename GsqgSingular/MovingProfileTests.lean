/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileBounded
public import GsqgSingular.MovingProfileTransportClose
public import GsqgSingular.MovingProfilePrescribed

@[expose] public section

/-!
# Physical graph estimates sufficient for the stretching iteration

The zero and first derivatives of the central carrier error, the
physical residual on the cutoff square and the global packet norms
are used separately. The iteration constants precede the choice of
the exterior data, the exponent of the mass parameter and the
trial. The same scalar profile appears in all tests.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open StripTimes PacketBudget TimeChange EarlyKernel
open OldField (strip)
open GraphLevel (signedDensity scalarPath Admissible Event)
open GraphLevel.Estimates (Bounded domain rescale)
open EarlyProfile (affine)
open StripMollify (Slice)
open Real (exp)

variable {α R e lo hi κ B D K c C C₀ c₀ c₁ τ m : ℝ} {φ : ℝ → ℝ}

/-- Only the estimate on the actual support of the centre kernel is
charged to the clock variation bound. -/
def lateResidual (α l a T m : ℝ) (v χ bstar : ℝ → ℝ)
    (V : ℝ → Point → Point) (U F : Path) : Prop :=
  ∀ t ∈ Icc a T, ∀ z : Point, ‖z‖ ≤ radius α 20 l →
    HasDerivWithinAt (fun x => U x z) (F t z) (Icc a T) t ∧
    |F t z + fderiv ℝ (U t) z
      (affine χ bstar t z + V t z + v t • Kd α (radius α 20 l) (U t) z)| ≤ exp (-250*mass m l)

def fields (α m C₀ C l : ℝ) (lam : ℝ → ℝ) (P : ℝ → PreparedOld.Input α C₀ l)
    (θ : Path) : ℝ → Point → Point :=
  fun t => prescribed α m C₀ C l (lam t) (P t) (θ t)

set_option maxHeartbeats 720000 in
theorem late_tests (ha : 1 < α) (hu : α < 2) (hp : Band.Bump e φ)
    (hlo : 0 < lo) (hi : ℝ)
    (hB : 0 ≤ B) (hb : ∀ z, |signedDensity φ z| ≤ B)
    (hL : ∀ z w, |signedDensity φ z-signedDensity φ w| ≤ B*|z-w|)
    (hc : 0 < c) (hC : 1 ≤ C) (hC₀ : 1 ≤ C₀) (hm : 0 < m)
    (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hτ : 0 ≤ τ) :
    ∀ᶠ l : ℝ in atTop, ∀ {a T f H P μ : ℝ} {v g χ b bstar : ℝ → ℝ}
      {Z : Event → ℝ} {u : ℝ → ℂ} {W U F θ : Path}
      (O : ℝ → PreparedOld.Input α C₀ l),
      let lam := TimeChange.freq f T g
      let S := FirstScale.duration c₀ f (nextScale l)
      let I := Icc a T
      a < T → f ∈ Icc lo hi → Band.SmoothWave e φ (α-1) f μ u → Band.JetBound e u 1 K →
      1 ≤ P → H2 a T c C P l χ b bstar → Late a T α C l (q l) S f g b bstar v H →
      ContDiffOn ℝ 1 lam I → Admissible e I (signedDensity φ) Z →
      EqOn W U I → EqOn U (scalarPath (signedDensity φ) lam Z) I →
      (∀ t ∈ I, Slice (U t)) →
      (∀ t ∈ I, Integrable (θ t) ∧ PreparedYoung.size (θ t) ≤ PreparedYoung.sourceMass c₁ l) →
      lateResidual α l a T m v χ bstar (fields α m C₀ C l lam O θ) U F →
      packetLocal α e l a T S f v lam Z u →
      (∀ t ∈ I, clock T v t ∈ Icc (-S) 0 →
        localGraph α e l (localCost (2*hi) K) I lam Z u t (amplitude l f (clock T v t))) ∧
      terminalVariation α l (timeCost α B (2*hi) K) a T τ v W ∧
      ∀ t ∈ I, clock T v t ∈ Icc (-S) 0 → ∀ z, ‖z‖ ≤ radius α 20 l →
        HasDerivWithinAt (fun x => U x z) (F t z) I t ∧
        |F t z| ≤ timeCost α B (2*hi) K * start l * (1+|z.1|) * v t := by
  filter_upwards [eventually_ge_atTop (1:ℝ),perturbation_small ha hu,
    terminal_size h₀ hτ hlo hi,tendsto_q.eventually_ge_atTop (4*C^2/c),
    prescribed_bound ha hu (zero_le_one.trans hC) hm hC₀ hlo h₁ hi,residual_budget hm]
    with l hl he hs hQ hV hcost
  intro a T f H P μ v g χ b bstar Z u W U F θ O lam S I hat hf hw hj
    hP h₂ hlate hlam A hWU hU hslice hθ hres hlocal
  have hl' := zero_lt_one.trans_le hl
  have hl₁ : 1 ≤ nextScale l := Real.one_le_rpow hl (by norm_num)
  have hS : 0 ≤ S := (show 0 ≤ 2*τ*(nextScale l)^40 by positivity).trans (hs.2 _ hf)
  have hfr (t) (ht : t ∈ I) (hwin : clock T v t ∈ Icc (-S) 0) :
      lam t ∈ Icc (lo/2) (2*hi) :=
    terminal_frequency hlate.rescale hS hlo hf hs.1 hlate.coefficients ht hwin
  have hM (t) (ht : t ∈ I) (hwin : clock T v t ∈ Icc (-S) 0) : |lam t| ≤ 2*hi := by
    obtain ⟨hmin,hmax⟩ := hfr t ht hwin
    rwa [abs_of_pos ((half_pos hlo).trans_le hmin)]
  have hr (t) (ht : t ∈ I) := amplitude_range hl' (hlo.trans_le hf.1) hlate.rescale ht
  have hz (t) (ht : t ∈ I) (hwin : clock T v t ∈ Icc (-S) 0) :=
    footprint_of_bound A ht hw.smooth (hlocal _ ht hwin)
  have hF (t) (ht : t ∈ I) (hwin : clock T v t ∈ Icc (-S) 0)
      (z) (hx : ‖z‖ ≤ radius α 20 l) :
      HasDerivWithinAt (fun x => U x z) (F t z) I t ∧
      |F t z| ≤ timeCost α B (2*hi) K * start l * (1+|z.1|) * v t := by
    refine ⟨(hres t ht z hx).1,physical_rate (V := fields α m C₀ C l lam O θ)
      (F := F) ha hu hp hB hb hL hw hj h₂ hlate hc hC hP hl hQ he
      A (uniqueDiffOn_Icc hat) hlam ht hwin (hM _ ht hwin) (hU ht) (hslice _ ht)
      (hr _ ht) (hz _ ht hwin) ?_ (fun x hy => (hres _ ht x hy).2.trans hcost) z hx⟩
    intro y _ hy
    exact hV (O t) (hfr _ ht hwin) (hθ _ ht).1 (hθ _ ht).2 y
      (hy.2.trans (by norm_num))
  refine ⟨?_,terminal_of_rate hlate.rescale (hs.2 _ hf) hWU hF,hF⟩
  intro t ht hw'
  exact (footprint_estimate A.positive A.narrow hw hj hl₁ (hM t ht hw')
    (hr t ht).1 (hz t ht hw')).1

theorem global_tests (ha : 1 < α) (hu : α < 2)
    (hp : Band.Bump e φ) (hB : 0 ≤ B) (hb : ∀ z, |signedDensity φ z| ≤ B)
    (hL : ∀ z w, |signedDensity φ z-signedDensity φ w| ≤ B*|z-w|) (hD : 1 ≤ D) :
    ∀ᶠ l : ℝ in atTop, ∀ {a T f S : ℝ} {v lam : ℝ → ℝ}
      {Z : Event → ℝ} {W U V Wb : Path},
      let I := Icc a T
      a < T → 0 < f → Change a T v → ContDiffOn ℝ 1 lam I →
      Admissible e I (signedDensity φ) Z →
      EqOn W V (Icc 0 a) → EqOn W U I → EqOn U (scalarPath (signedDensity φ) lam Z) I →
      (∀ t ∈ Icc 0 a, ∀ z, |V t z-Wb t z| ≤ epsilon l^2) →
      (∀ t ∈ Icc 0 a, ∀ z : Point, |z.1| ≤ radius α 20 l →
        |Wb t z-strip φ z| ≤ epsilon l^2) →
      globalPacket e D l a T S f v lam Z →
      (∀ t ∈ I, ∀ z, ‖fderiv ℝ (U t) z‖ ≤ 6*B) ∧
      (∀ t ∈ Icc 0 T, clock T v t ≤ -S →
        ∀ z : Point, |z.1| ≤ radius α 20 l → |W t z - strip φ z| ≤ (2+2*B)*epsilon l^2) ∧
      (∀ t ∈ I, ∀ X, size e lam Z t X (D*(epsilon l^2+amplitude l f (clock T v t)))) := by
  filter_upwards [eventually_gt_atTop 0,perturbation_small ha hu,packet_threshold D]
    with l hl he hd
  intro a T f S v lam Z W U V Wb I hat hf h hlam A h₁ h₂ hU hV hWb hg
  refine ⟨?_,fun _ ht => difference_before hp hB hb A hg h₁ (h₂.trans hU)
    hV hWb ht,fun t ht X => (hg.bounds hl hD h ht X).1⟩
  intro t ht z
  rw [hU ht]
  exact hg.gradient hl hf hD h he hd hp A (uniqueDiffOn_Icc hat) hlam hB hb hL ht z

end GsqgSingular.MovingProfile
end
