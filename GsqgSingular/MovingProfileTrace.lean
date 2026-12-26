/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileJoined
public import GsqgSingular.MovingProfileLate
public import GsqgSingular.LateProfileTrial
public import GsqgSingular.GraphLevelBoundedStep

@[expose] public section

/-!
# Late trace in the measured trial

The unmasked old velocity is compared at the observation time.
The graph is only needed on its physical late interval, whereas the
slow solution extends across the whole row.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open EarlyEnergy (Parameters FrameData youngPath)
open TrialUpdate (Domain)
open TimeChange (freq longitudinal transverse)
open PacketBudget (radius mass boxSize)
open GraphLevel (signedDensity scalarPath Admissible Event)
open GraphLevel.Estimates (domain rescale Bounded)
open LateProfile (defect Thin graphDot)
open LateProfile.Plane (copy Overlap admissible rescaled_bound rate late_mem)
open EarlyProfile (affine)
open EarlyKernel (Kd)
open GlobalEnergy (shifted)

variable {e β Q₀ C₀ : ℝ} {φ : ℝ → ℝ} {l : ℕ}

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000 in
theorem late_trace (a : Parameters) (hl : a.C = l) (hl' : 0 < l)
    (hβ : 1 ≤ β) (hQ : 0 ≤ Q₀) (hC₀ : 1 ≤ C₀)
    (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
    ∀ {first c B cmin r P Bt : ℝ} {n : ℕ} {cap : ℕ → ℝ}
      {x : Domain a.α b first c a.H cap} {p : Stage b}
      {F : FrameData (a.tune 8) a.H a.lo a.hi (L b i)}
      {O : ℝ → PreparedOld.Input a.α C₀ (L b i)}
      {Wb : Path} {Z Zb : Event → ℝ},
      let θ := TrialYoung.movingData a.lower a.upper.le B n i x p
      let lam := TimeChange.freq F.f (T b) p.F.g
      let I := Icc F.S (T b)
      let v := p.speed a.α i
      let χ := longitudinal p.F
      let χ' := transverse p.F
      let U := scalarPath (signedDensity φ) lam (copy P Z Zb)
      i ≤ n → F.Fitted p → F.S < T b →
      EqOn Wb (scalarPath (signedDensity φ) lam Zb) I →
      Admissible e I (signedDensity φ) Z → Admissible e I (signedDensity φ) Zb →
      Overlap e I r P Z Zb → r < P →
      ContDiffOn ℝ 1 lam I → ContinuousOn χ I →
      (∀ t ∈ I, HasDerivWithinAt lam (-2*χ t*lam t) I t) →
      0 < cmin → (∀ t ∈ I, cmin ≤ lam t) →
      r < cmin * radius a.α 40 (L b i) → 2 ≤ radius a.α 40 (L b i) →
      0 ≤ Bt → graphJets e Q₀ Bt F.S (T b) lam Z → graphJets e Q₀ Bt F.S (T b) lam Zb →
      fullRegular a.α (L b i) F.S (T b) a.C C₀ a.H v lam χ χ' O θ U →
      fullResidual a.α (L b i) F.S (T b) a.C C₀ a.H v lam χ χ' O θ U 6 →
      LateTrace a B β n l i x p F O Wb U := by
  filter_upwards [LateProfile.Trial.packet a.lower a.upper h he he' hQ hl',
    LateProfile.Trial.finite_field a.lower hβ h he he' hQ,
    eventually_all_L (PreparedOld.field_bands a.lower a.upper (zero_le_one.trans a.strain)
      (zero_lt_one.trans_le a.mass) hC₀ a.positive),
    eventually_all_L (FrameData.frequencies_full (a.tune 8) a.H a.hi a.positive)]
    with b hp hf hs hr
  intro i first c B cmin r P Bt n cap x p F O Wb Z Zb θ lam I v χ χ' U hi hfit
    hat heq A Ab hO hP hlam hχ hd hmin hfr hR hR' hBt hg hb hreg hres
  have hj := LateProfile.Plane.shifted_pair (m := 6) h A Ab hO hP hat hlam hχ hd hQ
    (fun t ht => (hg t ht).2.1) (fun t ht => (hb t ht).2.1) hBt
    (fun t ht => (hg t ht).2.2) (fun t ht => (hb t ht).2.2)
  refine ⟨hj.2.2.1,?_,?_⟩
  · intro t ht
    have hmem := late_mem F.S (T b) ht
    unfold TrialChoice.finiteField
    rw [heq hmem]
    exact hf i ht A Ab hO hP hmin (hfr _ hmem) hR hR'
      (hg _ hmem).1 (hb _ hmem).1 ((hg _ hmem).2.1.truncate (by decide))
      ((hb _ hmem).2.1.truncate (by decide))
  intro t ht hclose
  let s := t+F.S
  have hmem : s ∈ I := late_mem F.S (T b) ht
  have hm : s ∈ Icc 0 F.T := by rw [hfit.time]; exact ⟨F.time.1.trans hmem.1,hmem.2⟩
  have hl' : F.lam s = lam s := by
    rw [FrameData.lam,hfit.stretch,hfit.time]
  have hFreq := hr i F s hm
  rw [hl'] at hFreq
  have hU := ((hs i (O s) (lam s) hFreq.1 hFreq.2).1).of_le
    (show ((6:ℕ):ℕ∞ω) ≤ ∞ by simp)
  have hc := (admissible hO hP A Ab)
  have hth := LateProfile.Plane.thin P (hg s hmem).1 (hb s hmem).1
  have hbd := rescaled_bound hO hP hmem ((hg s hmem).2.1.truncate (show 7 ≤ 9 by decide))
    ((hb s hmem).2.1.truncate (show 7 ≤ 9 by decide))
  refine hp i (z := x) (p := p) (E := B) (lam := lam) F.time.1 ht hi
    hc hth hbd hU ?_ (hreg _ hmem) ?_
  · rw [← hl,← hl']
    exact hclose
  · rw [← hl]
    exact hres s hmem

end GsqgSingular.MovingProfile
end
