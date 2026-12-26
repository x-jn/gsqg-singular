/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileDiscrepancy
public import GsqgSingular.LateProfileRegular
public import GsqgSingular.MovingProfileDefect

@[expose] public section

/-!
# The central copy with the unmasked physical winds

The old field is read from its stream function and the younger
field is the velocity of a single copy of the profile. These are
the winds used in the physical error on the plane.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2100000
set_option maxRecDepth 8000
open Set Filter MeasureTheory
open scoped ContDiff
namespace GsqgSingular.LateProfile.Lattice
open Horizontal Horizontal.Capped LateGraph LateIteration
open PacketBudget (radius mass rounds cap)
open StripTimes (q)
open GraphLevel (Event signedDensity scalarPath bands slice)
open TimeChange (clock)
open MovingProfile (fullResidual)
open GraphLevel.Estimates (Bounded domain rescale)

variable {α e H C M c ρ B A : ℝ} {m : ℕ} {φ : ℝ → ℝ}

theorem full_defect {k : ℕ}
    (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H) (hM : 0 < M) (hC : 1 ≤ C)
    (hc : 0 < c) (hρ : 0 < ρ) (hφ : Band.Bump e φ)
    (he : 0 < e) (he' : e ≤ 1/10) (hA : 0 < A) (hB : 0 ≤ B)
    (E : ℝ) (hm : k+1 ≤ m) :
    ∀ᶠ l : ℝ in atTop,
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
      {P : Moving} {G : Grid} {a T F c₀ : ℝ}
      {b : Event → ℝ} {ν lam χ β : ℝ → ℝ}
      {O : ℝ → PreparedOld.Input α C l} {θ : Path} {hK : 0 ≤ cap M l}
      (Y : Observation (VerticalJet.domain e) m V)
      (S : Scheme P G (VerticalJet.domain e) m hK (radius α 30 l))
      (r : Row P G (cap M l) (VerticalJet.domain e) m),
      let I := Icc a T
      let σ := clock T ν
      let N := rounds (mass M l)
      let Δ := radius α 30 l
      let d := radius α 20 l
      let p := signedDensity φ
      let Z := displaced S r σ b N
      let W := scalarPath p lam (Plane.copy (G.period/2) Z b)
      let κ := EarlyKernel.Gd α d
      let Ψb := fun t => PreparedOld.stream M H (lam t) (O t)
      let Ψ := fun t => Forcing.stream α d (Ψb t) (θ t)
      halfPeriod H l ≤ G.period/2 →
      a < T → TimeChange.Change a T ν → ContinuousOn ν I →
      (∀ t ∈ I, |ν t| ≤ q l ^ A) → (∀ t ∈ I, |lam t| ≤ q l ^ A) →
      (∀ t ∈ I, c ≤ lam t) → ContDiffOn ℝ 1 lam I →
      (∀ t ∈ I, HasDerivWithinAt lam (-2*χ t*lam t) I t) →
      (∀ t ∈ I, Integrable (θ t)) → (∀ t ∈ I, PreparedYoung.confined (q l ^ E) (θ t)) →
      GraphLevel.Admissible e I p Z → GraphLevel.Admissible e I p b →
      (∀ t ∈ I, Thin e Z t ∧ Bounded (domain e) (k+2) B (rescale Z t (lam t))) →
      (∀ t ∈ I, Thin e b t ∧ Bounded (domain e) (k+2) B (rescale b t (lam t))) →
      (∀ t ∈ I, GraphLevel.GraphEquation I e κ p lam b t (ν t) (β t) (Ψb t)) →
      ∀ hs : MapsTo σ I (Icc P.a 0),
      (∀ t, ∀ ht : t ∈ I, S.scale.lam ⟨σ t,hs ht⟩ = lam t) →
      ρ ≤ P.base → P.r₀ ≤ 1 → 2^m * P.workCost m ≤ q l ^ A →
      (∀ t ∈ I, Primitive.Localized (G.period/2) (Primitive.radius Δ 0)
        (slice (sheet σ r.u) t) e) →
      (∀ i < N, CutBound G Δ (i+1) m (cap M l) P.base F c₀) →
      (∀ i ≤ N, (S.run r i).Derivatives) →
      (∀ i < N, ∀ j, P.TimeDeriv (coeff (S.V (S.run r i).f) j)
        (coeff (S.rhs (S.run r i).f) j)) →
      (∀ i ≤ N, P.Y Y (S.run r i).f ≤ (1/2:ℝ)^i) →
      (∀ t, ∀ ht : t ∈ I, ExactSource S r σ ν b N t ⟨σ t,hs ht⟩ κ p
        (lam t) (β t) (Ψ t) (Ψb t)) →
      (∀ t ∈ I, ContDiff ℝ k (defect I (ν t)
        (EarlyProfile.affine χ β t + PreparedOld.speed M H (lam t) (O t) +
          PreparedYoung.velocity α d (θ t)) (EarlyKernel.Kd α d (W t)) W t)) ∧
        fullResidual α l a T M C H ν lam χ β O θ W k ∧
        ∀ t ∈ I, CompactTail I (radius α 40 l) W (scalarPath p lam b) t := by
  filter_upwards [active_error (k := k) ha hu hH hM hc hρ hφ he he' hA hB E hm,
    PreparedOld.stream_shape ha hu hH hM hC] with l herr hshape
  intro V _ _ P G a T F c₀ b ν lam χ β O θ hK Y S r I σ N Δ d p Z W κ Ψb Ψ
    hP haT hn hν hv hL hl hl' hdl hθ hθ' hZ hb hZj hbj heq hs hFreq hr h₀ hcst
    hloc hcut hd hD hy hsource
  have h (t : ℝ) (ht : t ∈ I) :=
    herr (t := t) (a := a) (T := T) (χ := χ t) (β := β t) (b := b) (ν := ν)
      (σ := σ) (lam := lam) (O := EarlyProfile.affine χ β t + PreparedOld.speed M H (lam t) (O t))
      (Ψb := Ψb t) (ϑ := θ t) (s := ⟨σ t,hs ht⟩) Y S r
      hP haT ht (hn.pos _ ht).ne' (hv t ht) (hL t ht) hl hl' (hdl t ht) (hθ t ht) (hθ' t ht)
      (fun z _ _ => (hshape (O t) (lam t) (hc.trans_le (hl t ht))).1.differentiable
        (by simp) z)
      (fun _ _ _ => rfl) hZ hb (fun j hj => (hZj j hj).1)
      (fun j hj => (hbj j hj).1) (hZj t ht).2
      (hbj t ht).2 (heq t ht) hs rfl hn.derivative hν
      (hFreq t ht) hr h₀ hcst hloc hcut hd hD hy (hsource t ht)
  exact ⟨fun t ht => (h t ht).1,fun t ht => (h t ht).2.1,fun t ht => (h t ht).2.2⟩

theorem overlap {K Δ B c : ℝ} {N : ℕ} {hK : 0 ≤ K} {P : Moving} {G : Grid}
    (S : Scheme P G (VerticalJet.domain e) m hK Δ)
    (r : Row P G K (VerticalJet.domain e) m)
    {I : Set ℝ} {σ : ℝ → ℝ} {b : Event → ℝ}
    (hΔ : 0 < Δ) (hG : Primitive.edge Δ N < G.period/2)
    (hs : MapsTo σ I (Icc P.a 0))
    (h₀ : ∀ t ∈ I, Primitive.Localized (G.period/2) (Primitive.radius Δ 0)
      (slice (sheet σ r.u) t) e)
    (hη : ∀ i < N, CutBound G Δ (i+1) m K P.base B c) :
    Plane.Overlap e I (Primitive.radius Δ N) (G.period/2) (displaced S r σ b N) b := by
  exact Primitive.packet_overlap (u := fun i => sheet σ (S.run r i).u)
    (v := fun i => sheet σ (S.V (S.run r i).f)) (η := eta G Δ) b hΔ hG
    (fun _ _ _ hx ho => eta_zero hΔ hx ho) h₀
    (fun _ ht => period σ _ (hs ht))
    (fun i hi _ ht x y _ => step S r σ (hs ht) (hη i hi) x y)

end GsqgSingular.LateProfile.Lattice
