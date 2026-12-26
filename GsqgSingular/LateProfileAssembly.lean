/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileForcing

@[expose] public section

/-!
# Transfer from finite lattice updates to the physical packet

The count, cap, kernel, forcing and material derivative are specified.
The primitive corrections still have to be selected with the source
norm and regularity bounds in the hypotheses.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology
namespace GsqgSingular.LateProfile
open GraphLevel GraphLevel.Estimates Plane Real PacketBudget StripTimes
open Horizontal (Weights)
open Horizontal.Capped (Grid Space)
open Primitive (graph Localized HorizontalPeriod)

theorem assemble {α H C c ρ e A B : ℝ} {φ : ℝ → ℝ}
    (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H) (hC : 0 < C)
    (hc : 0 < c) (hρ : 0 < ρ) (hφ : Band.Bump e φ)
    (he : 0 < e) (he' : e ≤ 1/10) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (E : ℝ) (m n : ℕ) (horder : m+1 ≤ n) :
    ∀ᶠ l : ℝ in atTop,
    ∀ {T : Type*} [TopologicalSpace T] [CompactSpace T]
      {N : ℕ} {Δ d R P a j t ν χ β : ℝ}
      {η : ℕ → ℝ → ℝ} {u v D : ℕ → Event → ℝ} {b : Event → ℝ}
      {F L J : ℕ → Field} {Ψb ϑ : Field} {O : Point → Point} {lam : ℝ → ℝ}
      {G : Grid} {V : Weights T} {τ : T}
      {X : ℕ → Space G (ENNReal.ofReal (mass C l ^ 2)) V (Horizontal.VerticalJet.domain e) n},
    let I := Icc a j
    let Z := graph b (u N)
    let K := EarlyKernel.Gd α d
    let p := signedDensity φ
    let Ψ := Forcing.stream α d Ψb ϑ
    let W := scalarPath p lam (copy P Z b)
    let Wb := scalarPath p lam b
    N = rounds (mass C l) → Δ = radius α 30 l → d = radius α 20 l →
    R = radius α 40 l → halfPeriod H l ≤ P →
    a < j → t ∈ I → ν ≠ 0 → |ν| ≤ q l ^ A → |lam t| ≤ q l ^ A →
    (∀ s ∈ I, c ≤ lam s) → ContDiffOn ℝ 1 lam I →
    HasDerivWithinAt lam (-2*χ*lam t) I t →
    Integrable ϑ → PreparedYoung.confined (q l ^ E) ϑ →
    (∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 → DifferentiableAt ℝ Ψb z) →
    (∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 →
      O z = (2*χ*z.1 + β*z.2,0) + Synthesis.rotatedGradient Ψb z) →
    Admissible e I p Z → Admissible e I p b →
    (∀ s ∈ I, Thin e Z s) → (∀ s ∈ I, Thin e b s) →
    Bounded (domain e) (m+2) B (rescale Z t (lam t)) →
    Bounded (domain e) (m+2) B (rescale b t (lam t)) →
    GraphEquation I e K p lam b t ν β Ψb →
    (∀ i ≤ N, ∀ x, |x| ≤ P → Primitive.radius Δ i ≤ |x| → η i x = 0) →
    (∀ i < N, ∀ x, |x| ≤ P → |x| ≤ Primitive.edge Δ i → η (i+1) x = 1) →
    (∀ s ∈ I, Localized P (Primitive.radius Δ 0) (slice (u 0) s) e) →
    (∀ i ≤ N, ∀ s ∈ I, HorizontalPeriod P (u i) s e) →
    (∀ i < N, ∀ s ∈ I, ∀ x, ∀ y ∈ bands e,
      u (i+1) ((s,x),y) = u i ((s,x),y) + η (i+1) x * v i ((s,x),y)) →
    (∀ i ≤ N, ∀ x, ∀ y ∈ bands e,
      ∀ s ∈ I,
      HasDerivWithinAt (fun q => u i ((q,x),y)) (D i ((s,x),y)) I s) →
    (∀ i < N, ∀ x, ∀ y ∈ bands e, HasDerivWithinAt (fun s => v i ((s,x),y))
      (ν*(lam t)*(L i (x,y) + J i (x,y))) I t) →
    (∀ x, |x| ≤ P → ∀ y ∈ bands e,
      F 0 (x,y) = Primitive.error K p (lam t) ν β (slice (graph b (u 0)) t) (slice b t) Ψ Ψb (slice (D 0) t) (x,y)) →
    (∀ i < N, ∀ x, |x| ≤ P → ∀ y ∈ bands e,
      F (i+1) (x,y) = Primitive.source K p (lam t) ν β (slice (graph b (u (i+1))) t) (slice b t) Ψ Ψb (x,y) -
        Primitive.source K p (lam t) ν β (slice (graph b (u i)) t) (slice b t) Ψ Ψb (x,y) -
        η (i+1) x * L i (x,y)) →
    (∀ y ∈ bands e, ∀ s ∈ I, Differentiable ℝ (fun x => u N ((s,x),y))) →
    (∀ y ∈ bands e, ∀ s ∈ I, Differentiable ℝ (fun x => D N ((s,x),y))) →
    (∀ y ∈ bands e, ContinuousOn
      (fun z : ℝ × ℝ => D N ((z.2,z.1),y)) (univ ×ˢ I)) →
    (∀ y ∈ bands e, ContinuousOn
      (fun z : ℝ × ℝ => deriv (fun x => D N ((z.2,x),y)) z.1) (univ ×ˢ I)) →
    V.ω τ = 1 → ρ/2 ≤ V.ρ τ →
    (∀ i ≤ N, 2^n * V.w τ * ‖X i‖ ≤ q l ^ A * (1/2:ℝ)^i) →
    (∀ i ≤ N, Lattice.Realizes (X i) τ (F i)) →
    (∀ i < N, Lattice.Realizes (Lattice.low (mass C l ^ 2) (X i)) τ (J i)) →
    (∀ i < N, Bounded (domain e) n (q l ^ A) (fun z => η (i+1) z.1)) →
    let err := defect I ν (O + PreparedYoung.velocity α d ϑ) (EarlyKernel.Kd α d (W t)) W t
    ContDiff ℝ m err ∧ (∀ k ≤ m, ∀ z, ‖iteratedFDeriv ℝ k err z‖ ≤ exp (-2000*mass C l)) ∧
      GlobalEnergy.SupBound 1 m err (exp (-2000*mass C l)) ∧
      (∀ z, (W t-Wb t) z ≠ 0 → ‖z‖ ≤ R) ∧
      ∀ k : ℕ, ∀ z : Point, R ≤ |z.1| →
        iteratedFDeriv ℝ k ((W-Wb) t) z = 0 ∧
        iteratedFDeriv ℝ k (fun x => derivWithin (fun s => (W-Wb) s x) I t) z = 0 := by
  filter_upwards [packet_room ha hu hH hC.le hc A E,
    projection_room (A := A) hC hρ n,packet_error hφ he he' hA hB hC m]
    with l hr hcost herr
  intro T _ _ N Δ d R P a j t ν χ β η u v D b F L J Ψb ϑ O lam G V τ X I Z K p Ψ W Wb
    hN hΔ hd hR hP haj ht hν hν' hl' hl₀ hl hldt hϑ hs hΨb hO hZ hb hz hb'
    hZreg hbreg heq hη hη' h₀ hper hstep hD hv hF hf hux hdx hc' hj hω hρ'
    hX hX' hJ hηreg err
  obtain ⟨hd₁,hR₂,hΔp,hy,hLd,hin,hout,hedge,hconf⟩ := hr hN hΔ hd hR hP hl'
  have hdp := zero_lt_one.trans_le hd₁
  have hsp := (Primitive.radius_le_edge hΔp N).trans_lt hedge
  have hlp := (hc.trans_le (hl₀ t ht)).ne'
  have hi := uniqueDiffOn_Icc haj
  have hn : Normalized e p := normalized hφ he'
  have hK : StripKernel K := Forcing.kernel ha hu d
  have hKr : Plane.Range K d := Forcing.range α hdp
  have hΨ (z : Point) (h₁ : 3/4 < |z.2|) (h₂ : |z.2| < 5/4) :
      DifferentiableAt ℝ Ψ z := Forcing.stream_diff α hd₁ hϑ (hΨb z h₁ h₂)
  have hsmall : Δ/8 ≤ Primitive.radius Δ 0 := by
    unfold Primitive.radius
    rw [Nat.cast_zero]
    linarith only [hΔp]
  have ho : AgreeOuter e t (lam t) (Primitive.radius Δ 0) b Ψ Ψb :=
    Forcing.supported α hd₁ hlp hs (hy.trans hsmall)
  have hm : 0 ≤ B * |(lam t)⁻¹| := mul_nonneg hB (abs_nonneg _)
  have hM := Forcing.slope hZ ht hlp (by omega : 1 ≤ m+2) hZreg
  have hMb := Forcing.slope hb ht hlp (by omega : 1 ≤ m+2) hbreg
  obtain ⟨hov,hint⟩ := Primitive.finite_equation hi ht hl hlp hν hΔp hdp.le hLd hedge hKr
    hK hn hZ hb hm hM hMb hΨ hΨb heq (fun x hx _ => ho x hx) hη hη' h₀ hper
    hstep hD hv hF hf hux hdx hc' hj
  have hV : EarlyKernel.Kd α d (W t) = GraphLevel.velocity K (W t) :=
    Forcing.physical_kernel ha hu hdp (admissible hov hsp hZ hb) hi hl ht
  have htar := Lattice.projected_total he he' hω (mass_ge hC.le l) hN hcost.1 hρ'
    (Real.rpow_pos_of_pos (q_pos l) A).le (Real.one_le_rpow (q_ge_one l) hA)
    hcost.2 hX hX' hJ hηreg
  have h₁ : AgreeInner e t (lam t) P Z Ψ Ψ := fun _ _ _ _ => rfl
  have h₂ : AgreeOuter e t (lam t) (Primitive.radius Δ N) b Ψ Ψb :=
    fun x hx => ho x ((Primitive.radius_mono hΔp (Nat.zero_le N)).trans_lt hx)
  obtain ⟨hu',hjets,hbound⟩ := herr (V := EarlyKernel.Kd α d (W t))
    (U := O + PreparedYoung.velocity α d ϑ) (D := fderiv ℝ Ψ)
    hZ hb hi hl ht hlp hldt hν' hl' hK hKr hdp.le hov hin hout h₁ h₂ hint heq hm hM hMb
    (fun z h₁ h₂ => (hΨ z h₁ h₂).hasFDerivAt)
    (fun z h₁ h₂ => Forcing.stream_drift α hd₁ hϑ (hΨb z h₁ h₂) (hO z h₁ h₂))
    hZreg hbreg (htar.truncate horder) (fun z _ _ => congrFun hV z)
  exact ⟨hu',hjets,hbound,confined hZ hb hn hov hsp hc (hl₀ t ht) hconf hR₂
    (hz t ht) (hb' t ht) ht,packet_tail hZ hb hn hov hsp hc hl₀ hconf hz hb' ht⟩

end GsqgSingular.LateProfile
