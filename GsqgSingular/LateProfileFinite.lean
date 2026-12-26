/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileSnapshot

@[expose] public section

/-!
# The equation after finitely many primitive corrections

The hypotheses prescribe the initial source, the chosen linear
solutions and their updates. They contain neither an equation for
the last graph nor a support hypothesis for any corrected source.
-/

noncomputable section
open Set
namespace GsqgSingular.LateProfile.Primitive
open GraphLevel GraphLevel.Estimates Plane

variable {a c t e ν β P d Δ M : ℝ} {N : ℕ}
    {p lam : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {Ψ Ψb : Field}
    {η : ℕ → ℝ → ℝ} {u v D : ℕ → Event → ℝ} {b : Event → ℝ}
    {F A J : ℕ → Field}

theorem finite_equation (hi : UniqueDiffOn ℝ (Icc a c)) (ht : t ∈ Icc a c)
    (hl : ContDiffOn ℝ 1 lam (Icc a c)) (hl' : lam t ≠ 0) (hν : ν ≠ 0)
    (hΔ : 0 < Δ) (hd : 0 ≤ d) (hL : |lam t| * d ≤ Δ/8) (hP : edge Δ N < P)
    (hk : Range K d) (hK : StripKernel K) (hn : Normalized e p)
    (hZ : Admissible e (Icc a c) p (graph b (u N)))
    (hb : Admissible e (Icc a c) p b)
    (hm : 0 ≤ M) (hM : HorizontalBound (Icc a c) e (graph b (u N)) t M)
    (hMb : HorizontalBound (Icc a c) e b t M)
    (hΨ : ∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 → DifferentiableAt ℝ Ψ z)
    (hΨb : ∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 → DifferentiableAt ℝ Ψb z)
    (hslow : GraphEquation (Icc a c) e K p lam b t ν β Ψb)
    (ho : ∀ x, radius Δ 0 < |x| → |x| ≤ P → ∀ y ∈ bands e,
      Ψ (x/(lam t),y+b ((t,x),y)) = Ψb (x/(lam t),y+b ((t,x),y)))
    (hη : ∀ i ≤ N, ∀ x, |x| ≤ P → radius Δ i ≤ |x| → η i x = 0)
    (hη' : ∀ i < N, ∀ x, |x| ≤ P → |x| ≤ edge Δ i → η (i+1) x = 1)
    (h₀ : ∀ s ∈ Icc a c, Localized P (radius Δ 0) (slice (u 0) s) e)
    (hper : ∀ i ≤ N, ∀ s ∈ Icc a c, HorizontalPeriod P (u i) s e)
    (hstep : ∀ i < N, ∀ s ∈ Icc a c, ∀ x, ∀ y ∈ bands e,
      u (i+1) ((s,x),y) = u i ((s,x),y) + η (i+1) x * v i ((s,x),y))
    (hD : ∀ i ≤ N, ∀ x, ∀ y ∈ bands e,
      ∀ s ∈ Icc a c,
      HasDerivWithinAt (fun q => u i ((q,x),y)) (D i ((s,x),y)) (Icc a c) s)
    (hv : ∀ i < N, ∀ x, ∀ y ∈ bands e, HasDerivWithinAt (fun s => v i ((s,x),y))
      (ν*(lam t)*(A i (x,y) + J i (x,y))) (Icc a c) t)
    (hF : ∀ x, |x| ≤ P → ∀ y ∈ bands e,
      F 0 (x,y) = error K p (lam t) ν β (slice (graph b (u 0)) t) (slice b t) Ψ Ψb (slice (D 0) t) (x,y))
    (hf : ∀ i < N, ∀ x, |x| ≤ P → ∀ y ∈ bands e,
      F (i+1) (x,y) = source K p (lam t) ν β (slice (graph b (u (i+1))) t) (slice b t) Ψ Ψb (x,y) -
        source K p (lam t) ν β (slice (graph b (u i)) t) (slice b t) Ψ Ψb (x,y) -
        η (i+1) x * A i (x,y))
    (hux : ∀ y ∈ bands e, ∀ s ∈ Icc a c, Differentiable ℝ (fun x => u N ((s,x),y)))
    (hdx : ∀ y ∈ bands e, ∀ s ∈ Icc a c, Differentiable ℝ (fun x => D N ((s,x),y)))
    (hc : ∀ y ∈ bands e, ContinuousOn
      (fun z : ℝ × ℝ => D N ((z.2,z.1),y)) (univ ×ˢ Icc a c))
    (hj : ∀ y ∈ bands e, ContinuousOn
      (fun z : ℝ × ℝ => deriv (fun x => D N ((z.2,x),y)) z.1) (univ ×ˢ Icc a c)) :
    Overlap e (Icc a c) (radius Δ N) P (graph b (u N)) b ∧
      InteriorEquation P (Icc a c) e K p lam (graph b (u N)) t ν β Ψ
        (differentiated ν (lam t) (total N η F J)) := by
  refine ⟨packet_overlap b hΔ hP hη h₀ (hper N le_rfl) hstep,?_⟩
  have hp : ∀ y, y ∉ bands e → p y = 0 := fun _ hy => hZ.support_bands hy
  have hdisc := discarded hi ht hl' hν hΔ hd hL hP hk hp ho hη hη' h₀
    (fun i h => hper i h t ht) hstep (fun i h x y hy => hD i h x y hy t ht) hv hF hf
  have hbr := bracket_smooth hZ hi hl hn hK ht hl' hm hM hΨ ν β
  have hbrb := bracket_smooth hb hi hl hn hK ht hl' hm hMb hΨb ν β
  have hr := residual ht hl' hν hslow hbr hbrb
    (fun y hy x => hD N le_rfl x y hy) hux hdx hc hj
  exact replace_primitive hr hdisc.2

end GsqgSingular.LateProfile.Primitive
