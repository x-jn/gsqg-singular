/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceSignal
public import GsqgSingular.LateTracePrincipal
public import GsqgSingular.WeightedStepClock
public import GsqgSingular.PacketBudgetSource

@[expose] public section

/-!
# A nonvanishing initial datum with estimates at every order

Use the actual principal trajectory and the tuning of the carrier.
The trace exponents are chosen before the rate and the motion.
An affine motion supplies a concrete member of the family.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.LateProfile.Initial
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator
open GraphLevel GraphLevel.ErrorMode

open Hyperplane WeightedStep LateGraph StripTimes Filter
open Band (Scales density)
open Carrier.Principal (InTime primitive ell_realizes)
open FirstScale (duration)
open StripProfile (waveDegree)
open scoped RealInnerProductSpace

variable {α E R ε l c₀ : ℝ} {φ : ℝ → ℝ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    (M : ℕ)

def Launch (D : Motion (nextScale l) E) (a : ℕ → ℝ) : Prop :=
  have _hprob := w.bump.probability
  Tuned (density φ) (α-1) R (scaleMu (nextScale l)) D.f ∧
  ∃ (x y : Band.Space (density φ)) (g : FullGraph (density φ))
    (X : ℝ → FullGraph (density φ)) (u : Jet (domain ε) M) (U : Course ε M D.s),
    ⟪Band.e (density φ),x⟫ = 1 ∧
    Band.Mode (density φ) (α-1) D.f 0 (scaleMu (nextScale l)) x y ∧
    D.schedule.GraphPrincipal σ w.bump.profile zero_le_one (principalProjection x y)
      (modeTerminal x y) g (((nextScale l)^78)⁻¹) X ∧
    X D.s ≠ 0 ∧ (∀ t, w.embed M (U t) = X t) ∧
    ∀ b c : ℕ, let P := D.clock α b c
    InTime P (waveDegree α M ⌈E⌉₊) u U ∧
    ∃ f : Field, (∃ z : Point, z.2 ∈ domain ε ∧ f z ≠ 0) ∧
      (∀ (G : Grid) (K : ℝ≥0∞) (W : Weights P.Time),
        GsqgSingular.LateProfile.Lattice.Realizes (primitive G K W w.width w.thin U)
          P.left f) ∧
      ∀ n : ℕ, Estimates.Bounded (Estimates.domain ε) (n+2) (q l^(a n) * P.re) f

set_option maxHeartbeats 3000000 in
theorem launch (hE : 3 ≤ E) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ᶠ l : ℝ in atTop,
      ∃ f : ℝ, (∃ D : Motion (nextScale l) E, D.f = f ∧ D.c₀ = c₀ ∧
        D.s = -3 * duration c₀ f (nextScale l) ∧
        D.lam = (fun _ => f) ∧ D.B = affineShear (q l)) ∧
        ∀ D : Motion (nextScale l) E, D.f = f → D.c₀ = c₀ → Launch w σ M D a := by
  have hprob := w.bump.probability
  obtain ⟨a,ha,hs⟩ := principal w σ M (waveDegree α M ⌈E⌉₊) E
  refine ⟨a,ha,?_⟩
  intro c₀ hc
  obtain ⟨d,hd,_,ht⟩ := Carrier.Principal.selected w σ
  obtain ⟨_,_,_,_,_,hw⟩ := ht M (p := 1) (B := 1) (ρ := 0) le_rfl le_rfl le_rfl E hc
  filter_upwards [hs,PacketBudget.tendsto_next.eventually hw,
    PacketBudget.tendsto_next.eventually (affine_large σ w.bump.profile hE)] with l hb hv hclock
  obtain ⟨hl,_,_,f,x,y,z,_,_,u,_,hf,hx,hm,_,_,_,_,_,_,_,hg,_,hV⟩ := hv
  let A : Motion (nextScale l) E :=
    ⟨-3 * duration c₀ f (nextScale l),c₀,f,fun _ => f,affineShear (q l),hl,hc,
      hf.pos σ w.bump.profile,hclock hf hc⟩
  refine ⟨f,⟨A,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  intro D hD hc'
  obtain ⟨X,hX,_,U,hU,_,_,_,hP⟩ := hV D hD hc'
  rw [← hD] at hf hm
  have h₀ := zero_lt_one.trans_le hl
  have hz := principal_initial_ne (w := w) (D := D) hX (by positivity)
    (norm_pos_iff.mp ((show 0 < Real.sqrt 2 * d by positivity).trans_le hg))
  refine ⟨hf,x,y,_,X,u,U,hx,hm,hX,hz,hU,?_⟩
  intro b c P
  have htime := (hP b c).1
  let H : Grid := ⟨1,by decide⟩
  let v := (-Complex.I) • U
  have he := ell_realizes w.width w.thin H 0 P.W v P.left
  have hne : w.embed M (U P.left) ≠ 0 :=
    fun h => hz ((hU P.left).symm.trans h)
  refine ⟨htime,_,signal (w := w) (u := U) he hne,
    fun G K W => ell_realizes w.width w.thin G K W v P.left,?_⟩
  intro n
  exact hb n D b c x y hf hx hm hX U (hU P.left)
    (htime.1 P.left (left_mem_Icc.mpr P.early)) H 0 P.W _ _ le_rfl he

end GsqgSingular.LateProfile.Initial
