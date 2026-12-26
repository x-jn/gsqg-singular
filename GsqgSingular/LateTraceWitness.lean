/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceResponse
public import GsqgSingular.LateTraceLaunch
public import GsqgSingular.LateTraceSolver
public import GsqgSingular.WeightedStepClock
public import GsqgSingular.GraphKernelLinear
public import GsqgSingular.PacketBudgetSource

@[expose] public section

/-!
# Nonvacuity of the moving physical trace theorem

These clocks have an explicitly decreasing shear and constant
positive horizontal frequency. The same modal selector gives the
physical estimates on every grid at every derivative order.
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


open Filter LateGraph StripTimes Hyperplane WeightedStep
open Band (Scales density)
open PacketBudget (tendsto_next)
open FirstScale (duration)
open scoped RealInnerProductSpace

variable {α E : ℝ}

set_option maxHeartbeats 2000000 in
theorem trace_witness (ha : 1 < α) (hu : α < 2) (hE : 3 ≤ E) (m : ℕ) (hm : 0 < m) :
    let b := 30*⌈E⌉₊+200
    let c := movingFloor α E m b
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (w : StripProfile α ε φ) (σ : Scales (α-1) R ε),
      have _hprob := w.bump.probability
      ∃ (Q : ℝ) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (C : ℝ) (a : ℕ → ℝ),
        0 < C ∧ ∀ᶠ l : ℝ in atTop,
        ∃ D : Motion (nextScale l) E, D.lam = (fun _ => D.f) ∧
          D.B = affineShear (q l) ∧ D.c₀ = 1 ∧ D.s = -3 * duration 1 D.f (nextScale l) ∧
          Tuned (density φ) (α-1) R (scaleMu (nextScale l)) D.f ∧
          ∃ U Y F, ∃ p : D.Solver w σ m b c C U Y F, Ordered p hm hp a := by
  intro b c
  obtain ⟨R,ε,hε,hs⟩ := Band.scales_exist
    (show α-1 ∈ Ioo (0:ℝ) 1 from ⟨sub_pos.mpr ha,by linarith⟩)
  obtain ⟨φ,hφ⟩ := Band.bump_exists hε
  have σ := hs ε hε le_rfl
  have w : StripProfile α ε φ := ⟨ha,hu,hφ,σ.pos,σ.thin⟩
  have hprob := w.bump.probability
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet w.bump m
  have hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q := hQ
  obtain ⟨C,hC,hsolve⟩ := Motion.solver_eventually w σ m b c E le_rfl le_rfl
  obtain ⟨a,ht⟩ := orders w σ m b c E C hm hp
  refine ⟨R,ε,φ,w,σ,Q,hp,C,a,hC,?_⟩
  filter_upwards [ht,tendsto_next.eventually hsolve,tendsto_next.eventually_ge_atTop 1,
    tendsto_next.eventually (affine_wave σ w.bump.profile hE)] with l h hs' hL hw
  obtain ⟨f,_,_,hf,_,_,_,hclock⟩ := hw
  let D : Motion (nextScale l) E :=
    ⟨-3 * duration 1 f (nextScale l),1,f,fun _ => f,affineShear (q l),hL,
      ⟨zero_lt_one,le_rfl⟩,hf.pos σ w.bump.profile,hclock 1 ⟨zero_lt_one,le_rfl⟩⟩
  obtain ⟨U,Y,hpick⟩ := hs' hf
  obtain ⟨F,p⟩ := hpick D rfl
  exact ⟨D,rfl,rfl,rfl,rfl,hf,U,Y,F,p,h D ⟨hf.lower,hf.upper⟩ p⟩

set_option maxHeartbeats 3000000 in
/-- A single tuning realizes the principal and response estimates.
The parameters of the inverse and the tables are fixed prior to
choosing a clock. The first existence quantifier over motions
ensures that the universal assertion has a nonempty domain. -/
theorem prepared (ha : 1 < α) (hu : α < 2) (hE : 3 ≤ E)
    (M m : ℕ) (hm : 0 < m) :
    let b := 30*⌈E⌉₊+200
    let c := movingFloor α E m b
    let i := StripProfile.waveDegree α M ⌈E⌉₊
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (w : StripProfile α ε φ) (σ : Scales (α-1) R ε),
      have _hprob := w.bump.probability
      ∃ (Q : ℝ) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
        (C : ℝ) (a d s : ℕ → ℝ), 0 < C ∧ (∀ n, 0 < a n) ∧
        ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ᶠ l : ℝ in atTop,
          (∀ n, SeedBudget w σ M i E n (a n) l ∧ StepBudget w σ m b c E C hm hp n (a n) l) ∧
          ∃ f U Y, (∃ D : Motion (nextScale l) E, D.f = f ∧ D.c₀ = c₀) ∧
            ∀ D : Motion (nextScale l) E, D.f = f → D.c₀ = c₀ →
              Launch w σ M D s ∧ ∃ F, ∃ p : D.Solver w σ m b c C U Y F, Ordered p hm hp d := by
  intro b c i
  obtain ⟨R,ε,hε,hs⟩ := Band.scales_exist
    (show α-1 ∈ Ioo (0:ℝ) 1 from ⟨sub_pos.mpr ha,by linarith⟩)
  obtain ⟨φ,hφ⟩ := Band.bump_exists hε
  have σ := hs ε hε le_rfl
  have w : StripProfile α ε φ := ⟨ha,hu,hφ,σ.pos,σ.thin⟩
  have hprob := w.bump.probability
  obtain ⟨Q,hp,C,a,hC,ha',ht⟩ := selected_table w σ (E := E) (b := b) (c := c)
    M i hm le_rfl le_rfl
  obtain ⟨d,hord⟩ := orders w σ m b c E C hm hp
  obtain ⟨s,_,hstart⟩ := launch w σ M hE
  refine ⟨R,ε,φ,w,σ,Q,hp,C,a,d,s,hC,ha',?_⟩
  intro c₀ hc
  filter_upwards [ht,hord,hstart c₀ hc] with l hv hd hL
  obtain ⟨f,⟨A,hf,hA,_⟩,hg⟩ := hL
  have htune : Tuned (density φ) (α-1) R (scaleMu (nextScale l)) f := by
    rw [← hf]
    exact (hg A hf hA).1
  obtain ⟨U,Y,hpick⟩ := hv.2.2 htune
  refine ⟨hv.1,f,U,Y,⟨A,hf,hA⟩,?_⟩
  intro D hD hc'
  obtain ⟨F,p⟩ := hpick D hD
  rw [← hD] at htune
  exact ⟨hg D hD hc',F,p,hd D ⟨htune.lower,htune.upper⟩ p⟩

end GsqgSingular.LateProfile.Initial
