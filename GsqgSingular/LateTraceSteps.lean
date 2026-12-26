/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceLift
public import GsqgSingular.LateIterationChoice

@[expose] public section

/-!
# The entire sequence of traces of selected primitives

The power is fixed before the packet cap, the number of steps, the
cutoff constants and the varying exterior. In the physical iteration
the source bound retains an additional small scale factor, which we
can drop for this estimate.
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


open Filter LateGraph StripTimes
open GsqgSingular.LateProfile.Lattice (Realizes)
open Band (Scales density)

variable {α ε R Q : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    (m b c : ℕ) (E C : ℝ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)

def StepBudget (n : ℕ) (a l : ℝ) : Prop :=
  ∀ (D : Motion (nextScale l) E),
    D.f ∈ Icc (tunedRange w σ).lo (tunedRange w σ).hi →
    ∀ {U Y F} (p : D.Solver w σ m b c C U Y F) {G : Grid} {K : ℝ}
      (hK : 0 ≤ K) {N : ℕ} (f : ℕ → (D.clock α b c).Paths G K (domain ε) m)
      (v : ℕ → Event → ℝ) (t : ℝ) (A : ℝ), a ≤ A →
    (∀ i < N, (D.clock α b c).Y (observation w σ m) (f i) ≤ (1/2:ℝ)^i) →
    (∀ i < N, Realizes (p.pick hm hp hK (f i)) (D.clock α b c).left (slice (v i) t)) →
    ∀ i < N, Estimates.Bounded (Estimates.domain ε) (n+2)
      (q l^A * (D.clock α b c).re * (1/2:ℝ)^i) (slice (v i) t)

theorem steps :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∀ n, ∀ᶠ l : ℝ in atTop,
      StepBudget w σ m b c E C hm hp n (a n) l := by
  choose d hd using (fun n : ℕ =>
    Motion.traces_eventually w σ m b c E C (n+2) (n+2) hm hp)
  refine ⟨fun n => orderCost (d n) n,fun n => orderCost_pos _ _,?_⟩
  intro n
  filter_upwards [hd n,tendsto_q.eventually_ge_atTop 4] with l ht hq
  intro D hD U Y F p G K hK N f v t A hA hcost hv i hi
  obtain ⟨x,hx⟩ := ht D hD p (p.picked hm hp hK (f i)) (p.pick_coeff hm hp hK (f i))
  exact geometric_trace hx (hv i hi) hq hA (hcost i hi)

end GsqgSingular.LateProfile.Initial
