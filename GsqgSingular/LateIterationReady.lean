/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationSelected
public import GsqgSingular.LateIterationSafety
public import GsqgSingular.LateGraphFinite

@[expose] public section

/-!
# Common thresholds with a preselected inverse

The solver constant is fixed before the high order trace table.
The cap and Lipschitz constant may be chosen later.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open Propagator Hyperplane WeightedStep MeasureTheory
open StripTimes PacketBudget
open Band (density Scales)

variable {E α ε R H M Q C l d Lf : ℝ} {φ χ : ℝ → ℝ}
  [IsProbabilityMeasure (density φ)] {m b c : ℕ}
  (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
  (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
  (hχ : GraphKernel.Window χ)

theorem ready (E C : ℝ) (b c : ℕ) (hH : 0 ≤ H) (hM : 0 < M) :
    ∃ (B : ℕ → ℝ) (t : ℝ) (n : ℕ),
      (∀ i, 0 < B i) ∧ 0 < t ∧
      ∀ {Lf d : ℝ}, 0 ≤ Lf → 0 < d →
      ∀ᶠ l : ℝ in atTop, ∀ D : Motion (nextScale l) E,
        D.f ∈ Icc (tunedRange w σ).lo (tunedRange w σ).hi → d ≤ D.c₀ →
        D.Standard w hm hp b c H M (Motion.price φ α m C) B t n ∧
        JetBudget (D.stretch α b c) m ((nextScale l)^ballPower α m / 128) ∧
        ∀ {U Y F}, ∀ p : D.Solver w σ m b c C U Y F,
          ∀ (N : Packet α ε m b c D H M → Packet α ε m b c D H M)
            (r : InitialRow α ε m b c D H M),
          (D.clock α b c).Y (observation w σ m) r.f ≤ (nextScale l)^(-2*ballPower α m) →
          (p.scheme hm hp hχ H M N).LipschitzOnBall (observation w σ m) r
            (Lf / nextScale l) ((nextScale l)^(-ballPower α m)) →
          Controlled (p.scheme hm hp hχ H M N) (observation w σ m) r (ballPower α m)
            (updateCost M (Motion.factor (B m) (Motion.price φ α m C)) l) := by
  have hc := Motion.price_nonneg φ α m C
  obtain ⟨B,t,n,hB,ht,hsel⟩ := LateGraph.Range.standard (E := E) w hm hp b c
    (tunedRange w σ) hH hM hc
  refine ⟨B,t,n,hB,ht,?_⟩
  intro Lf d hF hd
  have hr := (tunedRange w σ).pos.le.trans (tunedRange w σ).upper
  have hp' := Motion.factor_nonneg (hB m).le (Motion.price_nonneg φ α m C)
  filter_upwards [hsel,safety hd hr (le_refl (0:ℝ)) α E b c 0 m,
    small_cost w.lower w.upper (ballPower_ge α m) hM.le hp' hF n] with l h hs hcost
  intro D hf hδ
  have s := h D hf
  refine ⟨s,(hs D hδ hf.2).1,?_⟩
  intro U Y F p N r hi hn
  exact p.selected_bound hm hp hχ N s r hF hcost.1 hcost.2.1 hcost.2.2 hi hn

end GsqgSingular.LateIteration

