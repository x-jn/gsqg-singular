/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticExact
public import GsqgSingular.LateAnalyticSafe
public import GsqgSingular.PreparedOldLateFamily
public import GsqgSingular.YoungStripLatePeriodic

@[expose] public section

/-!
# Substitution of the prepared old and periodized young potentials
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open PreparedYoung (packetGrid)
open PacketBudget (radius)

variable {P : Moving} {ε C H l α C₀ ν T D : ℝ} {m : ℕ} {s : P.Time}
    {f v : Packet P ε C H l m} {S : Moving.Stretch P}
    {R : P.Time → PreparedOld.Input α C₀ l}
    {L U : P.Time → ℝ} {E₀ : Packet P ε C H l m → Packet P ε C H l m}

theorem old_difference (h : PreparedOld.Late.Represents P ε C H l m R L U E₀)
    (hf : Safe S f) (hf' : Safe S (f+v))
    (hr : Capped.Hermitian f) (hr' : Capped.Hermitian (f+v)) (hu : ν * U s = 1)
    (x : ℝ) (y : domain ε) :
    PreparedOld.stream C H (L s) (R s) (x/L s,y.val+sample (f+v) s x y) -
      PreparedOld.stream C H (L s) (R s) (x/L s,y.val+sample f s x y) =
      ν * sample (E₀ (f+v) - E₀ f) s x y := by
  have e := h.difference hf'.2 hf.2 hr' hr s x y
  rw [sample_eval (E₀ (f+v) - E₀ f)]
  have he := congrArg Complex.re e
  rw [Complex.ofReal_re] at he
  unfold sample
  rw [YoungStrip.Late.graph_field,YoungStrip.Late.graph_field]
  refine Eq.trans ?_ (congrArg (ν * ·) he.symm)
  rw [← mul_assoc,hu,one_mul]
  rfl


variable {Z : Type*} [TopologicalSpace Z] {a : Z → GsqgSingular.Path}
    {τ : Z → P.Time → Icc 0 T} {Λ V : Z → P.Time → ℝ}
    {g : Z → Packet P ε C H l m → Packet P ε C H l m}

theorem prepared_exterior (h₀ : PreparedOld.Late.Represents P ε C H l m R L U E₀)
    (h₁ : YoungStrip.Late.MovingEstimates P ε α C H l D m a τ Λ V g) (z : Z)
    (hf : Safe S f) (hf' : Safe S (f+v))
    (hr : Capped.Hermitian f) (hr' : Capped.Hermitian (f+v))
    (hL : 0 < L s) (heq : Λ z s = L s) (hu : ν * U s = 1) (hv : ν * V z s = 1) :
    Exterior s (L s) ν E₀ (g z) f v
      (PreparedOld.stream C H (L s) (R s) +
        YoungStrip.Late.repeated (packetGrid H l) (L s)
          (PreparedYoung.potential α (radius α 20 l) (a z (τ z s))))
      (PreparedOld.stream C H (L s) (R s)) := by
  refine exterior_add (old_difference h₀ hf hf' hr hr' hu) ?_
  intro x y
  have h := h₁.graph_repeated z hf'.2 hr' s (heq.symm ▸ hL) hv x y
  rw [heq] at h
  exact h

end GsqgSingular.LateAnalytic
