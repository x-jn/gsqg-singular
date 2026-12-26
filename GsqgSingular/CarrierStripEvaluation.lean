/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripWindow
public import GsqgSingular.CarrierStripDiagonal

@[expose] public section

/-!
# Realization by a convergent physical Taylor series

The terminal stretch and full kernel are explicit. For each x the
sum of the multilinear evaluations equals the extracted potential
there, with the cutoff held at its output value for each evaluation.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1700000

namespace Allowance
variable {α ε C : ℝ} {p m : ℕ} {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {P : LateGraph.Moving} {G : Capped.Grid} {K : ℝ} {hK : 0 ≤ K} {Δ : ℝ}
    {s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z} {H : Region α ε P.f φ}

theorem FrozenOutput.converges (h : FrozenOutput P G K m hK Δ s H C)
    (T : Moving.Stretch P) (hT : ∀ t, T.lam t = P.f) (F : KernelData ε m)
    {a : ℝ} (ha : |a| ≤ 1) :
    let u := frozenInput P G K m s.regular p a
    HasSum (fun n => T.Qterm F n (fun _ => u)) (T.Q F u) := by
  intro u
  have hu : ‖T.toPlain u‖ ≤ 1/128 := (h.2 T hT).1 a ha
  exact T.Q_hasSum F (by linarith only [hu])

theorem FrozenOutput.realizes (h : FrozenOutput P G K m hK Δ s H C) (hm : 0 < m) :
    let T := staticStretch P
    ∃ F : KernelData ε m, F.α = α ∧ F.c = GraphKernel.greenConstant α ∧
      F.χ = (fun _ => 1) ∧ F.q = (fun y => (GraphLevel.signedDensity φ y : ℂ)) ∧
      ∀ (t : P.Time) (x : ℝ) (y : domain ε),
        let ev := Capped.observe G (ENNReal.ofReal K) P.W m t x y
        let u := frozenInput P G K m s.regular p (eta G Δ 0 x)
        HasSum (fun n => ev (T.Qterm F n (fun _ => u)))
          (ev (extracted P G K m hK Δ s H)) := by
  intro T
  obtain ⟨Q,hq⟩ := GraphKernel.signed_profileJet H.profile m
  let F := H.data hm hq
  have hT (t) : T.lam t = P.f := rfl
  refine ⟨F,rfl,rfl,rfl,rfl,?_⟩
  intro t x y ev u
  obtain ⟨h₀,h₁⟩ := eta_range G Δ 0 x
  have ha : |eta G Δ 0 x| ≤ 1 := (abs_of_nonneg h₀).trans_le h₁
  have he : ev (extracted P G K m hK Δ s H) = ev (T.Q F u) :=
    (h.2 T hT).2 F rfl rfl rfl rfl t x y
  rw [he]
  exact ev.hasSum (h.converges T hT F ha)

end Allowance
end GsqgSingular.Carrier.Lift
