module

public import GsqgSingular.PropagatorGraphSpace

@[expose] public section

/-! # Identification with the evolved graph integrands -/

noncomputable section
namespace GsqgSingular.Propagator

open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Probe GraphNorm Moving Observation)
open scoped ENNReal

variable {a : ℝ} {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {W : Weights (Icc a 0)} {K : ℝ≥0∞} {k : ℝ}
    (ι : Jet E M →L[ℝ] Y)

theorem graphMode_eq (Z : GraphNorm W E M H) (ρ v : ℝ → ℝ) (w : ℕ → ℝ → ℝ)
    (u : C(Icc a 0,Jet E M))
    (he : ∀ t : Icc a 0, Z.energy.point (height K k) k u t =
      Real.exp (ρ t * |k|) * vFactor M |k| * ‖ι (u t)‖ / v t)
    (hj : ∀ j (t : Icc a 0), (Z.jet j).point (height K k) k u t =
      Real.exp (ρ t * |k|) * horizontal M |k| j * ‖component E M j (u t)‖ / w j t) :
    graphMode Z K k u = graphIntegrand ι Z.L ρ v w k u := by
  have hv : Z.energy.value (height K k) k u = graphEnergy ι ρ v k u :=
    congrArg sSup (congrArg range (funext he))
  rw [graphMode,graphIntegrand,hv]
  exact congrArg (_ + ·) (Finset.sum_congr rfl
    (fun j _ => congrArg sSup (congrArg range (funext (hj j)))))

theorem moving_graphMode (P : Moving) (O : Observation E M H)
    (he : ∀ x, Real.sqrt 2 * ‖ι x‖ = ‖O.embed x‖)
    (hk : height K k = |k|) (u : C(P.Time,Jet E M)) :
    graphMode (P.Z O) K k u = graphIntegrand ι P.L P.radius P.v P.w k u := by
  refine graphMode_eq ι (P.Z O) P.radius P.v P.w u ?_ ?_
  · intro t
    rw [P.Z_energy,Moving.num,height_cap,hk,← he,vFactor,abs_abs]
    ring
  · intro j t
    rw [P.Z_jet,Moving.num,height_cap,hk,horizontal,abs_abs]

end GsqgSingular.Propagator
