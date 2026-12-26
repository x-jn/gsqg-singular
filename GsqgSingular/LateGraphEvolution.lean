/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphInverse
public import GsqgSingular.GraphLevelLatticeEvolution
public import GsqgSingular.PreparedYoungTime

@[expose] public section

/-!
# Time evolution of the localized correction

This passes from path derivatives to the potential formulation on
the physical lattice, losing just one spatial derivative for ∂x.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 780000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving
open Horizontal VerticalJet Capped
open WeightedStep (extend extend_on)
open GraphLevel.Lattice (Evolves dx dx_coeff)

variable {P : Moving} {G : Grid} {K ε C R T V Δ B c : ℝ} {m n i : ℕ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {O : Observation (domain ε) m H} {N U X D : P.Paths G K (domain ε) m}

theorem evolves_of_time (h : ∀ j, P.TimeDeriv (coeff U j) (coeff D j)) :
    Evolves U D := by
  intro j s y
  let L := (coordCLM (domain ε) m 0 y).restrictScalars ℝ
  have hd := h j s s.property
  rw [extend_on _ s.property] at hd
  exact L.hasFDerivAt.comp_hasDerivWithinAt _ hd

theorem evolves_of_primitive (hn : n+1 ≤ m)
    (h : ∀ j, P.TimeDeriv (coeff U j) (coeff D j))
    (hx : ∀ j, symbol (G.freq j) • coeff U j = coeff X j) :
    Evolves X (dx hn D) := by
  intro j s y
  let L := (coordCLM (domain ε) m 0 y).restrictScalars ℝ
  have hd := PreparedYoung.time_smul (h j) (symbol (G.freq j)) s s.property
  rw [hx,extend_on _ s.property,smul_apply] at hd
  have he : HasDerivWithinAt (L ∘ extend (coeff X j))
      (coord (domain ε) m 0 (symbol (G.freq j) • coeff D j s) y) P.Time s :=
    L.hasFDerivAt.comp_hasDerivWithinAt _ hd
  rw [map_smul,smul_apply] at he
  rw [dx_coeff,map_smul,smul_apply,coord_derivativeCLM]
  have hw : P.W.ω s = 1 := rfl
  rw [hw,one_mul]
  exact he

namespace Inverse
variable (h : P.Inverse O N U X D C R T V)

include h

theorem evolves (hn : n+1 ≤ m) : Evolves U D ∧ Evolves X (dx hn D) :=
  ⟨evolves_of_time h.temporal,evolves_of_primitive hn h.temporal h.horizontal⟩

theorem mask_time (hK : 0 ≤ K) (hb : CutBound G Δ i m K P.base B c) (j : ℤ) :
    P.TimeDeriv
      (coeff ((P.admissible hK).mask G (domain ε) m (etaCoeff G Δ i) U) j)
      (coeff ((P.admissible hK).mask G (domain ε) m (etaCoeff G Δ i) D) j) :=
  PreparedYoung.time_window hK hb h.temporal j

theorem mask_evolves (hn : n+1 ≤ m) (hK : 0 ≤ K)
    (hb : CutBound G Δ i m K P.base B c) :
    let W := (P.admissible hK).mask G (domain ε) m (etaCoeff G Δ i)
    Evolves (W U) (W D) ∧ Evolves (localDx hK Δ i U X) (dx hn (W D)) :=
  ⟨evolves_of_time (h.mask_time hK hb),
    evolves_of_primitive hn (h.mask_time hK hb) (localDx_coeff hK hb U X h.horizontal)⟩

end Inverse
end GsqgSingular.LateGraph.Moving
