/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationRow
public import GsqgSingular.LateGraphEvolution
public import GsqgSingular.LateGraphPhysical

@[expose] public section

/-!
# Spatial and temporal derivatives of every updated primitive

Time integration is applied to the original lattice. Horizontal
differentiation includes the derivative of each cutoff. The output
is a pair of derivative identities for the synthesized real graph.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open PacketBudget
open GraphLevel.Lattice (Evolves graph dx)

variable {P : Moving} {G : Grid} {K Δ B c ε : ℝ} {hK : 0 ≤ K}
    {E : Set ℝ} [CompactSpace E] {m n i : ℕ}

def Row.Derivatives (r : Row P G K E m) : Prop :=
  (∀ j, LateGraph.symbol (G.freq j) • coeff r.u j = coeff r.v j) ∧
  ∀ j, P.TimeDeriv (coeff r.u j) (coeff r.d j)

namespace Scheme
variable (S : Scheme P G E m hK Δ) (r : Row P G K E m)

theorem derivatives
    (hinit : r.Derivatives)
    (hb : ∀ i < n, CutBound G Δ (i+1) m K P.base B c)
    (hsel : ∀ f : P.Paths G K E m,
      (∀ j, LateGraph.symbol (G.freq j) • coeff (S.V f) j = coeff (S.X f) j) ∧
      ∀ j, P.TimeDeriv (coeff (S.V f) j) (coeff (S.rhs f) j)) :
    ∀ i ≤ n, (S.run r i).Derivatives := by
  intro i
  induction i with
  | zero => exact fun _ => hinit
  | succ i ih =>
    intro hi
    obtain ⟨hx,hd⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨hy,ht⟩ := hsel (S.run r i).f
    obtain ⟨h₁,h₂,h₃⟩ := S.update r i
    constructor
    · intro j
      rw [h₁,h₂,coeff_add,coeff_add]
      exact (smul_add (LateGraph.symbol (G.freq j)) (coeff (S.run r i).u j)
        (coeff (window hK Δ (i+1) (S.V (S.run r i).f)) j)).trans
        (congrArg₂ (· + ·) (hx j) (Moving.localDx_coeff hK (hb i hi) _ _ hy j))
    · intro j
      rw [h₁,h₃,coeff_add,coeff_add]
      exact PreparedYoung.time_add (hd j) (PreparedYoung.time_window hK (hb i hi) ht j)

theorem graph_update
    (S : Scheme P G (domain ε) m hK Δ) (r : Row P G K (domain ε) m)
    (hb : CutBound G Δ (i+1) m K P.base B c)
    (s : P.Time) (x : ℝ) (y : domain ε) :
    graph P.interval (S.run r (i+1)).u ((s,x),y) =
      graph P.interval (S.run r i).u ((s,x),y) +
      eta G Δ (i+1) x * graph P.interval (S.V (S.run r i).f) ((s,x),y) := by
  rw [(S.update r i).1,GraphLevel.Lattice.graph_add,window,Moving.physical_mask hK hb]

end Scheme

namespace Row
variable {r : Row P G K (domain ε) m}

theorem Derivatives.evolves (h : r.Derivatives) (hn : n+1 ≤ m) :
    Evolves r.u r.d ∧ Evolves r.v (dx hn r.d) :=
  ⟨Moving.evolves_of_time h.2,Moving.evolves_of_primitive hn h.2 h.1⟩

theorem Derivatives.physical (h : r.Derivatives) (hm : 0 < m) (s : P.Time) (x : ℝ)
    (y : domain ε) :
    HasDerivAt (fun a => graph P.interval r.u ((s,a),y)) (graph P.interval r.v ((s,x),y)) x ∧
    HasDerivWithinAt (fun t => graph P.interval r.u ((t,x),y)) (graph P.interval r.d ((s,x),y)) P.Time s :=
  ⟨Moving.physical_horizontal hm h.1 s x y,
    (Moving.evolves_of_time h.2).time P.interval s x
      (show (y:ℝ) ∈ GraphLevel.bands ε by rw [bands_eq_domain]; exact y.property)⟩

theorem Derivatives.physical_time {I : Set ℝ} {σ : ℝ → ℝ} {t ν : ℝ}
    (h : r.Derivatives) (hm : 0 < m) (ht : t ∈ I) (hσ : MapsTo σ I P.Time)
    (hd : HasDerivWithinAt σ ν I t) (x : ℝ) (y : domain ε) :
    HasDerivWithinAt (fun q => graph P.interval r.u ((σ q,x),y))
      (ν * graph P.interval r.d ((σ t,x),y)) I t := by
  rw [mul_comm]
  exact (h.physical hm ⟨σ t,hσ ht⟩ x y).2.comp t hd hσ

end Row
end GsqgSingular.LateIteration
