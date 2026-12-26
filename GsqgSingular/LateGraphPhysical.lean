/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphIdentity
public import GsqgSingular.LateGraphEvolution
public import GsqgSingular.GraphLevelLatticePhysical

@[expose] public section

/-!
# The primitive equation at fixed physical coordinates
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 880000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet Capped Propagator
open GraphLevel.Lattice (graph_eq graph_add graph_smul graph_congr graph_linear
  sum_value value_at dx dx_coeff frozenPotential)

variable {L E α ε Q K C : ℝ} {m : ℕ} {φ : ℝ → ℝ} {G : Grid}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

namespace Moving
variable {P : Moving} {U X : P.Paths G K (domain ε) m}

theorem physical_horizontal (hm : 0 < m)
    (hx : ∀ j, symbol (G.freq j) • coeff U j = coeff X j)
    (s : P.Time) (x : ℝ) (y : domain ε) :
    HasDerivAt (fun r => GraphLevel.Lattice.graph P.interval U ((s,r),y)) (GraphLevel.Lattice.graph P.interval X ((s,x),y)) x := by
  have hn : 0+1 ≤ m := hm
  have h := GraphLevel.Lattice.horizontal P.interval hn U s x
    (show (y:ℝ) ∈ GraphLevel.bands ε by rw [bands_eq_domain]; exact y.property)
  have hw : P.W.ω s = 1 := rfl
  rw [hw,div_one] at h
  have he : GraphLevel.Lattice.graph P.interval (dx hn U) ((s,x),y) = GraphLevel.Lattice.graph P.interval X ((s,x),y) := by
    rw [graph_eq,graph_eq]
    apply congrArg Complex.re
    refine (sum_value (dx hn U) s x y).unique ((sum_value X s x y).congr_fun ?_)
    intro j
    rw [dx_coeff,hw,one_mul,← hx j,smul_apply,value_at,value_at,
      map_smul,map_smul,smul_apply,smul_apply,coord_derivativeCLM]
    rfl
  rwa [he] at h

theorem physical_mask {Δ B c : ℝ} {i : ℕ} (hK : 0 ≤ K)
    (hb : CutBound G Δ i m K P.base B c) (U : P.Paths G K (domain ε) m)
    (s : P.Time) (x : ℝ) (y : domain ε) :
    GraphLevel.Lattice.graph P.interval ((P.admissible hK).mask G (domain ε) m (etaCoeff G Δ i) U)
      ((s,x),y) = eta G Δ i x * GraphLevel.Lattice.graph P.interval U ((s,x),y) := by
  rw [graph_eq,graph_eq,(P.admissible hK).eta_mask hb,value_at,value_at,
    map_smul,smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

end Moving

namespace Motion
variable {w : StripProfile α ε φ} {hm : 0 < m}
  {hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q}
  {A : Motion L E} {b c : ℕ}
  {O : Observation (domain ε) m H} {N U X : (A.clock α b c).Paths G K (domain ε) m}

theorem Solution.physical (h : A.Solution w hm hp b c O N U X C)
    (s : (A.clock α b c).Time) (x : ℝ) (y : domain ε) :
    let P := A.clock α b c
    let F := (project G (ENNReal.ofReal K) P.W (band G K)).map (domain ε) m N
    HasDerivAt (fun r => GraphLevel.Lattice.graph P.interval U ((s,r),y)) (GraphLevel.Lattice.graph P.interval X ((s,x),y)) x ∧
    HasDerivWithinAt (fun r => GraphLevel.Lattice.graph P.interval U ((r,x),y))
      (A.lam s * (frozenPotential (a := P.a) α φ A.schedule X s x y -
        A.B s * y.val * GraphLevel.Lattice.graph P.interval X ((s,x),y) + GraphLevel.Lattice.graph P.interval F ((s,x),y)))
      P.Time s := by
  intro P F
  refine ⟨Moving.physical_horizontal hm h.horizontal s x y,?_⟩
  let V := GraphLevel.Lattice.linear (a := P.a) w A.schedule hp X + F
  have h₁ : GraphLevel.Lattice.graph P.interval (A.right w hm hp b c N X) ((s,x),y) =
      GraphLevel.Lattice.graph P.interval ((A.lam s:ℂ) • V) ((s,x),y) := by
    apply graph_congr
    intro j
    rw [A.right_eq,clock_coeff,coeff_smul,smul_apply]
    rfl
  rw [graph_smul] at h₁
  unfold V at h₁
  rw [graph_add,graph_linear (a := P.a) w A.schedule P.interval hp X s x y] at h₁
  have h₂ := (Moving.evolves_of_time h.temporal).time P.interval s x
    (show (y:ℝ) ∈ GraphLevel.bands ε by rw [bands_eq_domain]; exact y.property)
  rw [h₁] at h₂
  exact h₂

end Motion
end GsqgSingular.LateGraph
