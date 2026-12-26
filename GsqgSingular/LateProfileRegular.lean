/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileEstimate
public import GsqgSingular.LateIterationSpace
public import GsqgSingular.MovingProfileNorm

@[expose] public section

/-!
# Regularity of the evaluated graph on the physical interval

The bound for the time derivative may depend on the individual
iterate. The spatial bound and the comparison with the principal
wave hold with constants independent of the truncation.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000
open Set Filter
open scoped ContDiff
namespace GsqgSingular.LateProfile.Lattice
open Horizontal Horizontal.Capped LateGraph
open TimeChange (clock Change)
open GraphLevel (Event bands signedDensity)
open GraphLevel.Estimates (Bounded domain rescale)
open MovingProfile (graphNorm packetLocal)
open PacketBudget (radius)

variable {P : Moving} {G : Grid} {m : ℕ} {α e K t a T C A S f l Q D Dg : ℝ}
    {φ ν lam : ℝ → ℝ} {Z b : Event → ℝ}
    {u v : P.Paths G K (VerticalJet.domain e) m}

theorem physical_regularity {n k : ℕ} {w : P.Paths G K (VerticalJet.domain e) k}
    (ha : a < T) (hn : Change a T ν) (hν : ContinuousOn ν (Icc a T))
    (hs : MapsTo (clock T ν) (Icc a T) (Icc P.a 0))
    (hC : 1 ≤ C) (hl : ∀ t ∈ Icc a T, 0 < lam t ∧ |lam t| ≤ C)
    (hφ : Band.Bump e φ) (hb : GraphLevel.Admissible e (Icc a T) (signedDensity φ) b)
    (hA : ∀ t ∈ Icc a T, Bounded (domain e) k A
      (graphDot e (Icc a T) b t (lam t)))
    (hn₀ : 1 ≤ n) (hm : n ≤ m) (hx : ∀ j, LateGraph.symbol (G.freq j) • coeff u j = coeff v j)
    (hd : GraphLevel.Lattice.Evolves v w)
    (hQ : 1 ≤ Q)
    (hz : ∀ t ∈ Icc a T, Bounded (domain e) m (1/32)
      (rescale (Primitive.graph b (sheet (clock T ν) u)) t (lam t))) :
    let Z := Primitive.graph b (sheet (clock T ν) u)
    GraphLevel.Admissible e (Icc a T) (signedDensity φ) Z ∧
      ∃ Bt : ℝ, 0 ≤ Bt ∧ ∀ t ∈ Icc a T,
        Thin e Z t ∧ Bounded (domain e) n Q (rescale Z t (lam t)) ∧
        Bounded (domain e) k Bt (graphDot e (Icc a T) Z t (lam t)) := by
  intro Z
  have he := hb.positive
  have hu := hb.narrow
  have hm' : 0 < m := by omega
  have hm₁ : 1 ≤ m := by omega
  have hP : P.a < 0 := P.early.trans_lt (neg_lt_zero.mpr P.Spos)
  have hj := graph_joint hP he hu hm' hs (hn.clock_C1 ha hν) hx hd hb.smooth
  refine ⟨admissible_of_rescale hφ he hu hj
    (fun t ht => ⟨lam t,(hl t ht).1.ne',(hz t ht).truncate hm₁⟩),?_⟩
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hν
  let B := A + M * (2^k * P.r₀ * ‖w‖ * C^k)
  refine ⟨max 0 B,le_max_left _ _,fun t ht => ?_⟩
  have hν' := hn.pos t ht
  have ht' := graph_time_bound he hu hm' hs (uniqueDiffOn_Icc ha) ht
    (hn.derivative _ ht) hx hd hb.smooth hj hν'.le hC (hl t ht).2 (hA t ht)
  refine ⟨thin_of_rescale (hl t ht).1.ne' ((hz t ht).truncate hm₁),
    ((hz t ht).truncate hm).enlarge (by linarith only [hQ]),ht'.enlarge ?_⟩
  have hm₂ := hM t ht
  rw [Real.norm_of_nonneg hν'.le] at hm₂
  have hm₃ := hν'.le.trans hm₂
  have hp := P.allowance_pos (clock T ν t)
  have hc₀ := zero_le_one.trans hC
  refine le_trans ?_ (le_max_right _ B)
  exact add_le_add le_rfl (mul_le_mul hm₂
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (LateIteration.allowance_bound P ⟨_,hs ht⟩)
          (by positivity : (0:ℝ) ≤ 2^k)) (norm_nonneg w))
      (pow_nonneg hc₀ _)) (by positivity) hm₃)

def principal (a r : ℝ) (U : ℝ → ℂ) : Field :=
  fun z => r * GraphKernel.firstWave U (a*z.1,z.2)

/-- The larger comparison box contains the carrier test region and the
intermediate radius used before the first spatial cutoff. -/
def centerSpan (α l : ℝ) := max (2*radius α 20 l) (radius α 25 l)

theorem physical_shape {U : ℝ → ℂ}
    (hm : 4 ≤ m) (hD : graphPrice D m ≤ Dg) (hQ : 1 ≤ Q)
    (hs : MapsTo (clock T ν) (Icc a T) (Icc P.a 0))
    (hS : P.S = S) (hr : ∀ s : ℝ, P.r s = MovingProfile.amplitude l f s)
    (hl : ∀ t ∈ Icc a T, 0 < lam t)
    (ho : ∀ t ∈ Icc a T, ∀ x, ∀ y ∈ bands e,
      Z ((t,-x),-y) = -Z ((t,x),y))
    (h : ∀ t, ∀ ht : t ∈ Icc a T,
      FinalBounds e l D (centerSpan α l) m P ⟨clock T ν t,hs ht⟩
        (rescale Z t (lam t)) (principal (lam t) (P.r (clock T ν t)) U)) :
    graphNorm e Dg l a T S f Q ν lam Z ∧ packetLocal α e l a T S f ν lam Z U := by
  subst S
  have hm₁ : 1 ≤ m := by omega
  constructor
  · intro t ht
    obtain ⟨h₀,h₁,h₂⟩ := h t ht
    refine ⟨thin_of_rescale (hl t ht).ne' (h₀.truncate hm₁),ho t ht,
      (h₀.truncate hm).enlarge (by linarith only [hQ]),
      fun hi => (h₁ hi).truncate hm₁,fun hi => ?_⟩
    rw [← hr]
    exact ((h₂ hi.1).1.truncate hm₁).enlarge (mul_le_mul_of_nonneg_right hD
      (add_nonneg (P.r_pos _).le (sq_nonneg _)))
  · intro t ht hi
    dsimp only
    rw [← hr]
    intro j hj z hz hX
    exact (((h t ht).2.2 hi.1).2 z hz (hX.trans (le_max_left _ _))).2 j (hj.trans hm₁)

end GsqgSingular.LateProfile.Lattice
