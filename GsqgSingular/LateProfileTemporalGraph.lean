/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileTemporalScale
public import GsqgSingular.LateProfileSeedPrice
public import GsqgSingular.LateIterationDeriv
public import GsqgSingular.LateProfilePlane

@[expose] public section

/-!
# The packet part of the graph time derivative

Differentiate the chosen primitive once horizontally. The derivative
of the graph with respect to physical time is then multiplied by the
clock rate exactly once.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 165000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000
open Set Filter
open scoped Topology
namespace GsqgSingular.LateProfile.Lattice.Instant
open LateGraph Horizontal Horizontal.Capped LateIteration
open GraphLevel (Event bands shape slice unique_bands)
open GraphLevel.Estimates (domain Bounded rescale)
open GraphLevel.Lattice (dx dx_coeff dx_norm)

variable {P : Moving} {G : Grid} {K R e t a C : ℝ} {m n : ℕ}
    {I : Set ℝ} {σ ν : ℝ → ℝ} {b : Event → ℝ}
    {r : Row P G K (VerticalJet.domain e) m}

theorem freeze_dx (hn : n+1 ≤ m) (u : P.Paths G K (VerticalJet.domain e) m)
    (s : P.Time) :
    freeze s (dx hn u) = dx (a := 0) hn (freeze s u) := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [dx_coeff,freeze,freeze,Capped.Finite.coefficient,Capped.Finite.coefficient]
  change coeff (dx hn u) j s = _
  rw [dx_coeff]
  rfl

theorem local_dx (hn : n+1 ≤ m) (he : 0 < e) (he' : e ≤ 1/10)
    (hs : σ t ∈ Icc P.a 0) {u : P.Paths G K (VerticalJet.domain e) m}
    (hx : mass ⟨σ t,hs⟩ u ≤ C * P.r₀) (hR : 1 ≤ R) (ha : |a| ≤ R) :
    Bounded (domain e) n (2^n*C*R^n*P.r₀) (rescale (sheet σ (dx hn u)) t a) := by
  let s : P.Time := ⟨σ t,hs⟩
  have h := (realizes_field (dx hn u) s).freeze.bound he he' rfl
  have hc := (nonneg _ _).trans hx
  have hsize : 2^n * (fixed P.W s).w base * ‖freeze s (dx hn u)‖ ≤
      2^n * (C * P.r₀) := by
    rw [freeze_dx,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_left ((dx_norm (a := 0) hn (freeze s u)).trans
      (freeze_slice (s := s) (U := {s.val}) rfl u)) (P.allowance_pos _).le).trans hx
  have hb := stretch_bound he hR ha (mul_nonneg (by positivity : (0:ℝ) ≤ 2^n) hc) (h.enlarge hsize)
  apply (hb.enlarge (by exact le_of_eq (by ring) : (2:ℝ)^n * (C*P.r₀) * R^n ≤
    2^n*C*R^n*P.r₀)).congr
  intro z _
  exact sheet_eq _ hs _ _

theorem packet_rate (hn : n+1 ≤ m) (he : 0 < e) (he' : e ≤ 1/10)
    (hs : MapsTo σ I (Icc P.a 0)) (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hσ : HasDerivWithinAt σ (ν t) I t) (hν : 0 ≤ ν t)
    (hd : r.Derivatives)
    (hb : ContDiffOn ℝ 1 b (shape I (bands e)))
    (hg : ContDiffOn ℝ 1 (Primitive.graph b (sheet σ r.u)) (shape I (bands e)))
    (hx : mass ⟨σ t,hs ht⟩ r.d ≤ C * P.r₀)
    (hR : 1 ≤ R) (ha : |a| ≤ R) :
    Bounded (domain e) n (ν t * (2^n*C*R^n*P.r₀))
      (graphDot e I (Primitive.graph b (sheet σ r.u)) t a - graphDot e I b t a) := by
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have h := local_dx hn he he' (hs ht) hx hR ha
  refine (scale_bound hu h hν).congr ?_
  intro z hz
  have ht' := graph_time (by omega : 0 < m) hs hi ht hσ hd.1
    (hd.evolves hn).2 hb hg a hz
  rw [Pi.sub_apply,ht',Pi.add_apply,add_sub_cancel_left]

/-- Taking a single copy preserves the norm of the time derivative
relative to the background, even across the joining section. -/
theorem plane_rate {p ρ : ℝ} {Z : Event → ℝ} (ho : Plane.Overlap e I ρ p Z b)
    (hr : ρ < p) (ht : t ∈ I) (hC : 0 ≤ C)
    (hz : Bounded (domain e) n C (graphDot e I Z t a - graphDot e I b t a)) :
    Bounded (domain e) n C (graphDot e I (Plane.copy p Z b) t a - graphDot e I b t a) := by
  apply Plane.local_bound
  intro z _
  obtain ⟨v,hv,he⟩ := Plane.scaled_local ho hr a t z
  refine ⟨graphDot e I v t a - graphDot e I b t a,?_,?_⟩
  · rcases hv with rfl | rfl
    · exact hz
    · rw [sub_self]
      exact bounded_zero hC
  · filter_upwards [self_mem_nhdsWithin,he] with w hw hw'
    have hc : graphDot e I (Plane.copy p Z b) t a w = graphDot e I v t a w := by
      rw [graphDot,graphDot,hw'.fderivWithin_eq_of_mem ⟨⟨ht,trivial⟩,hw.2⟩]
    exact congrArg (fun x => x - graphDot e I b t a w) hc

end GsqgSingular.LateProfile.Lattice.Instant
