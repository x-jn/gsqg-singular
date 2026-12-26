/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphTraceSum
public import GsqgSingular.LateGraphNormMask
public import GsqgSingular.Horizontal.LatticeProjection

@[expose] public section

/-!
# From a selected response to the localized primitive

X is the differentiated response. D is the velocity obtained from the
undifferentiated equation, including its zero mode. All the estimates
below only charge the original full-lattice source N.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {K T R V C : ℝ} {G : Grid} (P : Moving) (O : Observation E m H)

def primitiveCost (m : ℕ) (C R T V : ℝ) :=
  P.initialCost R m * P.tracePrice T 1 C + P.Q^2 * V

/-- Left endpoint information needed to divide the differentiated graph.
The operator estimates used to prove these facts are independent of K. -/
structure Initial (N X : P.Paths G K E m) (R T : ℝ) : Prop where
  lift_nonneg : 0 ≤ R
  tiny_nonneg : 0 ≤ T
  high : ∀ j, 7/2 < |G.freq j| → coeff X j P.left = 0
  lift : ∀ j, |G.freq j| ≤ 7/2 →
    ‖coeff X j P.left‖ ≤ R * ‖O.embed (coeff X j P.left)‖
  tiny : ∀ j, 0 < |G.freq j| → |G.freq j| ≤ P.Q⁻¹ →
    ‖O.embed (coeff X j P.left)‖ ≤ T * |G.freq j| * (P.Γ * P.re) *
      P.sourceEarly K (G.freq j) (coeff N j)

structure Inverse (N U X D : P.Paths G K E m) (C R T V : ℝ) : Prop where
  graph : (P.Z O).mass X ≤ C * P.Y O N
  formula : ∀ j, coeff U j = P.primitive (G.freq j) (coeff X j) (coeff D j)
  support : ∀ j ∉ band G K, coeff U j = 0
  horizontal : ∀ j, symbol (G.freq j) • coeff U j = coeff X j
  temporal : ∀ j, P.TimeDeriv (coeff U j) (coeff D j)
  value : ‖U‖ ≤ P.primitiveCost m C R T V * P.Y O N
  velocity : ‖D‖ ≤ V * P.Y O N
  initial : P.Initial O N X R T

theorem inverse (hK : 0 ≤ K) (N X D : P.Paths G K E m)
    (hi : P.Initial O N X R T) (hz : ∀ j ∉ active G K, coeff X j = 0)
    (hd : ∀ j, G.freq j ≠ 0 →
      P.TimeDeriv (coeff X j) (symbol (G.freq j) • coeff D j))
    (hx : (P.Z O).mass X ≤ C * P.Y O N) (hv : ‖D‖ ≤ V * P.Y O N) :
    ∃ U : P.Paths G K E m, P.Inverse O N U X D C R T V := by
  obtain ⟨hs,hb⟩ := P.initial_sum O N X D hi.tiny_nonneg hi.lift_nonneg hi.high hi.lift hi.tiny
  obtain ⟨U,he,hz',hx',hd',hu⟩ := P.primitive_selection hK X D hz hd hs
  refine ⟨U,hx,he,hz',hx',hd',hu.trans ?_,hv,hi⟩
  have hR := hi.lift_nonneg
  have hc : 0 ≤ P.initialCost R m := by unfold initialCost; positivity
  simp_rw [he]
  exact (add_le_add (hb.trans (mul_le_mul_of_nonneg_left (P.tracePrice_bound O T N X hx) hc))
    (mul_le_mul_of_nonneg_left hv (sq_nonneg _))).trans_eq (by unfold primitiveCost; ring)

variable {P O} {N U X D : P.Paths G K E m}

theorem Inverse.project_eq (h : P.Inverse O N U X D C R T V) :
    (project G (ENNReal.ofReal K) P.W (band G K)).map E m U = U := by
  refine Capped.ext fun j => ?_
  rw [project_coeff]
  by_cases hj : j ∈ band G K
  · exact indicator_of_mem hj _
  exact (indicator_of_notMem hj _).trans (h.support j hj).symm

theorem Inverse.high (h : P.Inverse O N U X D C R T V) {j : ℤ} (hj : 7/2 < |G.freq j|) :
    coeff U j P.left = 0 := by
  rw [h.formula,P.primitive_left,h.initial.high j hj,smul_zero]

theorem Inverse.work (h : P.Inverse O N U X D C R T V) :
    P.workMass U + P.workMass D ≤
      (2 * (P.primitiveCost m C R T V + V)) * P.Y O N := by
  have hw := add_le_add (P.workMass_compare U).2 (P.workMass_compare D).2
  rw [← mul_add] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left (add_le_add h.value h.velocity)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

variable {Δ B c N₀ A₀ : ℝ} {i : ℕ}

def localDx (hK : 0 ≤ K) (Δ : ℝ) (i : ℕ) (U X : P.Paths G K E m) :=
  (P.admissible hK).mask G E m (etaCoeff G Δ i) X +
  (P.admissible hK).mask G E m (dxCoeff G (etaCoeff G Δ i)) U

theorem localDx_coeff (hK : 0 ≤ K) (hb : CutBound G Δ i m K P.base B c)
    (U X : P.Paths G K E m) (hx : ∀ j, symbol (G.freq j) • coeff U j = coeff X j)
    (j : ℤ) :
    symbol (G.freq j) • coeff ((P.admissible hK).mask G E m (etaCoeff G Δ i) U) j =
      coeff (localDx hK Δ i U X) j := by
  let A := P.admissible hK
  have hs := (A.mask_coeff hb.summable U j).const_smul (symbol (G.freq j))
  have ht := (A.mask_coeff hb.summable X j).add (A.mask_coeff hb.dx.1 U j)
  rw [localDx,coeff_add]
  refine hs.unique (ht.congr_fun ?_)
  intro n
  rw [← hx (j-n),smul_smul,smul_smul]
  suffices symbol (G.freq j) * etaCoeff G Δ i n =
      etaCoeff G Δ i n * symbol (G.freq (j-n)) + dxCoeff G (etaCoeff G Δ i) n by
    rw [this]
    exact add_smul (etaCoeff G Δ i n * symbol (G.freq (j-n)))
      (dxCoeff G (etaCoeff G Δ i) n) (coeff U (j-n))
  have hf : G.freq (j-n) = G.freq j - G.freq n := by
    rw [sub_eq_add_neg,G.freq_add,G.freq_neg,sub_eq_add_neg]
  rw [symbol,symbol,dxCoeff,hf,Complex.ofReal_sub]
  ring

theorem Inverse.localized (h : P.Inverse O N U X D C R T V) (hK : 0 ≤ K)
    (hb : CutBound G Δ i m K P.base B c) (hi : (i:ℝ) ≤ N₀)
    (hB : 0 ≤ B) (hΔ : 0 < Δ)
    (hroom : P.L^45 * C + (√2+((m:ℝ)+1)) * P.primitiveCost m C R T V ≤ A₀ * Δ) :
    (∀ j, symbol (G.freq j) • coeff
      ((P.admissible hK).mask G E m (etaCoeff G Δ i) U) j =
        coeff (localDx hK Δ i U X) j) ∧
    (P.Z O).mass (localDx hK Δ i U X) ≤
      B * (C * Real.log (N₀+2) + A₀) * P.Y O N := by
  rw [← P.Z_cost O] at hroom
  exact ⟨localDx_coeff hK hb U X h.horizontal,
    (P.Z O).localized_selection (P.admissible hK) hb U X hi hB (P.Y_nonneg O N)
      h.value h.graph hΔ hroom⟩

end GsqgSingular.LateGraph.Moving
