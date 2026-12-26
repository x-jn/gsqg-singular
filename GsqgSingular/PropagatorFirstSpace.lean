module

public import GsqgSingular.PropagatorGraphExact
public import GsqgSingular.PropagatorJetScale

@[expose] public section

/-! # The first strip with no frequency cap -/

noncomputable section
namespace GsqgSingular.Propagator

open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Probe GraphNorm Moving Observation)
open scoped ENNReal

structure FirstWeights (L η r₀ a : ℝ) (ρ : ℝ → ℝ) : Prop where
  large : 1 ≤ L
  step : η ∈ Ioc (0:ℝ) 1
  base : 0 < r₀
  start : a ≤ 0
  continuous : ContinuousOn ρ (Icc a 0)
  nonneg : ∀ t ∈ Icc a 0, 0 ≤ ρ t

namespace FirstWeights

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable {L η r₀ a f p : ℝ} {ρ : ℝ → ℝ} {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : FirstWeights L η r₀ a ρ)

theorem physical (α : ℝ) (hL : 1 ≤ L) (hf : 0 < f) (hp : 0 < p) :
    FirstWeights L (jetRatio α L) (1/L^78) (-(L^40)) (firstRadius f p (L^40)) := by
  have hl := zero_lt_one.trans_le hL
  refine ⟨hL,jetRatio_bounds hL α,by positivity,neg_nonpos.mpr (by positivity),
    (firstRadius_continuous _ _ _).continuousOn,?_⟩
  intro t ht
  exact le_trans (by unfold baseRadius; positivity) (firstRadius_bounds hf hp (by positivity) ht).1

def weights : Weights (Icc a 0) where
  ω := 1
  ρ := ⟨_,D.continuous.domRestrict⟩
  w := ⟨fun _ => r₀,continuous_const⟩
  ω_pos _ := zero_lt_one
  ρ_nonneg t := D.nonneg _ t.property
  w_pos _ := D.base

def energyProbe (O : Observation E M H) : Probe D.weights E M H where
  map := O.embed
  order := M
  order_le := le_rfl
  d := fun _ => 1
  d_nonneg _ := zero_le_one
  cost := Real.sqrt 2
  nonneg := Real.sqrt_nonneg _
  upper k _ u := by
    have hu := Moving.component_bound 0 k u
    rw [Nat.sub_zero] at hu
    rw [one_mul]
    refine (mul_le_mul_of_nonneg_left (O.bound u) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)

def jetProbe (E : Set ℝ) [CompactSpace E] (M j : ℕ) : Probe D.weights E M C(E,ℂ) where
  map := component E M j
  order := M-j
  order_le := Nat.sub_le _ _
  d := fun _ => η^(j+1)
  d_nonneg _ := pow_nonneg D.step.1.le _
  cost := 1
  nonneg := zero_le_one
  upper k _ u := by
    rw [mul_assoc]
    exact mul_le_mul (pow_le_one₀ D.step.1.le D.step.2) (Moving.component_bound j k u)
      (by positivity) zero_le_one

def graph (O : Observation E M H) : GraphNorm D.weights E M H where
  L := L
  large := D.large
  energy := D.energyProbe O
  jet j := D.jetProbe E M j

theorem cost_eq (O : Observation E M H) :
    (D.graph O).cost = Real.sqrt 2 + ((M:ℝ)+1) := by
  change Real.sqrt 2 + (∑ _j ∈ Finset.range (M+1), (1:ℝ)) = _
  simp

theorem weight_le (O : Observation E M H) (K : ℝ≥0∞) (k : ℝ) (u : C(Icc a 0,Jet E M)) :
    weight D.weights K k u ≤ (η^(M+1))⁻¹ * graphMode (D.graph O) K k u := by
  let : Nonempty (Icc a 0) := ⟨⟨a,left_mem_Icc.mpr D.start⟩⟩
  have hη := pow_pos D.step.1 (M+1)
  refine (atFreq D.weights K k).envelope_le k u
    (mul_nonneg (inv_pos.mpr hη).le (graphMode_nonneg _ _ _ _)) ?_
  intro t
  rw [factor_eq]
  change Real.exp (ρ t * height K k) / r₀ * A 1 k (u t) ≤ _
  rw [le_inv_mul_iff₀ hη,Moving.A_components,Finset.mul_sum,Finset.mul_sum]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg
    ((LateGraph.discount_pos D.large k).le.trans (LateGraph.discount_le D.large k))
    ((D.graph O).energy.value_nonneg ..)))
  apply Finset.sum_le_sum
  intro j hj
  have hle := pow_le_pow_of_le_one D.step.1.le D.step.2
    (show j+1 ≤ M+1 from Finset.mem_range.mp hj)
  have hr := D.base
  refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans (le_trans ?_
    (((D.graph O).jet j).point_le (height K k) k u t))
  rw [Probe.point,Probe.scale,factor_eq,height_cap]
  change _ ≤ Real.exp (ρ t * height K k) / r₀ * (η^(j+1) * (1+|k|)^(M-j)) *
    ‖component E M j (u t)‖
  exact le_of_eq (by ring)

def seminorm (O : Observation E M H) (G : Grid) (K : ℝ≥0∞) :
    Seminorm ℂ (Space G K D.weights E M) :=
  letI : Nonempty (Icc a 0) := ⟨⟨a,left_mem_Icc.mpr D.start⟩⟩
  graphSeminorm (D.graph O) G K

theorem comparison (O : Observation E M H) (G : Grid) (K : ℝ≥0∞) :
    NormComparison (D.seminorm O G K) (η^(M+1))⁻¹ (Real.sqrt 2+((M:ℝ)+1)) := by
  let : Nonempty (Icc a 0) := ⟨⟨a,left_mem_Icc.mpr D.start⟩⟩
  rw [← D.cost_eq O]
  exact graphSeminorm_compare (D.graph O) G K (inv_pos.mpr (pow_pos D.step.1 _))
    (D.weight_le O K)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem energy_point (ι : Jet E M →L[ℝ] Y) (O : Observation E M H)
    (he : ∀ x, Real.sqrt 2 * ‖ι x‖ = ‖O.embed x‖)
    (k : ℝ) (u : C(Icc a 0,Jet E M)) (t : Icc a 0) :
    (D.graph O).energy.point (height ∞ k) k u t =
      Real.exp (ρ t * |k|) * vFactor M |k| * ‖ι (u t)‖ / r₀ := by
  rw [Probe.point,Probe.scale,factor_eq,height_cap,height_top,vFactor,abs_abs]
  change Real.exp (ρ t * |k|) / r₀ * (1 * (1+|k|)^M) * ‖O.embed (u t)‖ = _
  rw [← he]
  ring

theorem jet_point (O : Observation E M H) (k : ℝ) (u : C(Icc a 0,Jet E M))
    (j : ℕ) (t : Icc a 0) :
    ((D.graph O).jet j).point (height ∞ k) k u t =
      Real.exp (ρ t * |k|) * horizontal M |k| j * ‖component E M j (u t)‖ /
        firstJetWeight η r₀ j t := by
  rw [Probe.point,Probe.scale,factor_eq,height_cap,height_top,horizontal,abs_abs]
  change Real.exp (ρ t * |k|) / r₀ * (η^(j+1) * (1+|k|)^(M-j)) *
    ‖component E M j (u t)‖ = _
  rw [firstJetWeight,inv_pow,div_mul_eq_div_div,div_inv_eq_mul]
  ring

theorem mode_exact
    (ι : Jet E M →L[ℝ] Y) (O : Observation E M H)
    (he : ∀ x, Real.sqrt 2 * ‖ι x‖ = ‖O.embed x‖) (k : ℝ) (u : C(Icc a 0,Jet E M)) :
    graphMode (D.graph O) ∞ k u = graphIntegrand ι L ρ (fun _ => r₀)
      (firstJetWeight η r₀) k u :=
  graphMode_eq ι (D.graph O) ρ (fun _ => r₀) (firstJetWeight η r₀) u
    (D.energy_point ι O he k u) (D.jet_point O k u)

end FirstWeights
end GsqgSingular.Propagator
