/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphWork
public import GsqgSingular.WeightedStep

@[expose] public section

/-!
# Least controls on both clock intervals, including the zero mode

The source norm uses the summand of (ev:linn) with P=1 and the
actual cap. The early and late inequalities are imposed simultaneously
at the joining point.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 620000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {K k : ℝ} {G : Grid} (P : Moving)

def sourceEnergy (O : Observation E m H) : Probe P.W E m H :=
  P.energyProbe O (fun t => if -P.S ≤ (t:ℝ) then P.r₀⁻¹ else 0)
    (inv_nonneg.mpr P.rpos.le) (fun _ => by
      split
      · exact right_mem_Icc.mpr (inv_nonneg.mpr P.rpos.le)
      · exact left_mem_Icc.mpr (inv_nonneg.mpr P.rpos.le))

def sourceJet (E : Set ℝ) [CompactSpace E] (m j : ℕ) : Probe P.W E m C(E,ℂ) :=
  P.jetProbe E m j (fun t =>
    if -P.S ≤ (t:ℝ) then P.allowance t / P.w j t * P.r₀⁻¹ else 0)
    (inv_nonneg.mpr P.rpos.le) (fun t => by
      split
      · exact ⟨mul_nonneg (div_nonneg (P.allowance_pos _).le (P.w_pos _ _).le)
          (inv_nonneg.mpr P.rpos.le),
          mul_le_of_le_one_left (inv_nonneg.mpr P.rpos.le)
            ((div_le_one (P.w_pos _ _)).mpr (P.allowance_le_w _ _))⟩
      · exact left_mem_Icc.mpr (inv_nonneg.mpr P.rpos.le))

def sourceEarly (K k : ℝ) (u : C(P.Time,Jet E m)) := P.slice P.I K k u / P.Γ

def A0 (O : Observation E m H) (K k : ℝ) (u : C(P.Time,Jet E m)) :=
  (P.sourceEnergy O).value K k u

def Aj (K k : ℝ) (u : C(P.Time,Jet E m)) (j : ℕ) :=
  (P.sourceJet E m j).value K k u

def Ymode (O : Observation E m H) (K k : ℝ) (u : C(P.Time,Jet E m)) :=
  WeightedStep.price m P.L 1 P.D k (P.A0 O K k u) (P.sourceEarly K k u) (P.Aj K k u)

def Y (O : Observation E m H) (u : P.Paths G K E m) :=
  ∑' j, P.Ymode O K (G.freq j) (coeff u j)

theorem A0_nonneg (O : Observation E m H) (K k : ℝ) (u : C(P.Time,Jet E m)) :
    0 ≤ P.A0 O K k u := (P.sourceEnergy O).value_nonneg ..

theorem Aj_nonneg (K k : ℝ) (u : C(P.Time,Jet E m)) (j : ℕ) :
    0 ≤ P.Aj K k u j := (P.sourceJet E m j).value_nonneg ..

theorem early_nonneg (K k : ℝ) (u : C(P.Time,Jet E m)) :
    0 ≤ P.sourceEarly K k u := div_nonneg (P.slice_bounds P.I K k u).1 P.Γpos.le

theorem Ymode_nonneg (O : Observation E m H) (K k : ℝ) (u : C(P.Time,Jet E m)) :
    0 ≤ P.Ymode O K k u :=
  WeightedStep.price_nonneg P.Lpos zero_le_one P.Dpos.le (P.A0_nonneg ..) (P.early_nonneg ..)
    (fun j _ => P.Aj_nonneg _ _ _ j)

theorem source_energy_late (O : Observation E m H)
    (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) (ht : (t:ℝ) ∈ P.J) :
    (P.sourceEnergy O).point K k u t =
      P.num K k m t * ‖O.embed (u t)‖ / (P.r₀ * P.r t) := by
  rw [P.point_eq,P.allowance_late ht.1]
  change P.num K k m t * ‖O.embed (u t)‖ * (if -P.S ≤ (t:ℝ) then P.r₀⁻¹ else 0) / P.r t = _
  rw [ite_eq_left ht.1,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem source_jet_late (K k : ℝ) (u : C(P.Time,Jet E m))
    (t : P.Time) (ht : (t:ℝ) ∈ P.J) (j : ℕ) :
    (P.sourceJet E m j).point K k u t =
      P.num K k (m-j) t * ‖component E m j (u t)‖ / (P.r₀ * P.w j t) := by
  rw [P.point_eq]
  change P.num K k (m-j) t * ‖component E m j (u t)‖ *
    (if -P.S ≤ (t:ℝ) then P.allowance t / P.w j t * P.r₀⁻¹ else 0) / P.allowance t = _
  rw [ite_eq_left ht.1]
  have := P.allowance_pos t
  have := P.rpos
  have := P.w_pos j t
  field_simp

theorem A0_le_iff (O : Observation E m H) (K k : ℝ)
    (u : C(P.Time,Jet E m)) {b : ℝ} (hb : 0 ≤ b) :
    P.A0 O K k u ≤ b ↔ ∀ t : P.Time, (t:ℝ) ∈ P.J →
      P.num K k m t * ‖O.embed (u t)‖ ≤ P.r₀ * P.r t * b := by
  constructor
  · intro h t ht
    have he := ((P.sourceEnergy O).point_le K k u t).trans h
    rwa [P.source_energy_late O K k u t ht,
      div_le_iff₀ (mul_pos P.rpos (P.r_pos _)), mul_comm b] at he
  intro h
  apply (P.sourceEnergy O).value_le
  intro t
  by_cases ht : -P.S ≤ (t:ℝ)
  · have hm : (t:ℝ) ∈ P.J := ⟨ht,t.property.2⟩
    rw [P.source_energy_late O K k u t hm,div_le_iff₀ (mul_pos P.rpos (P.r_pos _)),mul_comm b]
    exact h t hm
  rw [Probe.point,Probe.scale]
  change (_ * ((if -P.S ≤ (t:ℝ) then P.r₀⁻¹ else 0) * _)) * _ ≤ b
  simpa only [ite_eq_right ht,zero_mul,mul_zero] using hb

theorem Aj_le_iff (K k : ℝ) (u : C(P.Time,Jet E m)) (j : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    P.Aj K k u j ≤ b ↔ ∀ t : P.Time, (t:ℝ) ∈ P.J →
      P.num K k (m-j) t * ‖component E m j (u t)‖ ≤ P.r₀ * P.w j t * b := by
  constructor
  · intro h t ht
    have he := ((P.sourceJet E m j).point_le K k u t).trans h
    rwa [P.source_jet_late K k u t ht j,div_le_iff₀ (mul_pos P.rpos (P.w_pos _ _)),
      mul_comm b] at he
  intro h
  apply (P.sourceJet E m j).value_le
  intro t
  by_cases ht : -P.S ≤ (t:ℝ)
  · have hm : (t:ℝ) ∈ P.J := ⟨ht,t.property.2⟩
    rw [P.source_jet_late K k u t hm j,div_le_iff₀ (mul_pos P.rpos (P.w_pos _ _)),mul_comm b]
    exact h t hm
  rw [Probe.point,Probe.scale]
  change (_ * ((if -P.S ≤ (t:ℝ) then P.allowance t / P.w j t * P.r₀⁻¹ else 0) * _)) * _ ≤ b
  simpa only [ite_eq_right ht,zero_mul,mul_zero] using hb

theorem early_le_iff (K k : ℝ) (u : C(P.Time,Jet E m)) {b : ℝ} (hb : 0 ≤ b) :
    P.sourceEarly K k u ≤ b ↔ ∀ t : P.Time, (t:ℝ) ∈ P.I →
      Real.exp (P.radius t * height (ENNReal.ofReal K) k) * A 1 k (u t) ≤ P.Γ * P.re * b := by
  rw [sourceEarly,div_le_iff₀ P.Γpos]
  constructor
  · intro h t ht
    have he := ((P.slice_bounds P.I K k u).2.2 t ht).trans h
    rw [P.work_early K k u t ht,div_mul_eq_mul_div,div_le_iff₀ P.re_pos] at he
    exact he.trans_eq (by ring)
  intro h
  apply P.slice_le (mul_nonneg hb P.Γpos.le)
  intro t ht
  rw [P.work_early K k u t ht,div_mul_eq_mul_div,div_le_iff₀ P.re_pos]
  exact (h t ht).trans_eq (by ring)

end GsqgSingular.LateGraph.Moving
