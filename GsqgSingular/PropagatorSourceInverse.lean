module

public import GsqgSingular.PropagatorSourceUnit
public import GsqgSingular.PropagatorSourceMetric

@[expose] public section

/-! # Admissibility of every source in the capped lattice space -/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter Horizontal Horizontal.VerticalJet
open WeightedStep (extend price)
open Capped (Grid)

variable {ε α L K P Q S f h s D : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) (H : DiscardScale L P f Q S h s D)

theorem capped_control (hK : 0 ≤ K) (b c : ℕ) (k : ℝ)
    (N : C(Icc s 0,Jet (domain ε) M)) :
    let x := Capped.weight H.weights (ENNReal.ofReal K) k N
    let y := 2/sourceUnit L h S*x
    CappedSource w K L P f Q S h b c k y y (fun _ => y) N := by
  intro x y
  have hx : 0 ≤ x := Capped.weight_nonneg _ _ _ _
  have hy : 0 ≤ y := mul_nonneg (div_nonneg zero_le_two H.sourceUnit_pos.le) hx
  have hs : Icc s (-S) ⊆ Icc s 0 := Icc_subset_Icc_right (neg_nonpos.mpr H.duration.le)
  have hS : Icc (-S) 0 ⊆ Icc s 0 := Icc_subset_Icc_left H.start.2
  have hx' := le_mul_of_one_le_left hx one_le_two
  refine ⟨⟨hy,hy,fun _ _ => hy⟩,?_,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [← total_jet_eq]
    exact (weight_point H hK N (hs hr)).trans
      (hx'.trans (H.sourceUnit_pay hx (H.sourceUnit_early b)))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (w.embed_total k (extend N r))
      (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (weight_point H hK N (hS hr)) zero_le_two).trans
      (H.sourceUnit_pay hx (H.sourceUnit_energy hr.1))
  · intro j hj
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hu := component_le_A zero_le_one k (extend N r) (show j+(M-j) ≤ M by omega)
    rw [Horizontal.P,one_mul] at hu
    rw [mul_assoc,horizontal,jetNorm]
    exact ((mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans
      (weight_point H hK N (hS hr))).trans
        (hx'.trans (H.sourceUnit_pay hx (H.sourceUnit_jet α j c r)))

def sourceCost (M : ℕ) (L P S h D : ℝ) :=
  (1+(P/L^37)*((M:ℝ)+1)+D)*(2/sourceUnit L h S)

include H in
theorem sourceCost_nonneg (M : ℕ) : 0 ≤ sourceCost M L P S h D := by
  have hl := zero_lt_one.trans_le H.large
  have hp := zero_lt_one.trans_le H.divisor
  have hd := zero_lt_one.trans_le H.early
  have hu := H.sourceUnit_pos
  unfold sourceCost
  positivity

include H in
theorem price_uniform (k : ℝ) {x : ℝ} (hx : 0 ≤ x) (M : ℕ) :
    let y := 2/sourceUnit L h S*x
    price M L P D k y y (fun _ => y) ≤ sourceCost M L P S h D * x := by
  intro y
  have hy : 0 ≤ y := mul_nonneg (div_nonneg zero_le_two H.sourceUnit_pos.le) hx
  have hrate : energyRate L k ≤ 1 := by
    unfold energyRate
    split <;> exact (one_div_le_one_div_of_le zero_lt_one
      (by first | exact H.large | exact one_le_pow₀ H.large)).trans_eq one_div_one
  unfold price
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  refine (add_le_add (add_le_add (mul_le_of_le_one_left hy hrate) le_rfl) le_rfl).trans_eq ?_
  unfold sourceCost y
  ring

variable {G : Grid} {F : ℤ → C(Icc s 0,Jet (domain ε) M)}

theorem finite_source (hK : 0 ≤ K) (b c : ℕ)
    (hF : Capped.Finite G (ENNReal.ofReal K) H.weights F) :
    (sourcePrices w K L P f Q S h D b c G F).Nonempty ∧
      sourceNorm w K L P f Q S h D b c G F ≤ sourceCost M L P S h D * ‖hF.toSpace‖ := by
  let x (j : ℤ) := Capped.weight H.weights (ENNReal.ofReal K) (G.freq j) (F j)
  let y (j : ℤ) := 2/sourceUnit L h S*x j
  let B (j : ℤ) := price M L P D (G.freq j) (y j) (y j) (fun _ => y j)
  have hu : Summable x := hF
  have hm := hu.mul_left (sourceCost M L P S h D)
  have he (j : ℤ) := capped_control w H hK b c (G.freq j) (F j)
  have hx (j : ℤ) : 0 ≤ x j := Capped.weight_nonneg _ _ _ _
  have hb (j : ℤ) : B j ≤ sourceCost M L P S h D * x j := price_uniform H (G.freq j) (hx j) M
  have hp : Summable B := Summable.of_nonneg_of_le
    (fun j => (he j).price_nonneg (zero_lt_one.trans_le H.large)
      (zero_le_one.trans H.divisor) (zero_le_one.trans H.early)) hb hm
  have hz : (∑' j, B j) ∈ sourcePrices w K L P f Q S h D b c G F :=
    ⟨y,y,fun j _ => y j,he,hp,rfl⟩
  refine ⟨⟨_,hz⟩,(sourceNorm_le H hz).trans ((hp.tsum_le_tsum hb hm).trans_eq ?_)⟩
  rw [tsum_mul_left,hF.norm]

theorem finite_iff_source (hK : 0 ≤ K) (b c : ℕ) :
    Capped.Finite G (ENNReal.ofReal K) H.weights F ↔
      (sourcePrices w K L P f Q S h D b c G F).Nonempty :=
  ⟨fun hF => (finite_source w H hK b c hF).1,fun hF => (sourceNorm_finite H hK hF).1⟩

end GsqgSingular.Propagator
