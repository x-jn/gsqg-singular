/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileFrame
public import GsqgSingular.PacketBudgetEarly

@[expose] public section

/-!
# Uniform geometry of the early profile

The first derivative bound on the difference is the bootstrap input.
All scalar scale comparisons for the movement of its support follow
from the strip parameters, uniformly in the matrix path and in the
length of the subsequent construction.
-/

noncomputable section
open Set Filter
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile

open EarlyKernel (kc εc)
open GlobalEnergy (step)
open MovingFrame (Mat Frame)
open TimeChange (transverse longitudinal freq speed)
open FirstStretch (Box)
open StripTimes (exponent nextScale width q q_pos power_absorbed tendsto_q)
open PacketBudget (mass radius gap precursor_cost)

variable {α A G c₁ : ℝ}

theorem exterior_scales (ha : 1 < α) (hc : 0 < c₁) (A P : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      q l ^ A * width α l ^ (-2*(α-1)/5) ≤ q l ^ (-2:ℝ) ∧
      q l ^ P * Real.exp (-c₁ * nextScale l) ≤ q l ^ (-2:ℝ) := by
  filter_upwards [gap (zero_lt_one.trans ha)
    (show -2*(α-1)/5 < (0:ℝ) by linarith) zero_lt_one (A+2),
    precursor_cost hc zero_lt_one (P+2) 0] with l ho hy
  rw [Real.rpow_zero,one_mul,Real.rpow_add (q_pos l)] at ho
  rw [zero_mul,Real.exp_zero,mul_one,Real.rpow_add (q_pos l)] at hy
  rw [Real.rpow_neg (q_pos l).le,← one_div]
  constructor <;> apply (le_div_iff₀ (Real.rpow_pos_of_pos (q_pos l) _)).mpr
  · rwa [mul_right_comm]
  · rwa [mul_right_comm]

theorem scalar_scales (α A G C hi : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      4 ≤ q l ∧ 4*C ≤ q l ∧ 100*speedConstant α A G ≤ q l ∧
      nextScale l ^ 40 ≤ q l ∧ ∀ f : ℝ, f ≤ hi → f*l^2 ≤ q l := by
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_q.eventually_ge_atTop 4,
    tendsto_q.eventually_ge_atTop (4*C), tendsto_q.eventually_ge_atTop (100*speedConstant α A G),
    power_absorbed 1 (5/4*40) zero_lt_one, power_absorbed hi 2 zero_lt_one]
    with l hl hQ hC hG hT hf
  rw [one_mul,Real.rpow_mul hl.le,Real.rpow_one, show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hT
  rw [Real.rpow_two,Real.rpow_one] at hf
  exact ⟨hQ,hC,hG,hT,fun f h => (mul_le_mul_of_nonneg_right h (sq_nonneg l)).trans hf⟩

theorem moving_support (ha : 1 < α) (hu : α < 2) (hc : 0 < c₁)
    (hA : 1 ≤ A) (hG : 0 ≤ G) (B Cₚ C Cₘ hi : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      let Q := q l
      let L := nextScale l
      let d := radius α 20 l
      let Rplus := radius α 40 l
      let R := innerRadius α l
      let Rout := radius α 60 l
      let M := PacketBudget.mass Cₘ l
      ∀ (T P c τ S f : ℝ) {N : ℝ → Mat} (F : Frame T N) (b : ℝ → ℝ)
        (O Y : Velocity) (Wb W : Path) (n : ℕ) (K : ℝ≥0),
      let ν := speed α (Q*P) T F.g
      let v := movingDrift α d M R (Q*P) F Wb O Y W
      TimeChange.Data T P c C τ l L Q F b →
      (∀ r ∈ Icc 0 T, Box (N r) (C*P)) →
      0 < f → f ≤ hi → S ∈ Icc 0 T → TimeChange.freq f T F.g S = Q ^ StripTimes.exponent α →
      Admissible S Wb → Spatial S (n+1) Wb → Admissible S W → Spatial S (n+1) W →
      Drift S K v → Transport S v W →
      Difference S v (forcing Y ν (cutoff R) (kc α d (εc α M)) (W-Wb)) Wb (W-Wb) →
      (∀ s ∈ Icc 0 S, ∀ x, ‖O s x‖ ≤ G * (Q ^ B * width α l ^ (-2*(α-1)/5))) →
      (∀ s ∈ Icc 0 S, ∀ x, ‖Y s x‖ ≤ G * (Q ^ Cₚ * Real.exp (-c₁ * L))) →
      (∀ s ∈ Icc 0 S, ∀ x, d + Q ^ Cₚ < |x.1| → Y s x = 0) →
      (∀ s ∈ Icc 0 S, Margins (Wb s)) →
      (∀ s ∈ Icc 0 S, ∀ i y, |step 1 i (Wb s) y| ≤ A) →
      (∀ x, |x.2| ≤ 86/100 → W S x = 1) →
      (∀ x, 114/100 ≤ |x.2| → W S x = 0) →
      (∀ x, Rplus < |x.1| → W S x = Wb S x) →
      ∀ t ∈ Icc 0 S,
        (∀ s ∈ Icc t S, ∀ i y, |step 1 i ((W-Wb) s) y| ≤ 1) →
        Margins (W t) ∧
        (∀ x ∈ tsupport ((W-Wb) t), |(v t x).1 - 2*longitudinal F t*x.1| ≤ Q^4) ∧
        tsupport ((W-Wb) t) ⊆
          {x : Point | |x.1| ≤ Rout/2 ∧ 85/100 ≤ |x.2| ∧ |x.2| ≤ 115/100} := by
  filter_upwards [radii_budget ha hu Cₚ, exterior_scales ha hc B Cₚ,
    scalar_scales α A G C hi] with l hr he hs
  obtain ⟨hd,hrp,hR,hR',hbudget⟩ := hr
  obtain ⟨ho',hy'⟩ := he
  obtain ⟨hQ,hC,hlarge,hT,hf'⟩ := hs
  dsimp only
  intro T P c τ S f N F b O Y Wb W n K
    hD hB hf hfmax hS hjoin hw hw' hW hW' hv h hdiff ho hy hy₀ hmargin
    hw₁ hg1 hg0 hterm t ht hsmall
  have hsub : Icc t S ⊆ Icc 0 S := Icc_subset_Icc_left ht.1
  have htime := hS.2.trans hD.time
  have hj := frame_slab ha hu (by linarith only [hd] : 0 < radius α 20 l) hD hf hQ
    (hf' f hfmax) hS hjoin (htime.trans hT) hA hlarge hC hB ht hw hw' hW hW'
    (fun s hs => hw₁ s (hsub hs)) hsmall
    (fun s hs x => (ho s (hsub hs) x).trans (mul_le_mul_of_nonneg_left ho' hG))
    (fun s hs x => (hy s (hsub hs) x).trans (mul_le_mul_of_nonneg_left hy' hG))
    hg1 hg0 (fun s hs => hmargin s (hsub hs)) hv h
  have ht' := hj t (left_mem_Icc.mpr ht.2)
  obtain ⟨hp,hder,hcomp⟩ := frame_frequency hD hf hS
  refine ⟨ht'.1,ht'.2,hdiff.uout (hW'.sub hw') hv ht (zero_lt_one.trans_le hR)
    ht'.1 (hmargin t ht) hp hder (hcomp t ht) (fun s hmem => (hj s hmem).2)
    ?_ ?_ (hbudget S hS.1 htime)⟩
  · intro x hx
    apply hterm x
    have hpow := Real.rpow_pos_of_pos (q_pos l) Cₚ
    linarith only [hd,hR,hR',hpow,hx]
  intro s hmem x hx
  apply hy₀ s hmem x
  have hpow := Real.rpow_pos_of_pos (q_pos l) Cₚ
  linarith only [hd,hrp,hR,hR',hpow,hx]

end GsqgSingular.EarlyProfile
