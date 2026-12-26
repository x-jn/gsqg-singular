/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowFirstProfile
public import GsqgSingular.OldFlowPlane

@[expose] public section

/-!
# Summing the exterior, period and Taylor errors in the first row
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame
open OldField (Uniform Profile scaled safe)
open PV.Convolution (exteriorVelocity)
set_option maxRecDepth 4096

variable {α δ Δ d ν L ε ξ η R K r A B C D k N : ℝ} {x p : Point}
    {g b Y G : Field}

def firstCost (B C D k K N : ℝ) := B+C*(1+K)+D*((2+k)*K+N)

theorem firstCost.nonneg (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hk : 0 ≤ k)
    (hK : 0 ≤ K) (hN : 0 ≤ N) : 0 ≤ firstCost B C D k K N := by
  unfold firstCost
  positivity

theorem first_cost_bound {h E J : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hk : 0 ≤ k)
    (hK : 0 ≤ K) (hN : 0 ≤ N) (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (hr : |r| ≤ 1) (hη : η ≤ K*ε) (he : E ≤ B*ε) (hξ : ξ ≤ N*h)
    (hj : J = C*(ε+η)+D*((1+(1+|r| * k))*η+ξ)) (hη' : 0 ≤ η) :
    E+J ≤ firstCost B C D k K N*(h+ε) := by
  have h₀ := mul_le_mul_of_nonneg_left (add_le_add (le_refl ε) hη) hC
  have h₁ : 1 + (1+|r| * k) ≤ 2+k := by
    linarith only [mul_le_of_le_one_left hk hr]
  have h₂ := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul h₁ hη hη' (show 0 ≤ 2+k by positivity)) hξ) hD
  rw [hj]
  unfold firstCost
  linarith only [he,h₀,h₂,mul_nonneg hB hh,mul_nonneg (mul_nonneg hC
    (show 0 ≤ 1+K by positivity)) hh,mul_nonneg (mul_nonneg hD hN) hε,
    mul_nonneg (mul_nonneg hD (show 0 ≤ (2+k)*K by positivity)) hh]

theorem trivial_residual (T δ t : ℝ) (U : Velocity) :
    (FirstStretch.trivialFrame T).residual δ U t = scaled δ (1,0) 0 (U t) := by
  funext z
  simp [Frame.residual,FirstStretch.trivialFrame,Frame.B,Frame.A,Frame.O,Frame.δ,scaled]

theorem zero_exterior (α d : ℝ) (p : Point) :
    exteriorVelocity α d (transpose p) 0 = 0 := by
  funext x
  simp [exteriorVelocity]

theorem no_layers (α : ℝ) : OldField.Layers α 4 0 ∅ 0 0 0 0 0 := by
  constructor <;> simp

set_option maxHeartbeats 700000 in
theorem first_linearization (ha : 1 < α) (hu : α < 2) :
    ∃ B C D : ℝ, 0 < B ∧ 0 < C ∧ 0 < D ∧
    ∀ {δ Δ d ν l r ξ k K N : ℝ} {p x : Point} {g b Y G : Field},
      1 ≤ l → 0 < Δ → 0 < d → 0 ≤ ν → dot p p = 1 →
      Measurable G → (∀ y, |G y| ≤ ν*Δ^α) → (∀ y, G (-y) = G y) →
      4*δ*l^6 ≤ 1 → ν*d^(-α)*l^6 ≤ (l⁻¹)^400 →
      Profile δ δ⁻¹ ((l⁻¹)^400) (1,0) g (rescale δ g) →
      δ^(α-1) ≤ K*(l⁻¹)^400 → 0 ≤ K → 0 ≤ N →
      Uniform 1 b → Uniform k Y → 0 ≤ r → r ≤ 1 → 0 ≤ ξ →
      ξ ≤ N*((l⁻¹)^30*r) →
      (∀ z ∈ Metric.closedBall (0:Point) δ⁻¹,
        |rescale δ g z - b z - r*Y z| ≤ ξ) →
      |x.1| ≤ l^6 → |x.2| ≤ 1/4 →
      let V := scaled δ (1,0) 0
        (δ^α • Synthesis.velocity α g + exteriorVelocity α (Δ*d) (transpose p) G)
      WaveDefect α l 1 r (firstCost B C D k K N) b Y V x := by
  obtain ⟨A,B,C,D,_,hB,hC,hD,h⟩ := OldField.physical_linearization ha hu
  refine ⟨B,C,D,hB,hC,hD,?_⟩
  intro δ Δ d ν l r ξ k K N p x g b Y G hl hΔ hd hν hp hG hG₁ hG₂
    hR htail hf hδ' hK hN hb hY hr hr' hξ hξ' hlocal hx hy V
  have hδ := hf.scale
  have hl' := zero_lt_one.trans_le hl
  have hR₁ := one_le_pow₀ hl (n := 6)
  have hx' : ‖x‖ ≤ l^6 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le hx (by linarith only [hy,hR₁])
  have hx₀ : x ∈ Causal.Exterior.box (l^6) := by
    rw [mem_closedBall_zero_iff]
    linarith only [hx',hR₁]
  have hx₁ : ‖x‖ ≤ δ⁻¹ / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← one_div,le_div_iff₀ hδ]
    linarith only [hR,mul_le_mul_of_nonneg_left hx' hδ.le]
  have h₀ : ‖fderiv ℝ (OldField.old α ∅ 0) 0 - (0:Mat)‖ ≤ 0 := by simp [OldField.old]
  have ht := h (no_layers α) (zero_lt_one.trans_le hR₁) hΔ hd hp hG hG₁ hG₂
    (by linarith only [hR] : 4*δ*l^6 ≤ 4/4) h₀ hf (Real.rpow_pos_of_pos hδ α).le
    hx₀ hx₁ hy hb hY hξ hlocal
  have he : δ ^ α * δ ^ (-α) = 1 := by
    rw [← Real.rpow_add hδ,add_neg_cancel,Real.rpow_zero]
  have he' : (δ⁻¹) ^ (1-α) = δ ^ (α-1) := by
    rw [Real.inv_rpow hδ.le,← Real.rpow_neg hδ.le,neg_sub]
  simp only [OldField.old,Finset.sum_empty,zero_add,mul_zero,zero_mul,he,one_smul,
    one_mul,he'] at ht
  have hε := pow_nonneg (inv_pos.mpr hl').le 400
  have h₃ : B*ν*d^(-α)*‖x‖ ≤ B*(l⁻¹)^400 := by
    rw [mul_assoc B ν, mul_assoc B]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hx'
      (mul_nonneg hν (Real.rpow_pos_of_pos hd _).le)).trans htail) hB.le
  have h₄ : B*ν*d^(-α) ≤ B*(l⁻¹)^400 := by
    rw [mul_assoc]
    have hn := mul_nonneg hν (Real.rpow_pos_of_pos hd (-α)).le
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right hn hR₁).trans htail) hB.le
  have h₅ := firstCost.nonneg hB.le hC.le hD.le hY.nonneg hK hN
  have h₆ := pow_nonneg (inv_pos.mpr hl').le 30
  have h₇ := pow_le_one₀ (inv_pos.mpr hl').le (inv_le_one_of_one_le₀ hl) (n := 30)
  have hr'' : |r| ≤ 1 := (abs_of_nonneg hr).trans_le hr'
  have hperiod := (Real.rpow_pos_of_pos hδ (α-1)).le
  unfold WaveDefect Defect
  rw [one_smul,one_smul,one_mul,one_mul]
  exact ⟨ht.1.trans ((first_cost_bound hB.le hC.le hD.le hY.nonneg hK hN
    (mul_nonneg h₆ hr) hε hr'' hδ' h₃ hξ' rfl hperiod).trans
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left hr h₇) le_rfl) h₅)),
    ht.2.trans (first_cost_bound hB.le hC.le hD.le hY.nonneg hK hN
      (mul_nonneg h₆ hr) hε hr'' hδ' h₄ hξ' rfl hperiod)⟩

end GsqgSingular.OldFlow
end
