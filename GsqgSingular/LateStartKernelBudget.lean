/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartPowers

@[expose] public section

/-!
# Summed kernel prices and the omitted degrees
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

variable {P : Moving} {G : Grid} {K ε L R J e d θ A η M Δ : ℝ} {m p : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (O : Observation (domain ε) m H) (S : P.Stretch) (D : KernelData ε m)
    (Z : ℕ → P.Paths G K (domain ε) m)
    {v : P.Paths G K (domain ε) m}

theorem kernel_early_small (h : Margin R e θ)
    (he : P.re ≤ e) (hy : P.D ≤ R)
    (hl : S.maxScale^m ≤ R) (hc : D.cost ≤ R) (hm : majorCost m ≤ R)
    (hA : 0 ≤ A) (hz : shellMass P.I p A Z ≤ R)
    (hv : P.sliceMass P.I v ≤ P.re *
      (kernelCost P.I p A S.maxScale D.cost 8 Z +
        1 * kernelCost P.I p A S.maxScale D.full.cost 8 Z)) :
    P.D * P.sliceMass P.I v ≤ θ := by
  have hr := h.pos
  have hs := pow_nonneg S.nonneg m
  have hq := D.cost_nonneg
  have hq' := D.full.cost_nonneg
  have hc' : D.full.cost ≤ R := hc
  have hn := majorCost_nonneg m
  have hz₀ := shellMass_nonneg Z hA P.I p
  refine (mul_le_mul_of_nonneg_left hv P.Dpos.le).trans ?_
  apply h.early (n := 7) (c := 128) (by decide) (by norm_num) (by norm_num) P.Dpos.le hy
    P.re_pos.le he
  unfold kernelCost orderCost
  calc
    _ ≤ R^3 * R * (8*R)^2 * R + 1*(R^3 * R * (8*R)^2 * R) := by gcongr
    _ = _ := by ring


theorem kernel_late_small (h : Margin J d θ)
    (hη : 0 ≤ η) (hη' : η ≤ J*d)
    (hL : 0 ≤ L) (hl : L^m ≤ J) (hc : D.cost ≤ J) (hm : majorCost m ≤ J)
    (ho : outerCost m ≤ J) (hM : 0 < M) (hd : D.cutoffCost M ≤ J*d)
    (hA : 0 ≤ A) (hz : shellMass P.J p A Z ≤ J)
    (hv : P.sliceMass P.J v ≤ P.r₀ *
      (kernelCost P.J p A L (D.cutoffCost M) 8 Z +
        kernelCost P.J p A L (D.full.cost * (2*(5+0)*η)) 32 Z +
        η * kernelCost P.J p A L D.full.cost 8 Z)) :
    P.r₀⁻¹ * outerCost m * P.sliceMass P.J v ≤ θ := by
  have hr := h.pos
  have he := h.2.1
  have hp := P.rpos
  have hq' := D.full.cost_nonneg
  have hc' : D.full.cost ≤ J := hc
  have hn := majorCost_nonneg m
  have hz₀ := shellMass_nonneg Z hA P.J p
  have hd₀ := D.cutoffCost_nonneg hM
  refine (mul_le_mul_of_nonneg_left hv
    (mul_nonneg (inv_pos.mpr hp).le (outerCost_pos m).le)).trans ?_
  rw [mul_assoc P.r₀⁻¹,mul_left_comm P.r₀⁻¹,← mul_assoc P.r₀⁻¹,inv_mul_cancel₀ hp.ne',one_mul]
  apply h.late (n := 8) (c := 10368) (by decide) (by norm_num) (by norm_num)
    (outerCost_pos m).le ho
  unfold kernelCost orderCost

  calc
    _ ≤ J^3 * (J*d) * (8*J)^2 * J +
          J^3 * (J*(2*(5+0)*(J*d))) * (32*J)^2 * J +
          J*d * (J^3 * J * (8*J)^2 * J) := by gcongr
    _ = 64 * J^7 * d + 10304 * J^8 * d := by ring
    _ ≤ 64 * J^8 * d + 10304 * J^8 * d := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h.1 (by decide : 7 ≤ 8)) (by norm_num)) he) le_rfl
    _ = _ := by ring

end GsqgSingular.LateStart
