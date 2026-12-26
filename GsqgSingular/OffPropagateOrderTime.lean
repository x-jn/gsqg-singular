/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffPropagateOrderControl
public import GsqgSingular.Local

@[expose] public section

/-! # Lifespan bounds uniform up to the inactive endpoint -/

noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.OffCenter.Order

open Galerkin LogTriad UniformDecay

variable {α β μ s S T t : ℝ} {f : Field} {θ : Path} {u : Velocity}

/-- Any earlier time on the same maximal trajectory can be used as
the starting time in the estimate. -/
theorem necessary (ha : 1 < α) (hu : α ≤ 2) (hb : α ≤ β)
    (hμ : 1 + β < μ) (_hs : μ < s) (hs₁ : s ≤ 5)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (ht : t ∈ Ico 0 T) :
    s - μ ≤ loss α β μ s (θ t) * (T - t) := by
  have hd : Diverges α θ T := Lifetime.maximal_divergence
    (Stability.unique_closed ha hu) (uniformDuration ha hu)
    (Lifetime.integral_control ha hu (energyEstimate ha hu 4)) hm hT
  have hT₀ := ht.1.trans_lt ht.2
  have sol (r : ℝ) (hr : 0 < r) (hrT : r < T) : Solves α f r θ u :=
    hm.solves r hr (((ENNReal.ofReal_lt_ofReal_iff hT₀).mpr hrT).trans_eq hT.symm)
  have reg (r : ℝ) (hr : 0 < r) (hrT : r < T) : Regular r θ :=
    ⟨hr,(sol r hr hrT).smooth,(sol r hr hrT).periodic⟩
  rw [loss_eq]
  by_contra! h
  let x := Real.sqrt (LogRate.energy s (fourier (θ t)))
  have hc : Continuous (fun p : ℝ => speed α β μ * p * (T-t)) := by fun_prop
  have ho : ∀ᶠ p in 𝓝[>] x, speed α β μ * p * (T-t) < s - μ :=
    (hc.continuousAt.continuousWithinAt (s := Ioi x)).eventually (gt_mem_nhds h)
  have he : ∀ᶠ p in 𝓝[>] x, x < p := self_mem_nhdsWithin
  obtain ⟨P,hP,hPT⟩ := (he.and ho).exists
  have hp₀ : 0 < P := (Real.sqrt_nonneg _).trans_lt hP
  obtain ⟨r,hr,hrA⟩ := Wiener.arbitrarily_large ha hu hT₀ reg hd ht.2 (scale β μ * P)
  have htr := (le_max_right _ _).trans_lt hr.1
  have hr₀ := ht.1.trans_lt htr
  have hre := Lifetime.restart (sol r hr₀ hr.2) ht.1 htr
  have hB : speed α β μ * P * (r-t) ≤ s - μ :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2.le t)
      (mul_nonneg (speed_nonneg hu hμ) hp₀.le)).trans hPT.le
  have hbound := controlled ha hu hb hμ hs₁ hre hP hB (right_mem_Icc.mpr (sub_nonneg.mpr htr.le))
  exact hrA.not_ge (by simpa only [sub_add_cancel] using hbound)

/-- Passage to extended nonnegative reals. A finite lifespan forces
positivity of the denominator, which justifies ordinary division. -/
theorem bound_of_finite {K L : ℝ} (ha : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f)
    (hL : 0 < L)
    (h : ∀ {T : ℝ} {θ : Path} {u : Velocity}, Maximal α f θ u →
      lifetime α f = ENNReal.ofReal T → 0 < T → θ 0 = f → L ≤ K * T) :
    ENNReal.ofReal L / ENNReal.ofReal K ≤ lifetime α f := by
  obtain ⟨p,v,hm,_⟩ := localTheory ha hu f hf
  by_cases hinf : lifetime α f = ⊤
  · rw [hinf]
    exact le_top
  let T := (lifetime α f).toReal
  have hp : 0 < T := ENNReal.toReal_pos hm.positive.ne' hinf
  have he : lifetime α f = ENNReal.ofReal T := (ENNReal.ofReal_toReal hinf).symm
  obtain ⟨r,hr,hrT⟩ := exists_between hp
  have hinit :=
    (hm.solves r hr (((ENNReal.ofReal_lt_ofReal_iff hp).mpr hrT).trans_eq he.symm)).initial
  have hk := h hm he hp hinit
  have hn : 0 < K := pos_of_mul_pos_left (hL.trans_le hk) hp.le
  rw [he, ← ENNReal.ofReal_div_of_pos hn]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hn).mpr (hk.trans_eq (mul_comm _ _)))

/-- For any 1+α < μ < s ≤ 5 the estimate is valid with β=α.
When s>3 and μ>3 one can take β=2 independently of α. -/
theorem lifespan (ha : 1 < α) (hu : α ≤ 2) (hb : α ≤ β)
    (hμ : 1 + β < μ) (hs : μ < s) (hs₁ : s ≤ 5) (hf : SmoothPeriodic f) :
    ENNReal.ofReal (s - μ) / ENNReal.ofReal (loss α β μ s f) ≤ lifetime α f := by
  apply bound_of_finite ha hu hf (sub_pos.mpr hs)
  intro T θ u hm hT hT₀ hi
  simpa only [hi,sub_zero] using necessary ha hu hb hμ hs hs₁ hm hT
    (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,hT₀⟩)

theorem infinite_of_zero_loss (ha : 1 < α) (hu : α ≤ 2) (hb : α ≤ β)
    (hμ : 1 + β < μ) (hs : μ < s) (hs₁ : s ≤ 5) (hf : SmoothPeriodic f)
    (hz : loss α β μ s f = 0) : lifetime α f = ⊤ := by
  have h := lifespan ha hu hb hμ hs hs₁ hf
  rw [hz,ENNReal.ofReal_zero,div_eq_mul_inv,ENNReal.inv_zero,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs)).ne'] at h
  exact top_unique h

/-- Existence on the actual closed slab strictly below the bound,
including the cases where loss vanishes. -/
theorem smooth_interval (ha : 1 < α) (hu : α ≤ 2) (hb : α ≤ β)
    (hμ : 1 + β < μ) (hs : μ < s) (hs₁ : s ≤ 5) (hf : SmoothPeriodic f)
    (hS : 0 < S) (ht : loss α β μ s f * S < s - μ) :
    ExistsThrough α f S := by
  rw [through_iff ha hu hf hS]
  by_cases hz : loss α β μ s f = 0
  · rw [infinite_of_zero_loss ha hu hb hμ hs hs₁ hf hz]
    exact ENNReal.ofReal_lt_top
  have hn : 0 ≤ loss α β μ s f := by
    rw [loss_eq]
    exact mul_nonneg (speed_nonneg hu hμ) (Real.sqrt_nonneg _)
  have hp := hn.lt_of_ne (Ne.symm hz)
  have hl := lifespan ha hu hb hμ hs hs₁ hf
  rw [← ENNReal.ofReal_div_of_pos hp] at hl
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff
    (div_pos (sub_pos.mpr hs) hp)).mpr
      ((lt_div_iff₀ hp).mpr ((mul_comm _ _).trans_lt ht))) hl

/-- A concrete order-four bound uniform over the singular range. -/
def constantFour : ℝ := 2048 * embedding 2 (7/2) * Real.sqrt (Real.exp (1/2))

theorem constantFour_pos : 0 < constantFour :=
  mul_pos (mul_pos (by norm_num) (embedding_pos (by norm_num))) (Real.sqrt_pos.mpr (Real.exp_pos _))

theorem loss_four (α : ℝ) (f : Field) :
    2 * loss α 2 (7/2) 4 f =
      constantFour * (2-α) * Real.sqrt (hsEnergy 4 (fourier f)) := by
  have hf : square 4 f = hsEnergy 4 (fourier f) := by simpa using square_nat 4 f
  unfold loss constantFour
  rw [hf,show (4:ℝ) - 7/2 = 1/2 by norm_num,Real.sqrt_mul (Real.exp_pos _).le]
  ring

theorem necessary_four (ha : 1 < α) (hu : α ≤ 2) (hm : Maximal α f θ u)
    (hT : lifetime α f = ENNReal.ofReal T) (ht : t ∈ Ico 0 T) :
    1 ≤ constantFour * (2-α) * Real.sqrt (hsEnergy 4 (fourier (θ t))) * (T-t) := by
  have h := necessary (μ := 7/2) (s := 4) ha hu hu
    (by norm_num) (by norm_num) (by norm_num) hm hT ht
  rw [← loss_four,mul_assoc]
  linarith only [h]

theorem lifespan_four (ha : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f) :
    (ENNReal.ofReal (constantFour * (2-α) * Real.sqrt (hsEnergy 4 (fourier f))))⁻¹ ≤
      lifetime α f := by
  rw [← one_div,← ENNReal.ofReal_one]
  apply bound_of_finite ha hu hf zero_lt_one
  intro T θ u hm hT hT₀ hi
  simpa only [hi,sub_zero] using necessary_four ha hu hm hT
    (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,hT₀⟩)

end GsqgSingular.OffCenter.Order
