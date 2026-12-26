/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.EarlyKernelEnergy
public import GsqgSingular.EarlyKernelLocality
public import GsqgSingular.EarlyEnergyKernel

@[expose] public section

/-!
# Localized commutator for the exact square velocity
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.BareGlue
open EarlyEnergy EarlyKernel
open EarlyProfile (conv)
open GlobalEnergy (step)
open PV.Convolution (component)
attribute [local instance] EarlyEnergy.planeHaar

variable {α d A B : ℝ} {f a ψ : Field}

private theorem finite_step (hc : ContDiff ℝ 1 f) (ht : HasCompactSupport f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i x, |step 1 i f x| ≤ A := by
  have h (i : Bool) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, |step 1 i f x| ≤ A := by
    have hi : Test (step 1 i f) :=
      jet_test (n := 1) (by simpa using hc) ht (w := [i]) le_rfl
    obtain ⟨A,hA⟩ := hi.compact.isCompact.exists_bound_of_continuousOn hi.cont.continuousOn
    refine ⟨|A|,abs_nonneg _,fun x => ?_⟩
    by_cases hx : step 1 i f x = 0
    · rw [hx,abs_zero]
      exact abs_nonneg _
    exact (hA x (subset_tsupport _ hx)).trans (le_abs_self _)
  obtain ⟨C,hC,hC'⟩ := h false
  obtain ⟨D,hD,hD'⟩ := h true
  refine ⟨max C D,hC.trans (le_max_left _ _),fun i x => ?_⟩
  cases i
  · exact (hC' x).trans (le_max_left _ _)
  exact (hD' x).trans (le_max_right _ _)

theorem pair_uniform (ht : Test f) {v : Field} (h : ∀ x, |v x| ≤ A) :
    |pair f v| ≤ (∫ x, |f x|)*A := by
  rw [pair,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (ht.abs.integrable.mul_const A)
    (Eventually.of_forall fun x => ?_)).trans_eq
  · rw [integral_mul_const]
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)

theorem compact_diagonal (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hc : ContDiff ℝ 1 f) (ht : HasCompactSupport f)
    (hB : Coefficient a B) (i : Bool) :
    |pair (f*a) (fun x => component i (Kd α d f x))| ≤ cost α*B*area f := by
  obtain ⟨A,hA,h₁⟩ := finite_step hc ht
  have hF : Test f := ⟨hc.continuous,ht⟩
  have hp := hF.mul hB.cont
  let J := ∫ x, |(f*a) x|
  have hε : Tendsto (fun ε : ℝ => cost α*B*area f + J*(4*cost α*ε^(2-α)*A))
      (𝓝[>] 0) (𝓝 (cost α*B*area f)) := by
    have hδ : Tendsto (fun ε : ℝ => ε^(2-α)) (𝓝[>] 0) (𝓝 0) := by
      have hh : ContinuousAt (fun ε : ℝ => ε^(2-α)) 0 :=
        continuousAt_id.rpow_const (Or.inr (sub_pos.mpr hb).le)
      simpa only [Real.zero_rpow (sub_pos.mpr hb).ne'] using
        (hh.continuousWithinAt (s := Ioi 0)).tendsto
    simpa using (((hδ.const_mul (4*cost α)).mul_const A).const_mul J).const_add
      (cost α*B*area f)

  refine ge_of_tendsto hε ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε'
  have hε₀ : 0 < ε := hε'
  let F := fun x => component i (Kd α d f x)
  let G := fun x => component i (conv (kc α d ε) f x)
  have hq : |pair (f*a) G| ≤ cost α*B*area f := by
    unfold G
    rw [conv_eq_act α hd hε₀ hF.cont i]
    exact act_diagonal (kcComp_test α hd hε₀ i) (kc_local ha hb hd hε₀ i).bound hF hB
  have hD : ∀ x, |(F-G) x| ≤ 4*cost α*ε^(2-α)*A := fun _ =>
    error_component ha hb hd hε₀ hc hA (fun b y _ => h₁ b y) i
  have hF' : Continuous F := by
    have hk := (Kd_regular ha hb hd (n:=0) (by simpa using hc)).continuous
    cases i
    · exact hk.fst
    exact hk.snd
  have hG' : Continuous G := by
    have hk := (conv_smooth α hd hε₀ hc.continuous).continuous
    cases i
    · exact hk.fst
    exact hk.snd
  have hh := pair_uniform hp hD
  rw [pair_sub hp hF' hG'] at hh
  exact (by
    have hs := abs_sub_abs_le_abs_sub (pair (f*a) F) (pair (f*a) G)
    exact (sub_le_iff_le_add'.mp (hs.trans hh)).trans (add_le_add_left hq _))

/-- The previous cutoff is identically one on the d-neighborhood of
the coefficient. Only its localized energy enters the right hand side. -/
theorem local_diagonal (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 ψ) (ht : HasCompactSupport ψ)
    (hB : Coefficient a B) (hψ : ∀ x, a x ≠ 0 → ∀ y, ‖x-y‖ ≤ d → ψ y = 1)
    (i : Bool) :
    |pair (f*a) (fun x => component i (Kd α d f x))| ≤ cost α*B*area (ψ*f) := by
  refine le_trans (le_of_eq (congrArg (|·|) ?_))
    (compact_diagonal ha hb hd (hc.mul hf) ht.mul_right hB i)
  unfold pair
  congr 1
  funext x
  by_cases hx : a x = 0
  · simp only [Pi.mul_apply,hx,mul_zero,zero_mul]
  have h : Kd α d f x = Kd α d (ψ*f) x :=
    Kd_agree ha hb hd (c := 0) fun y hy => by simp [hψ x hx y hy]
  change f x * a x * component i (Kd α d f x) =
    ψ x * f x * a x * component i (Kd α d (ψ*f) x)
  rw [h,hψ x hx x (by simpa using hd.le),one_mul]

end GsqgSingular.BareGlue
