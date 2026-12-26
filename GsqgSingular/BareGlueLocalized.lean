/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueMaskTime
public import GsqgSingular.BareGlueWindow
public import GsqgSingular.BareGlueLadder

@[expose] public section

/-!
# An energy sequence with one moving cutoff for each enlarged square
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.BareGlue
open EarlyEnergy (Joint area Test Cb)
open EarlyKernel (Kd)
open FourierDeriv (divergence)
open GlobalEnergy (box volume_box)

variable {D d α t S M R A J G V H : ℝ} {n i : ℕ} {f : Field}
  {u p g : Path} {U : Velocity} {χ b ν r : ℝ → ℝ}

theorem area_bound (hR : 0 ≤ R) (hf : Continuous f)
    (hh : ∀ x, f x ≠ 0 → ‖x‖ ≤ R ∧ |f x| ≤ J) : area f ≤ (2*R*J)^2 := by
  have hs : area f = ∫ x in box R, f x^2 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).symm
    have hv : f x = 0 := Classical.byContradiction fun h => hx (box_norm (hh x h).1)
    rw [hv,zero_pow (by decide)]
  have hc : IsCompact (box R) := isCompact_Icc
  rw [hs,mul_pow,← volume_box hR,← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on ((hf.pow 2).continuousOn.integrableOn_compact hc)
    (continuousOn_const.integrableOn_compact hc) hc.measurableSet ?_
  intro x _
  by_cases h : f x = 0
  · rw [h,zero_pow (by decide)]
    exact sq_nonneg _
  exact sq_le_sq.mpr ((hh x h).2.trans (le_abs_self _))

theorem mask_square (hD : 0 < D) (hn : 1 ≤ n) (ht : 0 ≤ t) (hb : 1 ≤ r t)
    (hW : r t ≤ 8*G) (hR : 11*D*(8*G) ≤ R) (i : ℕ) :
    area (layerMask D n r i t) ≤ (2*R)^2 := by
  have h₀ : 0 ≤ R := le_trans (mul_nonneg (by positivity)
    (zero_le_one.trans (hb.trans hW))) hR
  rw [← mul_one (2*R)]
  refine area_bound h₀ (mask_smooth _ _ _ _ _).continuous ?_
  intro x hx
  exact ⟨(mask_support hD hn ht hb hW hx).trans hR,
    (abs_of_nonneg (mask_mem _ _ _ _ _ _).1).trans_le (mask_mem _ _ _ _ _ _).2⟩


theorem mask_error (hD : 0 < D) (hn : 1 ≤ n) (ht : 0 ≤ t) (hb : 1 ≤ r t)
    (hW : r t ≤ 8*G) (hR : 11*D*(8*G) ≤ R) (hc : Continuous f)
    (ha : ∀ x, ‖x‖ ≤ R → |f x| ≤ J) (i : ℕ) :
    area (layerMask D n r i t * f) ≤ (2*R*J)^2 := by
  have h₀ : 0 ≤ R := le_trans (mul_nonneg (by positivity)
    (zero_le_one.trans (hb.trans hW))) hR
  refine area_bound (f := layerMask D n r i t * f) h₀ ((mask_smooth D n i t (r t)).continuous.mul hc) ?_
  intro x hx
  rw [Pi.mul_apply] at hx ⊢
  have hφ : layerMask D n r i t x ≠ 0 := left_ne_zero_of_mul hx
  have hh := (mask_support hD hn ht hb hW hφ).trans hR
  have hm : layerMask D n r i t x ∈ Icc (0:ℝ) 1 := mask_mem _ _ _ _ _ _
  rw [abs_mul,abs_of_nonneg hm.1]
  exact ⟨hh,(mul_le_of_le_one_left (abs_nonneg _) hm.2).trans (ha x hh)⟩


theorem localized_zero (hD : 0 < D) (hn : 1 ≤ n) (hb : 1 ≤ r 0)
    (hW : r 0 ≤ 8*G) (hR : 11*D*(8*G) ≤ R) (hz : ∀ x, ‖x‖ ≤ R → u 0 x = 0)
    (i : ℕ) : localized D n r u i 0 = 0 := by
  have he : layerMask D n r i 0 * u 0 = 0 := by
    funext x
    rw [Pi.mul_apply,Pi.zero_apply]
    by_cases hx : layerMask D n r i 0 x = 0
    · rw [hx,zero_mul]
    rw [hz x ((mask_support hD hn le_rfl hb hW hx).trans hR),mul_zero]
  rw [localized,he]
  simp [area]

theorem area_room (hR : 0 ≤ R) (hJ : 1 ≤ J) (h : (2*R*J)^2 ≤ exp M) :
    (2*R)^2 ≤ exp M :=
  (pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_right (show 0 ≤ 2*R by positivity) hJ) 2).trans h

theorem residual_room (hM : 0 ≤ M) (ha : area f ≤ exp M) :
    exp (-49000*M)^2 * area f ≤ exp (-90000*M) := by
  apply (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans
  rw [sq,← exp_add,← exp_add]
  exact exp_le_exp.mpr (by linarith)


theorem maskRate_cont (D : ℝ) (n i : ℕ) (t B b : ℝ) :
    Continuous (maskRate D n i t B b) := by
  have hc := (show ContDiff ℝ 1 smoothTransition from smoothTransition.contDiff).continuous_deriv
    le_rfl
  have hl : Continuous (level D n i t B) := by
    unfold level quadratic
    fun_prop
  have ht : Continuous (timeRate B b) := by
    unfold timeRate
    fun_prop
  exact (hc.comp hl).neg.mul (continuous_const.mul ht)

theorem localized_flux (hα : 1 < α) (hu : α < 2) (hd : 0 < d) (hD : 0 < D)
    (hn : 1 ≤ n) (hM : 0 ≤ M) (ht : t ∈ Icc (0:ℝ) 1)
    (hb : 1 ≤ r t) (hW : r t ≤ 8*G) (hR : 11*D*(8*G) ≤ R) (hR' : (2*R)^2 ≤ exp M)
    (hk : 69*n*d ≤ D) (hV : 1 ≤ V) (hc : 66*rampCost*n*V ≤ D)
    (hχ : |χ t| ≤ H) (hν : |ν t| ≤ H) (hB : (b t)^2 ≤ 2*G)
    (hf : ContDiff ℝ 1 (u t)) (hp : Continuous (p t)) (hg : Cb 2 (g t) A)
    (hU : ContDiff ℝ 1 (U t)) (hdiv : ∀ x, divergence (U t) x = 2*χ t)
    (hv : ∀ x, ‖x‖ ≤ R → ‖U t x - drift (χ t) (b t) x‖ ≤ V)
    (he : ∀ x, ‖x‖ ≤ R →
      |p t x + advect (U t) (u t) x + ν t * advect (Kd α d (u t)) (g t) x|
        ≤ exp (-49000*M)) (i : ℕ) :

    let Φ := layerMask D n r (i+1) t
    let B := maskRate D n (i+1) t (r t) (2*χ t*r t-G)
    2*EarlyEnergy.pair (Φ*u t) (weightedRate Φ B (u t) (p t)) ≤
      price H α A * localized D n r u i t + exp (-90000*M) := by
  intro Φ B
  let ψ := layerMask D n r i t
  have h₁ (x : Point) (hx : Φ x ≠ 0) : ‖x‖ ≤ R :=
    (mask_support hD hn ht.1 hb hW hx).trans hR
  have h₂ : 66*rampCost*n ≤ D := (le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans rampCost_one))
      (Nat.cast_nonneg _)) hV).trans hc
  have hψ : ContDiff ℝ 1 ψ := (mask_smooth D n i t (r t)).of_le (by simp)
  have hs (k : ℕ) : HasCompactSupport (layerMask D n r k t) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      fun _ hx => mem_closedBall_zero_iff.mpr ((mask_support hD hn ht.1 hb hW hx).trans hR)

  refine le_trans (flux hα hu hd hf hp hg (mask_cb hD hn ht hb h₂ (i+1))
    (hs (i+1)) (mask_mem _ _ _ _ _) (maskRate_cont _ _ _ _ _ _) hψ (hs i)
    (fun _ hx _ hy => mask_neighbor hD hd.le hn hk ht hb hx hy)
    hU hdiv hχ hν (fun x hx => mask_transport hD hn hB hb ht (i+1) (χ t) (U t)
      (hv x (h₁ x hx)) hc) (fun x hx => he x (h₁ x hx))) ?_
  exact add_le_add_right (residual_room hM ((mask_square hD hn ht.1 hb hW hR i).trans hR')) _

end GsqgSingular.BareGlue
