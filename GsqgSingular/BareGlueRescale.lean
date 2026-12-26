/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueDrift
public import GsqgSingular.BareGlueCentral

@[expose] public section

/-!
# Uniform rescaling of a long prefix to the unit time interval
-/

noncomputable section
open Set Real
open scoped ContDiff
namespace GsqgSingular.BareGlue
open EarlyEnergy (Cb)
open EarlyProfile (Spatial)
open EarlyKernel (Kd)
open FourierDeriv (divergence)

variable {D d α t S M R A J G V H q : ℝ} {n i : ℕ} {f : Field}
  {u p g : Path} {U : Velocity} {χ b ν r : ℝ → ℝ}

theorem rescaled_mem (hq : 0 < q) : MapsTo (fun t => q*t) (Icc 0 (S/q)) (Icc 0 S) :=
  fun t ht => ⟨mul_nonneg hq.le ht.1,by
    change q*t ≤ S
    rw [mul_comm]
    exact (le_div_iff₀ hq).mp ht.2⟩

theorem rescaled_interior (hq : 0 < q) :
    MapsTo (fun t => q*t) (Ioo 0 (S/q)) (Ioo 0 S) :=
  fun t ht => ⟨mul_pos hq ht.1,by
    change q*t < S
    rw [mul_comm]
    exact (lt_div_iff₀ hq).mp ht.2⟩

theorem spatial_rescale (h : Spatial S n u) (hq : 0 < q) :
    Spatial (S/q) n (fun t => u (q*t)) := by
  refine ⟨fun t ht => h.1 _ (rescaled_mem hq ht),fun j hj => ?_⟩
  exact (h.2 j hj).comp ((continuous_const.mul continuous_fst).prodMk
    continuous_snd).continuousOn (fun _ hz => ⟨rescaled_mem hq hz.1,hz.2⟩)

theorem Track.rescale (h : Track S n u p) (hq : 0 < q) :
    Track (S/q) n (fun t => u (q*t)) (fun t => q • p (q*t)) := by
  refine ⟨spatial_rescale h.1 hq,
    spatial_smul (spatial_rescale h.2.1 hq) continuousOn_const,?_⟩
  intro t ht x
  have hr : HasDerivWithinAt (fun r => q*r) q (Icc 0 (S/q)) t :=
    (((hasDerivAt_id' t).const_mul q).hasDerivWithinAt).congr_deriv (mul_one _)
  exact ((h.2.2 _ (rescaled_mem hq ht) x).comp t hr (rescaled_mem hq)).congr_deriv
    (mul_comm _ _)

theorem drift_rescale (q a b : ℝ) (x : Point) :
    drift (q*a) (q*b) x = q • drift a b x := by
  ext <;> simp only [drift,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem velocity_rescale {U : Point → Point} {a b : ℝ} {x : Point}
    (hq : 0 < q) (h : ‖U x - drift a b x‖ ≤ V) :
    ‖(q • U) x - drift (q*a) (q*b) x‖ ≤ q*V := by
  rw [Pi.smul_apply,drift_rescale,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hq]
  exact mul_le_mul_of_nonneg_left h hq.le

theorem rescale_error {U Z : Point → Point} {a : ℝ} {p u g : Field} {x : Point}
    (hq : 0 < q) (h : q * |p x + advect U u x + a * advect Z g x| ≤ A) :
    |(q • p) x + advect (q • U) u x + (q*a) * advect Z g x| ≤ A := by
  simpa only [advect,Pi.smul_apply,map_smul,smul_eq_mul,mul_add,← mul_assoc] using
    (show |q*(p x + advect U u x + a * advect Z g x)| ≤ A from
      by rw [abs_mul,abs_of_pos hq]; exact h)


set_option maxHeartbeats 600000 in
theorem long_central_estimate {F : ℝ → ℝ}
    (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hD : 1 ≤ D)
    (hM : 8 ≤ M) (hs : 0 ≤ S) (hq : 1 ≤ q) (hS : S ≤ q)
    (hG : 1 ≤ G) (hH : 0 ≤ H) (hV : 1 ≤ V) (hJ : 1 ≤ J) (hA : 0 ≤ A)
    (hR : 11*D*(8*(q^2*G)) ≤ R)
    (hk : 69*(layers M:ℝ)*d ≤ D) (hc : 66*rampCost*layers M*(q*V) ≤ D)
    (hvol : (2*R*J)^2 ≤ exp M) (hjet : 2^40*(windowCost*J) ≤ exp M)
    (hprice : gain (price (q*H) α A) ≤ M)
    (hF : ContinuousOn F (Icc 0 S)) (hχ : ContinuousOn χ (Icc 0 S))
    (hFp : ∀ t ∈ Icc 0 S, 0 < F t)
    (hFd : ∀ t ∈ Ioo 0 S, HasDerivAt F (χ t * F t) t)
    (hFr : ∀ t ∈ Icc 0 S, ∀ u ∈ Icc t S, F t ≤ 2*F u)

    (hχH : ∀ t ∈ Icc 0 S, |χ t| ≤ H) (hχG : ∀ t ∈ Icc 0 S, 2*χ t ≤ G)
    (hν : ∀ t ∈ Icc 0 S, |ν t| ≤ H) (hB : ∀ t ∈ Icc 0 S, (b t)^2 ≤ 2*G)
    (hf : Track S 0 u p)
    (hg : ∀ t ∈ Icc 0 S, Cb 2 (g t) A)
    (hU : ∀ t ∈ Icc 0 S, ContDiff ℝ 1 (U t))
    (hdiv : ∀ t ∈ Icc 0 S, ∀ x, divergence (U t) x = 2*χ t)
    (hv : ∀ t ∈ Icc 0 S, ∀ x, ‖x‖ ≤ R → ‖U t x - drift (χ t) (b t) x‖ ≤ V)
    (hj : ∀ t ∈ Icc 0 S, ContDiff ℝ (40:ℕ) (u t) ∧ JetBound R 40 (u t) J)
    (hz : ∀ x, ‖x‖ ≤ R → u 0 x = 0)
    (he : ∀ t ∈ Icc 0 S, ∀ x, ‖x‖ ≤ R →
      q * |p t x + advect (U t) (u t) x + ν t * advect (Kd α d (u t)) (g t) x|
        ≤ exp (-49000*M)) :
    ∀ t ∈ Icc 0 S, JetBound (4*D) 12 (u t) (exp (-15000*M)) := by
  have hp := zero_lt_one.trans_le hq
  have ht : S / q ≤ 1 := (div_le_one hp).mpr hS
  have hm := rescaled_mem (S := S) hp
  have hc' : ContinuousOn (fun t : ℝ => q*t) (Icc 0 (S/q)) :=
    (continuous_const.mul continuous_id).continuousOn
  have hg' : 1 ≤ q^2*G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) hG
  have hH' : 0 ≤ q*H := mul_nonneg hp.le hH
  have hV' : 1 ≤ q*V := one_le_mul_of_one_le_of_one_le hq hV
  have hprice' : gain (price (q*H) α A) * (S / q) ≤ M :=
    (mul_le_of_le_one_right (gain_pos (price_nonneg ha hH' hA)).le ht).trans hprice
  have hF' (t : ℝ) (ht' : t ∈ Ioo 0 (S/q)) :
      HasDerivAt (fun s => F (q*s)) (q*χ (q*t) * F (q*t)) t := by
    have hd' := (hFd _ (rescaled_interior hp ht')).comp t ((hasDerivAt_id' t).const_mul q)
    exact hd'.congr_deriv (by ring)
  have hr' (t : ℝ) (ht' : t ∈ Icc 0 (S/q)) (s : ℝ) (hs' : s ∈ Icc t (S/q)) :
      F (q*t) ≤ 2*F (q*s) := by
    have hv' : s ∈ Icc 0 (S/q) := ⟨ht'.1.trans hs'.1,hs'.2⟩
    exact hFr _ (hm ht') _ ⟨mul_le_mul_of_nonneg_left hs'.1 hp.le,(hm hv').2⟩

  have hχ' (t : ℝ) (ht' : t ∈ Icc 0 (S/q)) : 2 * (q*χ (q*t)) ≤ q^2*G := by
    rw [← mul_assoc,mul_comm (2:ℝ) q,mul_assoc,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hχG _ (hm ht')).trans (le_mul_of_one_le_left (zero_le_one.trans hG) hq)) hp.le
  have hB' (t : ℝ) (ht' : t ∈ Icc 0 (S/q)) : (q*b (q*t))^2 ≤ 2*(q^2*G) := by
    rw [mul_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hB _ (hm ht')) (sq_nonneg _)
  have hdiv' (t : ℝ) (ht' : t ∈ Icc 0 (S/q)) (x : Point) :
      divergence (q • U (q*t)) x = 2 * (q*χ (q*t)) := by
    rw [div_mul (hU _ (hm ht')),hdiv _ (hm ht')]
    ring
  have scale (z : ℝ) (hz : |z| ≤ H) : |q*z| ≤ q*H := by
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hz hp.le
  have hmain := central_estimate
    (F := fun t => F (q*t)) (χ := fun t => q*χ (q*t)) (ν := fun t => q*ν (q*t))
    (b := fun t => q*b (q*t)) (U := fun t => q • U (q*t)) (g := fun t => g (q*t))
    ha hu hd hD hM (div_nonneg hs hp.le) ht hg' hH' hV' hJ hA hR hk hc hvol hjet hprice'
    (hF.comp hc' hm) (continuousOn_const.mul (hχ.comp hc' hm))
    (fun _ ht' => hFp _ (hm ht')) hF' hr' (fun _ ht' => scale _ (hχH _ (hm ht')))
    hχ' (fun _ ht' => scale _ (hν _ (hm ht'))) hB' (hf.rescale hp)

    (fun _ ht' => hg _ (hm ht'))
    (fun _ ht' => contDiff_const.smul (hU _ (hm ht'))) hdiv'
    (fun _ ht' x hx => velocity_rescale hp (hv _ (hm ht') x hx))
    (fun _ ht' => hj _ (hm ht')) (by simpa only [mul_zero] using hz)
    (fun _ ht' x hx => rescale_error hp (he _ (hm ht') x hx))
  intro t ht'
  have hs' : t/q ∈ Icc 0 (S/q) :=
    ⟨div_nonneg ht'.1 hp.le,div_le_div_of_nonneg_right ht'.2 hp.le⟩
  simpa only [mul_div_cancel₀ _ hp.ne'] using hmain _ hs'

end GsqgSingular.BareGlue

