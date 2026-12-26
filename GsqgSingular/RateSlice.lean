/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RateExample
public import GsqgSingular.EndpointTime
public import GsqgSingular.DatumScale

@[expose] public section

/-!
# Prescribing the observation time in the obstruction

The equation is reversible under joint negation of time and scalar.
The overlap continuation argument permits a given field to occur at an
interior point of a genuine smooth solution. In particular the large
instantaneous rates near the endpoint can occur at any prescribed time
of any fixed closed interval.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal ContDiff
namespace GsqgSingular
open Galerkin

variable {α S t : ℝ} {m : ℕ} {f : Field} {θ : Path} {u : Velocity}

/-- Time reversal on a closed interval, including the one-sided derivatives. -/
theorem Solves.reverse (h : Solves α f S θ u) :
    Solves α (-(θ S)) S (fun t => -(θ (S-t))) (fun t => -(u (S-t))) := by
  have hm : MapsTo (fun t : ℝ => S - t) (Icc 0 S) (Icc 0 S) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  let g : ℝ × Point → ℝ × Point := fun p => (S - p.1,p.2)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hmap : MapsTo g (Icc 0 S ×ˢ univ) (Icc 0 S ×ˢ univ) :=
    fun _ hp => ⟨hm hp.1, mem_univ _⟩
  refine ⟨h.positive, by simp, (h.smooth.comp hg.contDiffOn hmap).neg,
    (h.velocitySmooth.comp hg.contDiffOn hmap).neg, ?_, ?_, ?_, ?_⟩
  · intro t ht x k
    simp only [Pi.neg_apply, h.periodic _ (hm ht) x k]
  · intro t ht x k
    simp only [Pi.neg_apply, h.velocityPeriodic _ (hm ht) x k]
  · intro t ht
    simpa only [neg_one_smul] using Rescale.velocity_smul (-1:ℝ) (h.law _ (hm ht))
  · intro t ht x
    have ht' : HasDerivWithinAt (fun r : ℝ => S - r) (-1) (Icc 0 S) t :=
      ((hasDerivAt_id' t).const_sub S).hasDerivWithinAt
    have hd := ((h.transport _ (hm ht) x).comp t ht' hm).neg
    have he : fderiv ℝ (-(θ (S-t))) x ((-(u (S-t))) x) =
        fderiv ℝ (θ (S-t)) x (u (S-t) x) := by
      rw [fderiv_neg, Pi.neg_apply]
      change -(fderiv ℝ (θ (S-t)) x (-(u (S-t) x))) = _
      rw [map_neg,neg_neg]
    rw [he]
    simp only [mul_neg_one,neg_neg] at hd
    exact hd

/-- A field with enough regular time in both directions occurs at the
prescribed interior time. No jets have to be matched by hand. -/
theorem realize_slice (hα : 1 < α) (hu : α ≤ 2) (hf : Datum f)
    (ht : t ∈ Ioo 0 S) (hb : ExistsThrough α (-f) t) (ha : ExistsThrough α f (S-t)) :
    ∃ g ψ v, Datum g ∧ Maximal α g ψ v ∧ Solves α g S ψ v ∧ ψ t = f := by
  obtain ⟨θ,u,h⟩ := hb
  have hr := h.reverse
  have hrt : -(θ (t-t)) = f := by rw [sub_self,h.initial,neg_neg]
  have hmem : t ∈ Icc 0 t := right_mem_Icc.mpr ht.1.le
  have hg : Datum (-(θ t)) :=
    ⟨hr.initial ▸ Lifetime.slice hr (left_mem_Icc.mpr ht.1.le), by
      rw [← hr.mean_eq hmem, hrt,hf.mean_zero]⟩
  obtain ⟨ψ,v,hmax,_⟩ := localTheory hα hu _ hg.regular
  have hψ : ψ t = f := ((hmax.unique _ _ _ hr).1 hmem).symm.trans hrt
  refine ⟨_,ψ,v,hg,hmax,hmax.solves _ (ht.1.trans ht.2) (hmax.extendible _ ?_),hψ⟩
  obtain ⟨T,hT,hb'⟩ := Lifetime.lt_lifetime_iff.mp (hmax.extendible t ⟨_,_,hr⟩)
  have hsol := hmax.solves T (ht.1.trans hT) (hmax.extendible T hb')
  by_cases hST : S ≤ T
  · exact ⟨_,_,Lifetime.restrict hsol (ht.1.trans ht.2) hST⟩
  rw [← hψ] at ha
  simpa only [show t + (S - t) = S by ring] using Lifetime.extend_from_interior
    (Stability.unique_closed hα hu) hsol ht.1.le hT
    (sub_lt_sub_right (lt_of_not_ge hST) t) ha

/-- Exact two-sided criterion for prescribing a smooth observation. -/
theorem realize_slice_iff (hα : 1 < α) (hu : α ≤ 2) (hf : Datum f) (ht : t ∈ Ioo 0 S) :
    (∃ g ψ v, Datum g ∧ Maximal α g ψ v ∧ Solves α g S ψ v ∧ ψ t = f) ↔
      ExistsThrough α (-f) t ∧ ExistsThrough α f (S-t) := by
  constructor
  · rintro ⟨g,ψ,v,_,_,h,rfl⟩
    exact ⟨⟨_,_,(Lifetime.restrict h ht.1 ht.2.le).reverse⟩,
      ⟨_,_,Lifetime.restart h ht.1.le ht.2⟩⟩
  · exact fun h => realize_slice hα hu hf ht h.1 h.2

namespace RateExample

private theorem energy_five_le (hf : SmoothPeriodic f) (hm : 5 ≤ m) :
    hsEnergy 5 (fourier f) ≤ hsEnergy m (fourier f) :=
  (Wiener.summable_hs hf 5).tsum_le_tsum (fun k =>
    mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg (freq k))) hm)
      (sq_nonneg _)) (Wiener.summable_hs hf m)

private theorem energy_neg (m : ℕ) (f : Field) :
    hsEnergy m (fourier (-f)) = hsEnergy m (fourier f) := by
  have he (k : Mode) : fourier (-f) k = -fourier f k := by
    simpa using Rescale.fourier_smul (-1:ℝ) f k
  simp only [hsEnergy,he,norm_neg]

private theorem time_bound (hα : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f)
    (he : hsEnergy 5 (fourier f) ≤ cap m) (ht : t ∈ Ioc 0 S)
    (hb : (2 - α) * 1024 * Wiener.embedding * Real.sqrt (Real.exp 5 * cap m) * S < 1) :
    ExistsThrough α f t := by
  have ha := LogRate.speed_nonneg hu
  apply smoothTime hα hu hf ht.1
  exact lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (Real.exp_pos 5).le)) ha)
    ht.2 ht.1.le (mul_nonneg ha (Real.sqrt_nonneg _))) hb

/-- Absolute bounds at a chosen interior time. When the fixed order is at
least five, no amplitude rescaling is needed even for long intervals as
the exponent tends to two. -/
theorem prescribed_slice (hα : 1 < α) (hu : α < 2) (hm : 5 ≤ m) (ht : t ∈ Ioo 0 S)
    (hb : (2 - α) * 1024 * Wiener.embedding * Real.sqrt (Real.exp 5 * cap m) * S < 1)
    (N : ℝ) :
    ∃ g θ u, Datum g ∧ Maximal α g θ u ∧ Solves α g S θ u ∧
      (∃ p q r : Mode, p+q+r=0 ∧ freq p = 1 ∧ N ≤ freq q ∧
        θ t = initial m p q r ∧ fourier (θ t) q ≠ 0) ∧
      wiener α (θ t) ≠ ⊤ ∧ (wiener α (θ t)).toReal ≤ 12 ∧
      hsEnergy m (fourier (θ t)) ≤ cap m ∧
      2 * (m : ℝ) ≤ deriv (fun s => hsEnergy m (fourier (θ s))) t := by
  obtain ⟨f,hf,hsp,hfin,ha,he,hd⟩ := data hα hu (le_trans (by decide : 2 ≤ 5) hm) N
  have hneg : SmoothPeriodic (-f) := ⟨hf.regular.1.neg, fun x k => by
    simp only [Pi.neg_apply,hf.regular.2 x k]⟩
  have he₅ := (energy_five_le hf.regular hm).trans he
  have hb' := time_bound hα hu.le hneg ((energy_neg 5 f).trans_le he₅) ⟨ht.1,ht.2.le⟩ hb
  have ha' := time_bound hα hu.le hf.regular he₅
    ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1.le⟩ hb
  obtain ⟨g,θ,u,hg,hmax,h,htf⟩ := realize_slice hα hu.le hf ht hb' ha'
  refine ⟨g,θ,u,hg,hmax,h,?_⟩
  have hder := ((h.hs_derivative m (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).deriv
  rw [hder,htf]
  exact ⟨hsp,hfin,ha,he,hd⟩

/-- A positive scalar multiple of any datum can be realized at a
prescribed time of any fixed smooth interval. -/
theorem small_scale (hα : 1 < α) (hu : α ≤ 2) (hf : Datum f)
    (ht : t ∈ Ioo 0 S) :
    ∃ a : ℝ, 0 < a ∧ ∃ g ψ v, Datum g ∧ Maximal α g ψ v ∧ Solves α g S ψ v ∧
      ψ t = a • f := by
  have hneg : SmoothPeriodic (-f) := ⟨hf.regular.1.neg, fun x k => by
    simp only [Pi.neg_apply,hf.regular.2 x k]⟩
  obtain ⟨T,θ,u,h⟩ := Lifetime.initial_existence (uniformDuration hα hu) hf.regular
  obtain ⟨T',ψ,v,h'⟩ := Lifetime.initial_existence (uniformDuration hα hu) hneg
  let a := min (T / (S-t)) (T' / t)
  have ha : 0 < a := lt_min (div_pos h.positive (sub_pos.mpr ht.2)) (div_pos h'.positive ht.1)
  refine ⟨a,ha,realize_slice hα hu (DatumScale.datum ha hf) ht ?_ ?_⟩
  · rw [← smul_neg,Rescale.existsThrough_iff ha]
    exact ⟨_,_,Lifetime.restrict h' (mul_pos ht.1 ha)
      ((mul_comm t a).trans_le ((le_div_iff₀ ht.1).mp (min_le_right _ _)))⟩
  · rw [Rescale.existsThrough_iff ha]
    exact ⟨_,_,Lifetime.restrict h (mul_pos (sub_pos.mpr ht.2) ha)
      ((mul_comm (S-t) a).trans_le ((le_div_iff₀ (sub_pos.mpr ht.2)).mp (min_le_left _ _)))⟩

theorem energy_smul (a : ℝ) (m : ℕ) (f : Field) :
    hsEnergy m (fourier (a • f)) = a ^ 2 * hsEnergy m (fourier f) := by
  rw [hsEnergy,hsEnergy,← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [Rescale.fourier_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem rate_smul (a α : ℝ) (m : ℕ) (f : Field) :
    energyRate α m (fourier (a • f)) = a ^ 3 * energyRate α m (fourier f) := by
  have h (k : Mode) : rhs α (fourier (a • f)) (fourier (a • f)) k =
      (a:ℂ)^2 * rhs α (fourier f) (fourier f) k := by
    rw [rhs,rhs,← tsum_mul_left]
    apply tsum_congr
    intro p
    rw [rhsTerm,rhsTerm,Rescale.fourier_smul,Rescale.fourier_smul]
    ring
  rw [energyRate,energyRate,← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [h,Rescale.fourier_smul,Complex.star_def,map_mul,Complex.conj_ofReal]
  rw [show (a:ℂ) * starRingEnd ℂ (fourier f k) *
      ((a:ℂ)^2 * rhs α (fourier f) (fourier f) k) =
      ((a^3:ℝ):ℂ) * (starRingEnd ℂ (fourier f k) * rhs α (fourier f) (fourier f) k) by
        push_cast; ring,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

/-- At any prescribed observation time the relative lower bound is
independent of the exponent, interval length and frequency floor. An
amplitude reduction is allowed here, unlike in `prescribed_slice`. -/
theorem relative_at_time (hα : 1 < α) (hu : α < 2) (hm : 2 ≤ m) (ht : t ∈ Ioo 0 S)
    (N : ℝ) :
    ∃ g θ u, Datum g ∧ Maximal α g θ u ∧ Solves α g S θ u ∧
      (∃ q, N ≤ freq q ∧ fourier (θ t) q ≠ 0) ∧ wiener α (θ t) ≠ ⊤ ∧
      (m:ℝ) / (12 * cap m) * (wiener α (θ t)).toReal * hsEnergy m (fourier (θ t)) <
        deriv (fun s => hsEnergy m (fourier (θ s))) t := by
  obtain ⟨f,hf,⟨p,q,r,_,_,hN,_,hq⟩,_,hA,hE,hd⟩ := data hα hu hm N
  obtain ⟨a,ha,g,θ,u,hg,hmax,h,htf⟩ := small_scale hα hu.le hf ht
  have hder := ((h.hs_derivative m (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).deriv
  refine ⟨g,θ,u,hg,hmax,h,⟨q,hN,?_⟩,
    Wiener.finite hα hu.le (Lifetime.slice h (Ioo_subset_Icc_self ht)),?_⟩
  · rw [htf,Rescale.fourier_smul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hq
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hcap := cap_pos m
  let B := (m:ℝ) / (12 * cap m)
  have hB : 0 < B := by unfold B; positivity
  have hn : 0 ≤ hsEnergy m (fourier f) :=
    tsum_nonneg (fun k => mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _))
  have hsmall := mul_le_mul (mul_le_mul_of_nonneg_left hA hB.le) hE hn (by positivity)
  rw [mul_assoc B 12,show B * (12 * cap m) = (m:ℝ) from div_mul_cancel₀ _ (by positivity)]
    at hsmall
  have hlt := hsmall.trans_lt (show (m:ℝ) < energyRate α m (fourier f) by linarith only [hm',hd])
  rw [hder,htf,DatumScale.wiener_smul ha,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,
    energy_smul,rate_smul]
  exact lt_of_eq_of_lt (by unfold B; ring)
    (mul_lt_mul_of_pos_left hlt (show 0 < a^3 by positivity))

/-- No endpoint factor tending to zero works even if both the smooth
solution interval and the interior observation time are prescribed. -/
theorem no_prefactor_at_time (hm : 2 ≤ m) (ht : t ∈ Ioo 0 S)
    {c : ℝ → ℝ} (hc : Tendsto c (𝓝[<] 2) (𝓝 0)) :
    ¬ ∀ᶠ α : ℝ in 𝓝[<] 2, ∀ g θ u, Datum g → Maximal α g θ u → Solves α g S θ u →
        deriv (fun s => hsEnergy m (fourier (θ s))) t ≤
          c α * (wiener α (θ t)).toReal * hsEnergy m (fourier (θ t)) := by
  intro h
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hcap := cap_pos m
  have hB : 0 < (m:ℝ) / (12 * cap m) := by positivity
  have hα : ∀ᶠ α : ℝ in 𝓝[<] 2, α ∈ Ioo 1 2 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨α,hα',hc',h'⟩ := (hα.and ((hc.eventually (gt_mem_nhds hB)).and h)).exists
  obtain ⟨g,θ,u,hg,hmax,hs,_,_,hd⟩ := relative_at_time hα'.1 hα'.2 hm ht 1
  have hn : 0 ≤ hsEnergy m (fourier (θ t)) :=
    tsum_nonneg (fun k => mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _))
  exact hd.not_ge ((h' g θ u hg hmax hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_of_lt hc') ENNReal.toReal_nonneg) hn))

end RateExample
end GsqgSingular
