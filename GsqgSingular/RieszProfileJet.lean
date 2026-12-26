/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszSignedTorus

@[expose] public section

/-!
# Differentiating a folded wave

A vertical derivative lands on the periodic source. Splitting the
source into two reflected components changes the sign of the
reflected term once per derivative.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff ComplexConjugate
namespace GsqgSingular.Riesz
open Band (Bump)
open GraphLevel (signedDensity)

variable {α L k t ρ ε : ℝ} {φ F f : ℝ → ℝ} {e : ℝ → ℂ}

theorem smooth_jet (hf : ContDiff ℝ ∞ f) (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j f) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

theorem periodic_jet (hp : Function.Periodic F L) (j : ℕ) :
    Function.Periodic (iteratedDeriv j F) L := by
  intro t
  have h := congrFun (iteratedDeriv_comp_add_const j F L) t
  rw [show (fun y => F (y+L)) = F from funext hp] at h
  exact h.symm

theorem foldedAction_jet (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hk : k ≠ 0)
    (hf : ContDiff ℝ ∞ F) (j : ℕ) :
    iteratedDeriv j (foldedAction α L k F) = foldedAction α L k (iteratedDeriv j F) := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,foldedAction_deriv ha hu hL hk (smooth_jet hf j),iteratedDeriv_succ]

def upperSource (φ f : ℝ → ℝ) := (fun z => φ z ^ 2) * f

def Reflects (F f : ℝ → ℝ) (ρ L : ℝ) : Prop :=
  ∀ z ∈ segment L, F z = f z + ρ * f (-z)

theorem graphDensity_reflects (hL : 10 < L) (he : ε ≤ 1/10) (p : Bump ε φ)
    (hr : ∀ y, signedDensity φ y ≠ 0 → e (-y) = -conj (e y)) :
    Reflects (fun z => (graphDensity φ L e z).re) (upperSource φ (fun z => (e z).re)) 1 L ∧
    Reflects (fun z => (graphDensity φ L e z).im) (upperSource φ (fun z => (e z).im)) (-1) L := by
  have h (z : ℝ) (hz : z ∈ segment L) :
      graphDensity φ L e z = ((φ z^2:ℝ):ℂ) * e z + ((φ (-z)^2:ℝ):ℂ) * conj (e (-z)) := by
    rw [graphDensity_cell hL he p e (abs_le.mpr hz),graphProduct]
    by_cases hh : φ (-z) = 0
    · simp [signedDensity,hh]
    have hp : 0 < -z := lt_of_not_ge fun ht => hh (p.left_zero he ht)
    have ha : signedDensity φ (-z) ≠ 0 := by
      rw [signedDensity,neg_neg,p.left_zero he (by linarith : z ≤ 0),sq (0:ℝ),zero_mul,sub_zero]
      exact pow_ne_zero _ hh
    have hj := hr (-z) ha
    rw [neg_neg] at hj
    rw [hj,signedDensity]
    push_cast
    ring
  constructor <;> intro z hz <;>
    simp only [h z hz,upperSource,Pi.mul_apply,Complex.add_re,Complex.re_ofReal_mul,
      Complex.add_im,Complex.im_ofReal_mul,Complex.conj_re,Complex.conj_im] <;> ring

theorem Reflects.jet (h : Reflects F f ρ L) (hf : ContDiff ℝ ∞ f)
    (j : ℕ) {z : ℝ} (hz : z ∈ Ioo (-(L/2)) (L/2)) :
    iteratedDeriv j F z =
      iteratedDeriv j f z + (ρ*(-1)^j)*iteratedDeriv j f (-z) := by
  have he : F =ᶠ[𝓝 z] fun x => f x + ρ*f (-x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
    exact h x (Ioo_subset_Icc_self hx)
  have hg : ContDiff ℝ ∞ (fun x => ρ*f (-x)) := contDiff_const.mul (hf.comp contDiff_neg)
  rw [he.iteratedDeriv_eq j]
  have hf' : ContDiff ℝ j f := hf.of_le (by simp)
  have hg' : ContDiff ℝ j (fun x => ρ*f (-x)) := hg.of_le (by simp)
  rw [iteratedDeriv_fun_add hf'.contDiffAt hg'.contDiffAt,iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_neg,smul_eq_mul,mul_assoc]

theorem period_translate_integrable (hq : α-1 ∈ Ioo (0:ℝ) 1) (hL : 0 < L)
    (hk : k ≠ 0) (t : ℝ) :
    IntegrableOn (fun z => periodicBlock (α-1) L k (t-z)) (segment L) := by
  let b := periodicBlock (α-1) L k
  have hp : Function.Periodic b L := periodFold_periodic _ _
  have ht : -(L/2) ≤ L/2 := by linarith
  have hi : IntervalIntegrable b volume (-(L/2)) (-(L/2)+L) := by
    rw [show -(L/2)+L = L/2 by ring,intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact periodicBlock_integrable hq hL hk
  have hh := (hp.intervalIntegrable hL.ne' hi (t- -(L/2)) (t-L/2)).comp_sub_left t
  rw [sub_sub_cancel,sub_sub_cancel,intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hh
  exact hh

theorem segment_reflect (L : ℝ) (f : ℝ → ℝ) :
    (∫ z in segment L, f z) = ∫ z in segment L, f (-z) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    measurableEmbedding_neg f (segment L)
  rw [show Neg.neg ⁻¹' segment L = segment L by ext z; simp [segment,← abs_le]] at h
  exact h.symm

def doubleRow (α L k ρ t z : ℝ) :=
  periodicBlock (α-1) L k (t-z) + ρ * periodicBlock (α-1) L k (t+z)

theorem paired_action (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hk : k ≠ 0)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F) (hf : ContDiff ℝ ∞ f)
    (hr : Reflects F f ρ L) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (foldedAction α L k F) t =
      ∫ z in segment L, doubleRow α L k (ρ*(-1)^j) t z * iteratedDeriv j f z := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  let b := fun z => periodicBlock (α-1) L k (t-z)
  let g := iteratedDeriv j f
  let σ := ρ*(-1)^j
  have hi : IntegrableOn b (segment L) := period_translate_integrable hq hL hk t
  have hc : Continuous g := (smooth_jet hf j).continuous
  have h₁ : IntegrableOn (fun z => b z * g z) (segment L) :=
    hi.mul_continuousOn hc.continuousOn isCompact_Icc
  have h₂ : IntegrableOn (fun z => b z * (σ * g (-z))) (segment L) :=
    hi.mul_continuousOn (continuous_const.mul (hc.comp continuous_neg)).continuousOn isCompact_Icc
  have h₃ : IntegrableOn (fun z => b (-z) * (σ * g z)) (segment L) := by
    have hh := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      measurableEmbedding_neg (s:=segment L)).mpr h₂
    rw [show Neg.neg ⁻¹' segment L = segment L by ext z; simp [segment,← abs_le]] at hh
    simpa only [Function.comp_def,neg_neg] using hh
  rw [foldedAction_jet ha hu hL hk hF,foldedAction_eq hL (periodic_jet hp j)]
  refine Eq.trans (b:=(∫ z in segment L, b z * g z + b z * (σ * g (-z)))) ?_ ?_
  · rw [segment,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
    rw [hr.jet hf j hz,mul_add]
  rw [integral_add h₁ h₂,segment_reflect L (fun z => b z * (σ * g (-z)))]
  simp only [neg_neg]
  rw [← integral_add h₁ h₃]
  refine setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
  simp only [doubleRow,b,g,σ,sub_neg_eq_add]
  ring

end GsqgSingular.Riesz
