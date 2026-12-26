/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszProfileProduct

@[expose] public section

/-!
# Normalization on the full pair of closed strips
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff ComplexConjugate
namespace GsqgSingular.Riesz
open Band (Scales Bump density)
open GraphLevel (signedDensity)
open Horizontal.VerticalJet (domain)

variable {α R ε L δ a μ k h C : ℝ} {φ : ℝ → ℝ} {e f : ℝ → ℂ} {n : ℕ}

def scaleProfile (C : ℝ) (e : ℝ → ℂ) (z : ℝ) := (C:ℂ)*e z

theorem graphIdentity.scale (H : graphIdentity φ α L k h e) (C : ℝ) :
    graphIdentity φ α L k h (scaleProfile C e) := by
  intro z hz
  have hh : graphPotential φ α L k (scaleProfile C e) z = C * graphPotential φ α L k e z := by
    rw [graphPotential,graphPotential,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun _ => ?_)
    unfold graphProduct scaleProfile
    ring
  rw [hh,scaleProfile]
  linear_combination (C:ℂ) * H z hz

theorem symmetry_closed (s : Scales (α-1) R ε) (p : Bump ε φ) (hc : Continuous e)
    (hr : ∀ y, signedDensity φ y ≠ 0 → e (-y) = -conj (e y)) :
    ∀ z ∈ domain ε, e (-z) = -conj (e z) := by
  have h : (fun z => e (-z)) =ᵐ[density φ] fun z => -conj (e z) :=
    (signed_nonzero s.thin p).mono fun z hz => hr z hz
  have he := p.eqOn_of_ae s.pos (hc.comp continuous_neg).continuousOn
    ((Complex.continuous_conj.comp hc).neg.continuousOn) h
  rintro z (hz|hz)
  · have hn : -z ∈ Band.I ε := ⟨by linarith [hz.2],by linarith [hz.1]⟩
    have hh : e (- -z) = -conj (e (-z)) := he hn
    rw [neg_neg] at hh
    simpa only [map_neg,starRingEnd_self_apply,neg_neg] using congrArg (fun x : ℂ => -conj x) hh.symm
  exact he hz

def centerFloor (q R a : ℝ) := (upperCap q + upperImag q R a)⁻¹ * upperFloor q R

theorem centerFloor_pos (s : Scales (α-1) R ε) (h₀ : 0 < a) :
    0 < centerFloor (α-1) R a :=
  mul_pos (inv_pos.mpr (add_pos (upperCap_pos s) (upperImag_pos s h₀))) (upperFloor_pos s)

def UnitMode (φ : ℝ → ℝ) (α L δ a R ε μ : ℝ) (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ z ∈ domain ε, f (-z) = -conj (f z)) ∧
    graphIdentity φ α L (δ*n) (δ*n*μ) f ∧
    IsGreatest ((fun z => ‖f z‖) '' domain ε) 1 ∧
    (∀ z ∈ Band.I ε, centerFloor (α-1) R a ≤ (f z).re) ∧
    ∃ C ∈ Ioc 0 (upperFloor (α-1) R)⁻¹, ∃ e,
      UpperMode φ α L δ a R ε μ n e ∧ f = scaleProfile C e

theorem UpperMode.normalize (H : UpperMode φ α L δ a R ε μ n e)
    (s : Scales (α-1) R ε) (p : Bump ε φ) (h₀ : 0 < a) (hμ : μ ≤ 1) :
    ∃ f, UnitMode φ α L δ a R ε μ n f := by
  have hi : (Band.I ε).Nonempty := ⟨1,⟨by linarith [s.pos],by linarith [s.pos]⟩⟩
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMaxOn hi H.1.continuous.norm.continuousOn
  let N := ‖e t‖
  obtain ⟨hl,hx,hy⟩ := H.2.2.2.2 t ht
  have hu : upperFloor (α-1) R ≤ N := hl.trans (Complex.re_le_norm _)
  have hN : 0 < N := (upperFloor_pos s).trans_le hu
  have hN' : N ≤ upperCap (α-1) + upperImag (α-1) R a :=
    (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add hx (hy.trans (mul_le_of_le_one_left (upperImag_pos s h₀).le hμ)))
  have hr := symmetry_closed s p H.1.continuous H.2.1
  have hnorm (z : ℝ) (hz : z ∈ domain ε) : ‖e z‖ ≤ N := by
    rcases hz with hz|hz
    · have hn : -z ∈ Band.I ε := ⟨by linarith [hz.2],by linarith [hz.1]⟩
      have hh : ‖e (-z)‖ ≤ N := ht' hn
      rw [hr z (Or.inl hz),norm_neg,Complex.norm_conj] at hh
      exact hh
    exact ht' hz
  have hs (z : ℝ) : ‖scaleProfile N⁻¹ e z‖ = N⁻¹ * ‖e z‖ := by
    rw [scaleProfile,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN)]
  refine ⟨scaleProfile N⁻¹ e,contDiff_const.mul H.1,?_,H.2.2.1.scale N⁻¹,
    ⟨⟨t,Or.inr ht,?_⟩,?_⟩,?_,N⁻¹,⟨inv_pos.mpr hN,inv_anti₀
      (upperFloor_pos s) hu⟩,e,H,rfl⟩
  · intro z hz
    rw [scaleProfile,hr z hz,scaleProfile,map_mul,Complex.conj_ofReal,mul_neg]
  · dsimp only
    rw [hs]
    exact inv_mul_cancel₀ hN.ne'
  · rintro y ⟨z,hz,rfl⟩
    dsimp only
    rw [hs]
    exact (mul_le_mul_of_nonneg_left (hnorm z hz) (inv_pos.mpr hN).le).trans_eq
      (inv_mul_cancel₀ hN.ne')
  intro z hz
  rw [scaleProfile,Complex.re_ofReal_mul]
  exact mul_le_mul (inv_anti₀ hN hN')
    (H.2.2.2.2 z hz).1 (upperFloor_pos s).le (inv_pos.mpr hN).le

theorem UnitMode.reflect (H : UnitMode φ α L δ a R ε μ n f)
    (s : Scales (α-1) R ε) (p : Bump ε φ) :
    ∀ y, signedDensity φ y ≠ 0 → f (-y) = -conj (f y) :=
  fun y hy => H.2.1 y (signed_active s.thin p hy)

end GsqgSingular.Riesz
