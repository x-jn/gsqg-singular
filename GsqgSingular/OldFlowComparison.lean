/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowAxes
public import GsqgSingular.EarlyStretch

@[expose] public section

/-!
# Physical-time comparison on the two adjacent intervals

All losses are taken only once. A large number of changes of the
sampled position produces no additional factor.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter Stretch MovingFrame

def Growth (A : ℝ → Mat) (g : ℝ → ℝ) (a b K : ℝ) : Prop :=
  ∀ ⦃u v⦄, a ≤ u → u ≤ v → v ≤ b → ∀ ⦃w⦄, LinearPath A u v w →
    normE (w v) * g u ≤ K * g v * normE (w u)

variable {T a b c K L B ε e H : ℝ} {g : ℝ → ℝ} {M D A : ℝ → Mat}

theorem Growth.weaken (h : Growth A g a b K)
    (hg : ∀ t ∈ Icc a b, 0 ≤ g t) (hK : K ≤ L) : Growth A g a b L := by
  intro u v hu huv hv w hw
  exact (h hu huv hv hw).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (hg _ ⟨hu.trans huv,hv⟩))
      (normE_nonneg _))

theorem Growth.join (h : Growth A g a b K) (h' : Growth A g b c L)
    (hb : b ∈ Icc a c) (hg : ∀ t ∈ Icc a c, 0 < g t) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    Growth A g a c (K*L) := by
  have hK' : 0 ≤ K := zero_le_one.trans hK
  have hL' : 0 ≤ L := zero_le_one.trans hL
  intro u v hu huv hv w hw
  rcases le_total v b with h₁|h₁
  · exact h.weaken (fun _ ht => (hg _ (Icc_subset_Icc_right hb.2 ht)).le)
      (le_mul_of_one_le_right hK' hL) hu huv h₁ hw
  rcases le_total b u with h₂|h₂
  · exact h'.weaken (fun _ ht => (hg _ (Icc_subset_Icc_left hb.1 ht)).le)
      (le_mul_of_one_le_left hL' hK) h₂ huv hv hw
  have h₃ := h hu h₂ le_rfl
    (hw.restrict (left_mem_Icc.mpr huv) ⟨h₂,h₁⟩)
  have h₄ := h' le_rfl h₁ hv
    (hw.restrict ⟨h₂,h₁⟩ (right_mem_Icc.mpr huv))
  apply (mul_le_mul_iff_right₀ (hg _ hb)).mp
  linarith only [mul_le_mul_of_nonneg_left h₄ (hg _ ⟨hu,huv.trans hv⟩).le,
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hL' (hg _ ⟨hu.trans huv,hv⟩).le)]

theorem Growth.point (A : ℝ → Mat) (g : ℝ → ℝ) (a : ℝ) : Growth A g a a 1 := by
  intro u v hu huv hv w _
  rw [le_antisymm huv (hv.trans hu),one_mul,mul_comm]

variable (F : Frame T M) (G : Frame T D)

theorem growth_early (ht : Icc a b ⊆ Icc 0 T) (hm : ContinuousOn M (Icc a b))
    (hr : ∀ r s, a ≤ r → r ≤ s → s ≤ b → F.g r ≤ 2*F.g s)
    (hc : ∀ s ∈ Icc a b, ‖relative F G s - (1,0)‖ ≤ 1/2)
    (hb : 0 ≤ B) (he : 0 ≤ ε)
    (hs : ∀ᵐ r, r ∈ Icc a b → Shear (entries (relativeMatrix F (N := A) r))
      (chi (M r) (F.e r)) B ε)
    (hsmall : shearCost B (b-a)*(b-a)*ε ≤ 1/2) :
    Growth A G.g a b (16*shearCost B (b-a)) := by
  intro u v hu huv hv w hw
  have hsub := Icc_subset_Icc hu hv
  have hp := hsub.trans ht
  have hl := hsub (left_mem_Icc.mpr huv)
  have hh := hsub (right_mem_Icc.mpr huv)
  have hw' := axes_linear F huv hp (hm.mono hsub) hw
  have hle := sub_le_sub hv hu
  have hC : 0 ≤ shearCost B (v-u) := by
    have hu' := sub_nonneg.mpr huv
    unfold shearCost
    positivity
  have hC' : shearCost B (v-u) ≤ shearCost B (b-a) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity))
  have hcst : shearCost B (v-u)*(v-u)*ε ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hC' hle (sub_nonneg.mpr huv) (hC.trans hC')) he).trans
      hsmall
  have h₁ := early_compare huv hw' (frame_g_ac F huv hp (hm.mono hsub))
    (fun _ hr => F.positive _ (hp hr))
    (χ := fun r => chi (M r) (F.e r)) (fun _ hr => (F.dg _ (hp hr)).mono hp)
    (fun _ _ hr₁ hrs hs => hr _ _ (hu.trans hr₁) hrs (hs.trans hv))
    hb he (hs.mono fun _ h hr => h (hsub hr)) hcst
  have hu' : normE (relative F G u) ≤ 1+2*(1/2) := (EarlyStretch.early_length (hc _ hl)).2.2
  have hv' : 1-1/2 ≤ normE (relative F G v) := (EarlyStretch.early_length (hc _ hh)).2.1
  have h₂ : normE (relative F G u) ≤ 4*normE (relative F G v) := by linarith only [hu',hv']
  apply compare_axes F G (ht hl) (ht hh)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hC' (by norm_num)) (normE_nonneg _))
  linarith only [mul_le_mul h₃ h₂ (normE_nonneg _)
    ((normE_nonneg _).trans h₃)]

variable {η z E : ℝ → ℝ}

theorem growth_late (ht : Icc a b ⊆ Icc 0 T) (hm : ContinuousOn M (Icc a b))
    (hd : ContinuousOn D (Icc a b))
    (ha : AbsolutelyContinuousOnInterval η a b) (he : 0 < e)
    (he' : ∀ t ∈ Icc a b, e ≤ η t ∧ η t ≤ 1)
    (hs : ∀ t ∈ Icc a b, 0 < (relative F G t).1 ∧
      -(η t)*(relative F G t).1/2 ≤ (relative F G t).2)
    (hi : IntervalIntegrable E volume a b)
    (hH : ∀ u v, a ≤ u → u ≤ v → v ≤ b → (∫ r in u..v, E r) ≤ H)
    (hc : ∀ᵐ t, t ∈ Icc a b → (∃ ρ, HasDerivAt η ρ t ∧ 0 ≤ ρ) ∧
      Channel (entries (relativeMatrix F (N := A) t)) (η t) (z t) (E t) ∧
      Central (entries (relativeMatrix F (N := D) t)) (η t) (z t) (E t)) :
    Growth A G.g a b (6*exp (8*H)/e^2) := by
  intro u v hu huv hv w hw
  have hsub := Icc_subset_Icc hu hv
  have hp := hsub.trans ht
  have hl := hsub (left_mem_Icc.mpr huv)
  have hh := hsub (right_mem_Icc.mpr huv)
  have h₁ := late_compare huv (axes_linear F huv hp (hm.mono hsub) hw)
    (centre_linear F G huv hp (hm.mono hsub) (hd.mono hsub)) (ac_sub ha hl hh)
    (fun _ h => ⟨he.trans_le (he' _ (hsub h)).1,(he' _ (hsub h)).2⟩)
    (fun _ h => hs _ (hsub h))
    (hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hl) (Icc_subset_uIcc hh)))
    (z := z) (hc.mono fun _ h hr => h (hsub hr))
  apply compare_axes F G (ht hl) (ht hh)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (pow_pos he 2)]
  have h₂ := pow_le_pow_left₀ he.le (he' _ hl).1 2
  have h₃ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hH u v hu huv hv) (by norm_num : (0:ℝ) ≤ 8))
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (normE_nonneg (axes F w v)) (normE_nonneg (relative F G u))),
    mul_le_mul_of_nonneg_right h₃
    (mul_nonneg (normE_nonneg (relative F G v)) (normE_nonneg (axes F w u)))]

end GsqgSingular.OldFlow
end
