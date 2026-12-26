/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowEarly

@[expose] public section

/-!
# The triangular estimate for all initial vectors

No monotonicity of the old length is needed, just a bound on its drop
between any two times. The full upper-right component is retained.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter Stretch MovingFrame

structure Shear (A : Entries) (χ B E : ℝ) : Prop where
  first : |A.a| ≤ E
  upper : |A.b| ≤ B
  second : |A.c| + |A.d + 2*χ| ≤ E

variable {a b B E R : ℝ} {g χ : ℝ → ℝ} {w : ℝ → Point} {A : ℝ → Mat}

theorem Shear.action {M : Mat} {p : Point} {c : ℝ} (h : Shear (entries M) c B E)
    (hp : ‖p‖ ≤ R) :
    |(M p).1| ≤ B*|p.2| + E*R ∧ |(M p).2 + 2*c*p.2| ≤ E*R := by
  rw [matrix_entries]
  have hx : |p.1| ≤ R := (norm_fst_le p).trans hp
  have hy : |p.2| ≤ R := (norm_snd_le p).trans hp
  have hn := (norm_nonneg _).trans hp
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul h.first hx (abs_nonneg _) ((abs_nonneg _).trans h.first),
      mul_le_mul_of_nonneg_right h.upper (abs_nonneg p.2)]
  · change |(entries M).c*p.1 + (entries M).d*p.2 + 2*c*p.2| ≤ _
    rw [add_assoc,← add_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul_of_nonneg_right h.second hn,
      mul_le_mul_of_nonneg_left hx (abs_nonneg (entries M).c),
      mul_le_mul_of_nonneg_left hy (abs_nonneg ((entries M).d + 2*c))]

theorem LinearPath.arc (hw : LinearPath A a b w)
    (hp : ∀ r ∈ Icc a b, ‖w r‖ ≤ R) (he : 0 ≤ E) (hr : 0 ≤ R)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hd : ∀ r ∈ Icc a b, HasDerivWithinAt g (χ r * g r) (Icc a b) r)
    (hs : ∀ᵐ r, r ∈ Icc a b → Shear (entries (A r)) (χ r) B E) :
    Arc g (fun _ => E*R) B a b w := by
  refine ⟨ac_fst hw.ac, (ac_square hg).fun_mul (ac_snd hw.ac), intervalIntegrable_const,
    .of_forall fun _ _ => mul_nonneg he hr,?_,?_⟩
  · filter_upwards [hw.law,hs] with r hw' hs' h
    have h₁ : HasDerivAt (fun t => (w t).1) (A r (w r)).1 r :=
      by simpa using (hw' h).hasFDerivAt.fst.hasDerivAt
    rw [h₁.deriv]
    exact ((hs' h).action (hp r h)).1
  · filter_upwards [hw.law,hs,ae_interior a b] with r hw' hs' hi h
    have h₂ : HasDerivAt (fun t => (w t).2) (A r (w r)).2 r :=
      by simpa using (hw' h).hasFDerivAt.snd.hasDerivAt
    have dg := (hd r h).hasDerivAt (Icc_mem_nhds (hi h).1 (hi h).2)
    have h₁ : HasDerivAt (fun t => (g t)^2 * (w t).2)
        ((g r)^2*((A r (w r)).2 + 2 * χ r * (w r).2)) r := by
      apply ((dg.fun_pow 2).fun_mul h₂).congr_deriv
      norm_num
      ring
    rw [h₁.deriv,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((hs' h).action (hp r h)).2 (sq_nonneg _)

def shearCost (B T : ℝ) : ℝ := 4 + 4*B*T

theorem length_squared {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ 2*s) : r^2 ≤ 4*s^2 := by
  simpa only [mul_pow,show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ hr hrs 2

theorem early_compare (hab : a ≤ b) (hw : LinearPath A a b w)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hp : ∀ r ∈ Icc a b, 0 < g r)
    (hd : ∀ r ∈ Icc a b, HasDerivWithinAt g (χ r * g r) (Icc a b) r)
    (hr : ∀ r s, a ≤ r → r ≤ s → s ≤ b → g r ≤ 2*g s)
    (hb : 0 ≤ B) (he : 0 ≤ E)
    (hs : ∀ᵐ r, r ∈ Icc a b → Shear (entries (A r)) (χ r) B E)
    (hsmall : shearCost B (b-a)*(b-a)*E ≤ 1/2) :
    normE (w b) ≤ 4*shearCost B (b-a)*normE (w a) := by
  have hc := hw.ac.continuousOn
  rw [uIcc_of_le hab] at hc
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.norm
  have H (r s : ℝ) (har : a ≤ r) (hrs : r ≤ s) (hsb : s ≤ b) : g r ^ 2 ≤ 4*g s^2 :=
    length_squared (hp r ⟨har,hrs.trans hsb⟩).le (hr _ _ har hrs hsb)
  have hl := left_mem_Icc.mpr hab
  have hu := right_mem_Icc.mpr hab
  have hi := Envelope.start (fun s hs => H a s le_rfl hs.1 hs.2) (le_refl ‖w a‖) B
  have ht' := (hw.restrict hl ht).arc (fun r h => hmax (Icc_subset_Icc_right ht.2 h))
    he (norm_nonneg (w t)) (ac_sub hg hl ht)
    (fun r h => (hd r (Icc_subset_Icc_right ht.2 h)).mono (Icc_subset_Icc_right ht.2))
    (hs.mono fun _ h hr => h (Icc_subset_Icc_right ht.2 hr))
  have h := (ht'.propagate hl ht hb hp H hi).bound ht (hp _ ht) hb
    (add_nonneg (norm_nonneg _) (ht'.nonneg_integral ht.1))
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  have ht₀ := sub_nonneg.mpr hab
  have hn : 0 ≤ shearCost B (b-a) := by unfold shearCost; positivity
  change ‖w t‖ ≤ shearCost B (b-a) * _ at h
  have ht₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) (mul_nonneg he (norm_nonneg (w t)))) hn
  have ht₂ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (w t))
  have he' : ‖w b‖ ≤ ‖w t‖ := hmax hu
  linarith only [normE_le_norm (w b),he',h,ht₁,ht₂,
    mul_le_mul_of_nonneg_left (norm_le_normE (w a)) hn]

end GsqgSingular.OldFlow
end
