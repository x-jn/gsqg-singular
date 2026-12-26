/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowQuotient

@[expose] public section

/-!
# Exact normalized charges

Absolute continuity and the equation determine integrability of the
normalized force on a compact interval with positive continuous scale.
No finite charge can arise from the convention for a divergent integral.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MeasureTheory MovingFrame
open GsqgSingular.Quotient (Torus project rep project_rep)
set_option maxRecDepth 4096

variable {U : Velocity} {k : ℝ → ℝ} {a b m : ℝ} {X F : ℝ → Point}
    {x y : Torus}

theorem component_integrable (hab : a ≤ b) (hX : AbsolutelyContinuousOnInterval X a b)
    (hU : ContinuousOn (fun t => U t (X t)) (Icc a b))
    (he : ∀ᵐ t, t ∈ Icc a b → HasDerivAt X (U t (X t) + F t) t)
    (P : Point →L[ℝ] ℝ) : IntervalIntegrable (fun t => P (F t)) volume a b := by
  have h := P.lipschitzWith.comp_absolutelyContinuousOnInterval hX
  have hg := (P.continuous.comp_continuousOn hU).intervalIntegrable_of_Icc (μ := volume) hab
  refine (h.intervalIntegrable_deriv.sub hg).congr_ae ?_
  rw [uIoc_of_le hab]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae he] with t ht hd
  have hder := (P.hasFDerivAt.comp_hasDerivAt t (hd (Ioc_subset_Icc_self ht))).deriv
  change deriv (P ∘ X) t - P (U t (X t)) = P (F t)
  rw [hder,map_add,add_sub_cancel_left]

theorem force_integrable (hab : a ≤ b) (hX : AbsolutelyContinuousOnInterval X a b)
    (hU : ContinuousOn (fun t => U t (X t)) (Icc a b))
    (he : ∀ᵐ t, t ∈ Icc a b → HasDerivAt X (U t (X t) + F t) t)
    (hk : ContinuousOn k (Icc a b)) (hk' : ∀ t ∈ Icc a b, 0 < k t) :
    IntervalIntegrable (fun t => normE (F t) / k t) volume a b := by
  have h₁ : IntervalIntegrable (fun t => (F t).1) volume a b :=
    component_integrable hab hX hU he (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h₂ : IntervalIntegrable (fun t => (F t).2) volume a b :=
    component_integrable hab hX hU he (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hm : AEStronglyMeasurable F (volume.restrict (uIoc a b)) :=
    h₁.def'.integrable.aestronglyMeasurable.prodMk h₂.def'.integrable.aestronglyMeasurable
  have hi : IntervalIntegrable (fun t => normE (F t)) volume a b := by
    refine (h₁.abs.add h₂.abs).mono_fun' (PV.radius_continuous.comp_aestronglyMeasurable hm) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (normE_nonneg _)]
    exact normE_upper _
  have hv : ContinuousOn (fun t => (k t)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hk.inv₀ (fun t ht => (hk' t ht).ne')
  simpa only [div_eq_mul_inv] using hi.mul_continuousOn hv

theorem Piece.exact_force (hab : a ≤ b) (hX : AbsolutelyContinuousOnInterval X a b)
    (hU : ContinuousOn (fun t => U t (X t)) (Icc a b))
    (he : ∀ᵐ t, t ∈ Icc a b → HasDerivAt X (U t (X t) + F t) t)
    (hk : ContinuousOn k (Icc a b)) (hk' : ∀ t ∈ Icc a b, 0 < k t) :
    Piece U k a b X F (fun t => normE (F t) / k t) := by
  refine ⟨hab,hX,force_integrable hab hX hU he hk hk',?_,?_,he⟩
  · exact Eventually.of_forall fun t ht => div_nonneg (normE_nonneg _) (hk' _ ht).le
  · exact Eventually.of_forall fun t ht => (mul_div_cancel₀ _ (hk' t ht).ne').ge

theorem TorusReach.charged_arc (hab : a ≤ b) (hX : AbsolutelyContinuousOnInterval X a b)
    (hU : ContinuousOn (fun t => U t (X t)) (Icc a b))
    (he : ∀ᵐ t, t ∈ Icc a b → HasDerivAt X (U t (X t) + F t) t)
    (hk : ContinuousOn k (Icc a b)) (hk' : ∀ t ∈ Icc a b, 0 < k t) :
    TorusReach U k a (project (X a)) b (project (X b))
      (∫ t in a..b, normE (F t) / k t) :=
  .arc (Piece.exact_force hab hX hU he hk hk')

theorem TorusReach.charged_jump (hk : 0 < k a) :
    TorusReach U k a x a y (torusLength (y-x) / k a) :=
  .jump (div_nonneg (torusLength_nonneg _) hk.le) (mul_div_cancel₀ _ hk.ne').ge

variable {T S t l c v B : ℝ} {M : ℝ → Mat} {G : Frame T M}

theorem Supports.torus (h : Supports G v l c S U k B)
    (hu : ∀ t ∈ Icc 0 S, Periodic (U t)) (hp : TorusReach U k 0 x t y m)
    (ht : t ≤ S) (hB : torusLength x / k 0 + m ≤ B) :
    ∃ q, project q = y ∧ Inside G v l c t q := by
  obtain ⟨q,hq,hreach⟩ := hp.lift (fun _ hs => hu _ (Icc_subset_Icc_right ht hs))
    (rep x) (project_rep x)
  exact ⟨q,hq,h hreach ht hB⟩

theorem Supports.incoming {u : Torus} (h : Supports G v l c S U k B)
    (hu : ∀ t ∈ Icc 0 S, Periodic (U t)) (hp : TorusReach U k 0 x t y m)
    (ht : t ≤ S) (hk : 0 < k 0)
    (hB : torusLength u / k 0 + torusLength (x-u) / k 0 + m ≤ B) :
    ∃ q, project q = y ∧ Inside G v l c t q := by
  apply h.torus hu hp ht
  rw [← add_div] at hB
  exact (add_le_add (div_le_div_of_nonneg_right (torusLength_triangle u x) hk.le) le_rfl).trans hB

end GsqgSingular.OldFlow
end
