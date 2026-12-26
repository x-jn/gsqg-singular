/- Adapted in part from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/GraphDuhamel.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   Adds joint continuity, restarts, comparison and the chosen solution API. -/
module

public import GsqgSingular.Propagator
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-! # Variation of constants in ev:equation

The integration limits are oriented. The same formula covers prescribed
initial, interior, and terminal data, including merely integrable sources.
-/

noncomputable section

open Set MeasureTheory Filter

namespace GsqgSingular.Propagator

namespace Fundamental

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {a b u s : ℝ} {Φ : ℝ → ℝ → E →L[ℝ] E}

omit [CompleteSpace E] in
private theorem inverse_mul (h : Fundamental A a b Φ)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) : Φ s u * Φ u s = 1 := by
  change (Φ s u).comp (Φ u s) = ContinuousLinearMap.id ℝ E
  rw [← h.cocycle hs hu hs, h.initial s hs]

private def unit (h : Fundamental A a b Φ)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) : (E →L[ℝ] E)ˣ :=
  ⟨Φ s u, Φ u s, inverse_mul h hs hu, inverse_mul h hu hs⟩

/-- Second-time derivative of Φ, with the operator A acting on the right. -/
theorem backward (h : Fundamental A a b Φ) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) :
    HasDerivWithinAt (Φ s) (-((Φ s u).comp (A u))) (Icc a b) u := by
  have hD : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (Φ s u) (Φ s u)) (Φ u s) :=
    hasFDerivAt_ringInverse (unit h hu hs)
  have hv : HasDerivWithinAt (fun r => Φ r s) (A u * Φ u s) (Icc a b) u := h.deriv s hs u hu
  have hd := hD.comp_hasDerivWithinAt u hv
  have he (t : ℝ) (ht : t ∈ Icc a b) : Φ s t = (Ring.inverse ∘ fun r => Φ r s) t :=
    (Ring.inverse_unit (unit h ht hs)).symm
  refine (hd.congr_of_mem he hu).congr_deriv ?_
  change -(Φ s u * (A u * Φ u s) * Φ s u) = -(Φ s u * A u)
  rw [mul_assoc, mul_assoc, inverse_mul h hu hs, mul_one]

theorem backward_continuous (h : Fundamental A a b Φ) (hs : s ∈ Icc a b) :
    ContinuousOn (Φ s) (Icc a b) :=
  fun _ hu => (backward h hs hu).continuousWithinAt

theorem backward_ac (h : Fundamental A a b Φ) (hs : s ∈ Icc a b) :
    AbsolutelyContinuousOnInterval (Φ s) a b := by
  have hd : DifferentiableOn ℝ (Φ s) (Icc a b) :=
    fun t ht => (backward h hs ht).differentiableWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd.continuousOn.clm_comp h.continuous).neg
  have hab := hs.1.trans hs.2
  have hl : LipschitzOnWith C.toNNReal (Φ s) (Icc a b) := by
    rcases hab.eq_or_lt with heq|hlt
    · rw [heq,Icc_self]
      intro t ht r hr
      rw [mem_singleton_iff.mp ht,mem_singleton_iff.mp hr]
      simp
    apply (convex_Icc a b).lipschitzOnWith_of_nnNorm_derivWithin_le hd
    intro t ht
    rw [(backward h hs ht).derivWithin (uniqueDiffOn_Icc hlt t ht)]
    exact NNReal.coe_le_coe.mp ((hC t ht).trans (Real.le_coe_toNNReal _))
  rw [← uIcc_of_le hab] at hl
  exact hl.absolutelyContinuousOnInterval

variable {X g : ℝ → E} {x : E}

omit [CompleteSpace E] in
private theorem ac_apply {P : ℝ → E →L[ℝ] E}
    (hp : AbsolutelyContinuousOnInterval P a b) (hx : AbsolutelyContinuousOnInterval X a b) :
    AbsolutelyContinuousOnInterval (fun t => P t (X t)) a b := by
  have h : AbsolutelyContinuousOnInterval (fun t => (P t,X t)) a b := by
    apply squeeze_zero (fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)) (fun u => ?_)
      (by simpa using Tendsto.add hp hx)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => max_le
      (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
  have he : ContDiff ℝ 1 (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
    contDiff_fst.clm_apply contDiff_snd
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn h.continuousOn)
    he.locallyLipschitz.locallyLipschitzOn
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) h

/-- The integrand on each row is Bochner integrable, including for
unbounded integrable inputs. -/
theorem integrable (h : Fundamental A a b Φ) (hs : s ∈ Icc a b)
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => Φ s t (g t)) volume a b := by
  have hab := hs.1.trans hs.2
  have hc := backward_continuous h hs
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have he : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg ⊢
  have hm := (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  refine Integrable.mono' (hg.norm.const_mul K)
    (he.comp_aestronglyMeasurable (hm.prodMk hg.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (Φ s t).le_of_opNorm_le (hK t (Ioc_subset_Icc_self ht)) _

/-- Variation of constants for ev:equation. The order of s and u is unrestricted. -/
theorem duhamel (h : Fundamental A a b Φ) (hu : u ∈ Icc a b) (hs : s ∈ Icc a b)
    (hg : IntervalIntegrable g volume a b) (hX : Solves A g a b u x X) :
    X s = Φ s u x + ∫ t in u..s, Φ s t (g t) := by
  have hy : Solves (fun _ => 0) (fun t => Φ s t (g t)) a b u (Φ s u x)
      (fun t => Φ s t (X t)) := by
    refine ⟨ac_apply (backward_ac h hs) hX.1,by simp only [hX.2.1],?_⟩
    filter_upwards [hX.2.2,Measure.ae_ne volume a,Measure.ae_ne volume b] with t hd ha hb ht
    have dv := (backward h hs ht).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_ne ht.1 ha.symm) (lt_of_le_of_ne ht.2 hb))
    exact (dv.clm_apply (hd ht)).congr_deriv (by simp [map_add])
  have he := (solves_iff_mild continuousOn_const (integrable h hs hg) hu).mp hy
  simpa [h.initial s hs] using he.2 s hs

end Fundamental

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A B : ℝ → E →L[ℝ] E} {a b u s t : ℝ}
    {X Y F G : ℝ → E} {x y : E}
    (hA : ContinuousOn A (Icc a b))

/-- Differentiate the propagator with respect to its departure time. -/
theorem flow_start_deriv (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => flow hA r t) (-((flow hA s t).comp (A s))) (Icc a b) s :=
  (fundamental hA).backward ht hs

theorem flow_start_continuousOn (ht : t ∈ Icc a b) :
    ContinuousOn (fun r => flow hA r t) (Icc a b) :=
  (fundamental hA).backward_continuous ht

/-- Joint time continuity in operator norm, on the whole square. -/
theorem flow_joint_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => flow hA p.1 p.2) (Icc a b ×ˢ Icc a b) := by
  by_cases hab : a ≤ b
  · have ha := left_mem_Icc.mpr hab
    have h₁ : ContinuousOn (fun p : ℝ × ℝ => flow hA p.1 a) (Icc a b ×ˢ Icc a b) :=
      (flow_start_continuousOn hA ha).comp continuousOn_fst (fun _ hp => hp.1)
    have h₂ : ContinuousOn (fun p : ℝ × ℝ => flow hA a p.2) (Icc a b ×ˢ Icc a b) :=
      (flow_continuousOn hA ha).comp continuousOn_snd (fun _ hp => hp.2)
    exact (h₂.clm_comp h₁).congr (fun _ hp => (flow_comp hA hp.1 ha hp.2).symm)
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hab)]

theorem duhamel_integrable (ht : t ∈ Icc a b) (hF : IntervalIntegrable F volume a b) :
    IntervalIntegrable (fun r => flow hA r t (F r)) volume a b :=
  (fundamental hA).integrable ht hF

theorem duhamel (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF : IntervalIntegrable F volume a b) (hX : Solves A F a b s x X) :
    X t = flow hA s t x + ∫ r in s..t, flow hA r t (F r) :=
  (fundamental hA).duhamel hs ht hF hX

theorem mild_duhamel (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF : IntervalIntegrable F volume a b) (hX : Mild A F a b s x X) :
    X t = flow hA s t x + ∫ r in s..t, flow hA r t (F r) :=
  duhamel hA hs ht hF ((solves_iff_mild hA hF hs).mpr hX)

theorem solveInt_duhamel (hF : IntervalIntegrable F volume a b) (hs : s ∈ Icc a b)
    (x : E) (ht : t ∈ Icc a b) :
    solveInt hA hF s x t = flow hA s t x + ∫ r in s..t, flow hA r t (F r) :=
  duhamel hA hs ht hF (solveInt_solves hA hF hs x)

theorem solve_duhamel (hF : ContinuousOn F (Icc a b)) (hs : s ∈ Icc a b)
    (x : E) (ht : t ∈ Icc a b) :
    solve hA hF s x t = flow hA s t x + ∫ r in s..t, flow hA r t (F r) :=
  solveInt_duhamel hA (hF.intervalIntegrable_of_Icc (hs.1.trans hs.2)) hs x ht

/-- Changing the starting time preserves the path on the full interval. -/
theorem solveInt_trans (hF : IntervalIntegrable F volume a b) (hs : s ∈ Icc a b)
    (hu : u ∈ Icc a b) (x : E) (ht : t ∈ Icc a b) :
    solveInt hA hF u (solveInt hA hF s x u) t = solveInt hA hF s x t := by
  have hX := solveInt_solves hA hF hs x
  exact solves_unique hA hF hu (solveInt_solves hA hF hu _) ⟨hX.1,rfl,hX.2.2⟩ ht

theorem solveInt_zero (hs : s ∈ Icc a b) (x : E) (ht : t ∈ Icc a b) :
    solveInt hA (intervalIntegrable_const (c := (0 : E))) s x t = flow hA s t x := by
  simp [solveInt_duhamel hA _ hs x ht]

/-- A graph equation and the resulting energy-space equation give the
same solution under a bounded linear intertwining operator. -/
theorem solveInt_intertwine {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [CompleteSpace D] {B : ℝ → D →L[ℝ] D}
    (hB : ContinuousOn B (Icc a b)) (ι : E →L[ℝ] D)
    (hAB : ∀ t ∈ Icc a b, ∀ z, ι (A t z) = B t (ι z))
    (hF : IntervalIntegrable F volume a b)
    (hG : IntervalIntegrable (fun t => ι (F t)) volume a b)
    (hs : s ∈ Icc a b) (x : E) (ht : t ∈ Icc a b) :
    ι (solveInt hA hF s x t) = solveInt hB hG s (ι x) t :=
  solves_unique hB hG hs (intertwine ι hAB (solveInt_solves hA hF hs x))
    (solveInt_solves hB hG hs _) ht

/-- Variation of constants for the difference of two paths. The discrepancy
of the generators acts only on the comparison path. -/
theorem duhamel_sub (hB : ContinuousOn B (Icc a b))
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hX : Solves A F a b s x X) (hY : Solves B G a b s y Y) :
    X t - Y t = flow hA s t (x - y) +
      ∫ r in s..t, flow hA r t ((A r - B r) (Y r) + (F r - G r)) := by
  have hab := hs.1.trans hs.2
  have hc := ((solves_iff_mild hB hG hs).mp hY).1
  have hir := (((hA.sub hB).clm_apply hc).intervalIntegrable_of_Icc
    (μ := volume) hab).add (hF.sub hG)
  apply duhamel hA hs ht hir (X := fun t => X t - Y t)
  refine ⟨hX.1.sub hY.1, by simp only [hX.2.1,hY.2.1], ?_⟩
  filter_upwards [hX.2.2,hY.2.2] with r hx hy hr
  refine ((hx hr).sub (hy hr)).congr_deriv ?_
  change A r (X r) + F r - (B r (Y r) + G r) =
    A r (X r - Y r) + (A r (Y r) - B r (Y r) + (F r - G r))
  rw [map_sub]
  abel

end GsqgSingular.Propagator
