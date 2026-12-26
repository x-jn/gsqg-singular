module

public import GsqgSingular.PropagatorSourceInverse

@[expose] public section

/-! # Comparing source norms on a common horizon

Restriction to a later start preserves each one of the admissible
controls. This converts a source convergence statement in a single
Banach space into the varying-interval statement used in ev:cont.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory Horizontal Horizontal.VerticalJet
open WeightedStep (extend extend_on extend_sub)
open Capped (Grid)
open scoped Topology

variable {a s u t : ℝ}

section Align

variable {E : Type*} [NormedAddCommGroup E]

theorem align_on (hs : s ≤ u) (N : C(Icc s 0,E)) (ht : t ∈ Icc u 0) :
    extend (align u N) t = extend N t := by
  rw [extend_align N ht,max_eq_right (hs.trans ht.1)]

theorem align_sub (u : ℝ) (N N' : C(Icc s 0,E)) :
    align u (N - N') = align u N - align u N' := by
  apply ContinuousMap.ext
  intro r
  change extend (N-N') (max s r.val) = _
  rw [extend_sub,Pi.sub_apply]
  rfl

theorem align_align (hu : a ≤ u) (N : C(Icc s 0,E)) :
    align u (align a N) = align u N := by
  apply ContinuousMap.ext
  intro r
  change extend (align a N) (max a r.val) = extend N (max s r.val)
  rw [max_eq_right (hu.trans r.property.1),
    extend_align N (show r.val ∈ Icc a 0 from ⟨hu.trans r.property.1,r.property.2⟩)]

theorem align_self (N : C(Icc s 0,E)) : align s N = N := by
  apply ContinuousMap.ext
  intro r
  change extend N (max s r.val) = N r
  rw [max_eq_right r.property.1,extend_on _ r.property]

end Align

variable {ε α L K P Q S f h D g i k : ℝ} {φ : ℝ → ℝ}
    {M b c : ℕ} {w : StripProfile α ε φ} {J : ℕ → ℝ}
    {N : C(Icc s 0,Jet (domain ε) M)}

theorem CappedSource.restrict (hN : CappedSource w K L P f Q S h b c k g i J N)
    (hS : 0 ≤ S) (hu : u ∈ Icc s (-S)) :
    CappedSource w K L P f Q S h b c k g i J (align u N) := by
  obtain ⟨hn,hI,hG,hJ⟩ := hN
  refine ⟨hn,?_,?_,?_⟩
  · apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hI] with r hr ht
    have he := align_on hu.1 N (show r ∈ Icc u 0 from ⟨ht.1,ht.2.trans (neg_nonpos.mpr hS)⟩)
    simp only [jetNorm,he]
    exact hr ⟨hu.1.trans ht.1,ht.2⟩
  · filter_upwards [hG,ae_restrict_mem measurableSet_Icc] with r hr ht
    rw [align_on hu.1 N (Icc_subset_Icc_left hu.2 ht)]
    exact hr
  · intro j hj
    filter_upwards [hJ j hj,ae_restrict_mem measurableSet_Icc] with r hr ht
    rw [jetNorm,align_on hu.1 N (Icc_subset_Icc_left hu.2 ht)]
    exact hr

variable {G : Grid} {F : ℤ → C(Icc s 0,Jet (domain ε) M)}

theorem sourceNorm_restrict (H : DiscardScale L P f Q S h s D)
    (hu : u ∈ Icc s (-S)) (hF : (sourcePrices w K L P f Q S h D b c G F).Nonempty) :
    (sourcePrices w K L P f Q S h D b c G (fun j => align u (F j))).Nonempty ∧
      sourceNorm w K L P f Q S h D b c G (fun j => align u (F j)) ≤
        sourceNorm w K L P f Q S h D b c G F := by
  obtain ⟨g',i',J',he,_,hs,ht⟩ := sourceNorm_least H hF
  have hx : sourceNorm w K L P f Q S h D b c G F ∈
      sourcePrices w K L P f Q S h D b c G (fun j => align u (F j)) :=
    ⟨g',i',J',fun j => (he j).restrict H.duration.le hu,hs,ht⟩
  have H' : DiscardScale L P f Q S h u D :=
    { H with start := ⟨H.start.1.trans hu.1,hu.2⟩ }
  exact ⟨⟨_,hx⟩,sourceNorm_le H' hx⟩

theorem sourceNorm_common_le (H : DiscardScale L P f Q S h a D) (hu : u ∈ Icc a (-S))
    {F' : ℤ → C(Icc u 0,Jet (domain ε) M)}
    (hF : (sourcePrices w K L P f Q S h D b c G
      (fun j => align a (F j) - align a (F' j))).Nonempty) :
    (sourcePrices w K L P f Q S h D b c G (fun j => align u (F j) - F' j)).Nonempty ∧
    sourceNorm w K L P f Q S h D b c G (fun j => align u (F j) - F' j) ≤
      sourceNorm w K L P f Q S h D b c G (fun j => align a (F j) - align a (F' j)) := by
  have he := sourceNorm_restrict H hu hF
  simpa only [align_sub,align_align hu.1,align_self] using he

variable {I : Type*} {p : Filter I} {u' : I → ℝ}
    {F' : ∀ i, ℤ → C(Icc (u' i) 0,Jet (domain ε) M)}

theorem sourceNorm_common_tendsto (H : DiscardScale L P f Q S h a D)
    (hu : ∀ i, u' i ∈ Icc a (-S))
    (hF : ∀ i, (sourcePrices w K L P f Q S h D b c G
      (fun j => align a (F j) - align a (F' i j))).Nonempty)
    (hl : Tendsto (fun i => sourceNorm w K L P f Q S h D b c G
      (fun j => align a (F j) - align a (F' i j))) p (𝓝 0)) :
    (∀ i, (sourcePrices w K L P f Q S h D b c G
      (fun j => align (u' i) (F j) - F' i j)).Nonempty) ∧
    Tendsto (fun i => sourceNorm w K L P f Q S h D b c G
      (fun j => align (u' i) (F j) - F' i j)) p (𝓝 0) := by
  have hc (i : I) := sourceNorm_common_le H (hu i) (F := F) (F' := F' i) (hF i)
  have H' (i : I) : DiscardScale L P f Q S h (u' i) D :=
    { H with start := ⟨H.start.1.trans (hu i).1,(hu i).2⟩ }
  exact ⟨fun i => (hc i).1,squeeze_zero (fun i => sourceNorm_nonneg (H' i) (hc i).1)
    (fun i => (hc i).2) hl⟩

theorem sourceNorm_of_capped_tendsto (H : DiscardScale L P f Q S h a D)
    (hK : 0 ≤ K) (hu : ∀ i, u' i ∈ Icc a (-S)) (b c : ℕ)
    (hF : ∀ i, Capped.Finite G (ENNReal.ofReal K) H.weights
      (fun j => align a (F j) - align a (F' i j)))
    (hl : Tendsto (fun i => ‖(hF i).toSpace‖) p (𝓝 0)) :
    (∀ i, (sourcePrices w K L P f Q S h D b c G
      (fun j => align (u' i) (F j) - F' i j)).Nonempty) ∧
    Tendsto (fun i => sourceNorm w K L P f Q S h D b c G
      (fun j => align (u' i) (F j) - F' i j)) p (𝓝 0) := by
  have hc (i : I) := finite_source w H hK b c (hF i)
  have hb := hl.const_mul (sourceCost M L P S h D)
  rw [mul_zero] at hb
  exact sourceNorm_common_tendsto H hu (fun i => (hc i).1)
    (squeeze_zero (fun i => sourceNorm_nonneg H (hc i).1) (fun i => (hc i).2) hb)

end GsqgSingular.Propagator
