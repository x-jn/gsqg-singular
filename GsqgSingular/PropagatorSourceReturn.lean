module

public import GsqgSingular.PropagatorSourceAlign
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! # Restricting a fixed source at a nearby initial time

Restriction followed by constant extension converges strongly to the
original path. First use uniform continuity in each coefficient, then
dominate the sum by the fixed summable lattice weight.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory Horizontal Horizontal.VerticalJet
open WeightedStep (extend extend_continuousOn)
open Capped (Grid)
open scoped Topology

variable {I : Type*} {p : Filter I} {a s : ℝ} {u : I → ℝ}

theorem align_return_tendsto {E : Type*} [NormedAddCommGroup E] (N : C(Icc s 0,E))
    (hs : s ∈ Icc a 0) (hu : ∀ i, u i ∈ Icc a 0) (hl : Tendsto u p (𝓝 s)) :
    Tendsto (fun i => ‖align a N - align a (align (u i) N)‖) p (𝓝 0) := by
  have hc : ContinuousOn (extendLeft s (extend N)) (Icc a 0) :=
    extendLeft_continuousOn (extend_continuousOn N)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨η,hη,he⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) _ (half_pos hδ)
  filter_upwards [Metric.tendsto_nhds.mp hl η hη] with i hi
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hδ).le).mpr ?_) (half_lt_self hδ)
  intro t
  have ha : max s t.val ∈ Icc a 0 :=
    ⟨hs.1.trans (le_max_left _ _),max_le hs.2 t.property.2⟩
  have hb : max (u i) t.val ∈ Icc a 0 :=
    ⟨(hu i).1.trans (le_max_left _ _),max_le (hu i).2 t.property.2⟩
  have hd : dist (max s t.val) (max (u i) t.val) < η := by
    refine (lipschitzWith_max.dist_le_mul (s,t.val) (u i,t.val)).trans_lt ?_
    simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,NNReal.coe_one,one_mul,
      dist_comm s] using hi
  have hv := he _ ha _ hb hd
  rw [extendLeft,extendLeft,max_eq_right (le_max_left s t.val)] at hv
  rw [sub_apply,← dist_eq_norm]
  change dist (extend N (max s t.val)) (extend (align (u i) N) (max (u i) t.val)) ≤ _
  rw [extend_align N (show max (u i) t.val ∈ Icc (u i) 0 from ⟨le_max_left _ _,hb.2⟩)]
  exact hv.le

variable {ε α K L P f Q S h D : ℝ} {φ : ℝ → ℝ} {M b c : ℕ}
    {w : StripProfile α ε φ} {G : Grid}
    {F : ℤ → C(Icc s 0,Jet (domain ε) M)}

theorem sourceNorm_return (H : DiscardScale L P f Q S h s D)
    (A₀ : DiscardScale L P f Q S h a D) (hs : a ≤ s)
    (hu : ∀ i, u i ∈ Icc a (-S)) (hl : Tendsto u p (𝓝 s)) (hK : 0 ≤ K)
    (hF : (sourcePrices w K L P f Q S h D b c G F).Nonempty) :
    let V (i : I) (j : ℤ) := align a (F j) - align a (align (u i) (F j))
    (∀ i, (sourcePrices w K L P f Q S h D b c G (V i)).Nonempty) ∧
    Tendsto (fun i => sourceNorm w K L P f Q S h D b c G (V i)) p (𝓝 0) := by
  intro V
  let K' := ENNReal.ofReal K
  let C := Real.exp (baseRadius f P*K)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  let B (j : ℤ) := Capped.weight H.weights K' (G.freq j) (F j)
  let W (i : I) (j : ℤ) := Capped.weight A₀.weights K' (G.freq j) (V i j)
  have hU (i : I) : DiscardScale L P f Q S h (u i) D :=
    { A₀ with start := ⟨A₀.start.1.trans (hu i).1,(hu i).2⟩ }
  have hw (i : I) (j : ℤ) : 0 ≤ W i j := Capped.weight_nonneg _ _ _ _
  have hb (i : I) (j : ℤ) : W i j ≤ (C+C*C)*B j := by
    unfold W V
    rw [← Capped.norm_place G K' A₀.weights j,map_sub]
    refine (_root_.norm_sub_le _ _).trans ?_
    rw [Capped.norm_place,Capped.norm_place,add_mul,mul_assoc]
    exact add_le_add (weight_align H A₀ hK _ _)
      ((weight_align (hU i) A₀ hK _ _).trans
        (mul_le_mul_of_nonneg_left (weight_align H (hU i) hK _ _) hC))
  have hu' : Summable B := (sourceNorm_finite H hK hF).1
  have hm := hu'.mul_left (C+C*C)
  have hi (i : I) : Capped.Finite G K' A₀.weights (V i) :=
    Summable.of_nonneg_of_le (hw i) (hb i) hm
  have hx (i : I) := finite_source w A₀ hK b c (hi i)
  have hz := neg_nonpos.mpr H.duration.le
  have he (j : ℤ) : Tendsto (fun i => W i j) p (𝓝 0) := by
    have ht := align_return_tendsto (F j) ⟨hs,H.start.2.trans hz⟩
      (fun i => ⟨(hu i).1,(hu i).2.trans hz⟩) hl
    have hv := (ht.const_mul ((1+|G.freq j|)^M)).const_mul C
    simp only [mul_zero] at hv
    exact squeeze_zero (fun i => hw i j) (fun i => weight_upper_norm A₀ hK _ (V i j)) hv
  have ht := tendsto_tsum_of_dominated_convergence (f := W) (g := fun _ => 0) hm he
    (.of_forall fun i j => by rw [Real.norm_of_nonneg (hw i j)]; exact hb i j)
  rw [tsum_zero] at ht
  have hv := ht.const_mul (sourceCost M L P S h D)
  rw [mul_zero] at hv
  refine ⟨fun i => (hx i).1,squeeze_zero (fun i => sourceNorm_nonneg A₀ (hx i).1)
    (fun i => (hx i).2.trans_eq ?_) hv⟩
  rw [Capped.Finite.norm]

end GsqgSingular.Propagator
