/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelTame
public import GsqgSingular.GraphKernelFourier
public import GsqgSingular.Horizontal.GraphContinuous
public import GsqgSingular.Horizontal.Multilinear
public import GsqgSingular.Horizontal.Series

@[expose] public section

/-!
# A common convergence threshold for all finite jet orders

The integrals use the frequency product measure before the pushforward.
Every input may carry the same nonnegative measurable weight. In
particular the product of the input exponential weights dominates the
exponential weight at the output frequency.
-/

noncomputable section
open MeasureTheory Set Filter
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  {m : ℕ} {ε ω t : ℝ} {μ : Measure ℝ}
  {u : ℝ → Jet (domain ε) m} {w : ℝ → ℝ}

def weightedMass (μ : Measure ℝ) (w : ℝ → ℝ) (ω : ℝ) (u : ℝ → Jet (domain ε) m) :=
  ∫ k, w k * A ω k (u k) ∂μ

/-- Data at one order, with no smallness required of the high-order integral. -/
structure Weighted (μ : Measure ℝ) (w : ℝ → ℝ) (ω : ℝ) (u : ℝ → Jet (domain ε) m) : Prop where
  weight : Measurable w
  nonneg : ∀ k, 0 ≤ w k
  strong : StronglyMeasurable u
  finite : Integrable (fun k => w k * A ω k (u k)) μ

theorem Weighted.nonneg_mass (hu : Weighted μ w ω u) (hω : 0 ≤ ω) :
    0 ≤ weightedMass μ w ω u :=
  integral_nonneg fun k => mul_nonneg (hu.nonneg k) (A_nonneg hω _ _)

theorem A_joint (ω : ℝ) : Continuous (fun p : ℝ × Jet (domain ε) m => A ω p.1 p.2) := by
  unfold A P
  exact continuous_finsetSum _ fun i _ => by fun_prop

set_option maxHeartbeats 500000 in
theorem Weighted.first (hu : Weighted μ w ω u) (hω : 0 ≤ ω) (hm : 0 < m) :
    Weighted μ w ω (fun k => firstJet hm (u k)) := by
  have hs : StronglyMeasurable (fun k => firstJet hm (u k)) :=
    (derivativeCLM (domain ε) m (j := 0) (n := 1) hm).continuous.comp_stronglyMeasurable hu.strong
  refine ⟨hu.weight,hu.nonneg,hs,hu.finite.mono' ?_ (Eventually.of_forall fun k => ?_)⟩
  · have hi : AEStronglyMeasurable (fun k : ℝ => (k,firstJet hm (u k))) μ :=
      (continuous_id' : Continuous (fun k : ℝ => k)).aestronglyMeasurable.prodMk
        hs.aestronglyMeasurable
    exact hu.weight.aestronglyMeasurable.mul
      ((A_joint (ε := ε) (m := 1) ω).comp_aestronglyMeasurable hi)
  · rw [Real.norm_of_nonneg (mul_nonneg (hu.nonneg _) (A_nonneg hω _ _))]
    exact mul_le_mul_of_nonneg_left (firstJet_bound hm hω _ _) (hu.nonneg _)

def reserve (hm : 0 < m) (w : ℝ → ℝ) (t ω : ℝ)
    (u : ℝ → Jet (domain ε) m) (k : ℝ) :=
  w k * tameCost hm t ω k (u k)

theorem Weighted.reserve_integral (hu : Weighted μ w ω u) (hω : 0 ≤ ω)
    (hm : 0 < m) (t : ℝ) :
    Integrable (reserve hm w t ω u) μ ∧
    (∫ k, reserve hm w t ω u k ∂μ) =
      weightedMass μ w ω (fun k => firstJet hm (u k)) + weightedMass μ w ω u / t := by
  unfold reserve tameCost weightedMass
  have hu' := (hu.first hω hm).finite
  simp_rw [mul_add, ← mul_div_assoc]
  exact ⟨hu'.add (hu.finite.div_const t), by rw [integral_add hu' (hu.finite.div_const _),
    integral_div]⟩

theorem Weighted.reserve_small (hu : Weighted μ w ω u) (hω : 0 ≤ ω)
    (hm : 0 < m) (hl : weightedMass μ w ω (fun k => firstJet hm (u k)) < 1/8) :
    ∃ t : ℝ, 1 ≤ t ∧ 8 * (∫ k, reserve hm w t ω u k ∂μ) < 1 := by
  let L := weightedMass μ w ω (fun k => firstJet hm (u k))
  let H := weightedMass μ w ω u
  obtain ⟨t,ht⟩ := exists_gt (max 1 (H / (1/8 - L)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  refine ⟨t,h₁.le,?_⟩
  rw [(hu.reserve_integral hω hm t).2]
  have hδ : 0 < 1/8 - L := sub_pos.mpr hl
  have hh : H / t < 1/8 - L :=
    (div_lt_iff₀ (zero_lt_one.trans h₁)).mpr
      ((div_lt_iff₀ hδ).mp h₂ |>.trans_eq (mul_comm ..))
  change 8 * (L + H/t) < 1
  linarith

/-- The norm of the weighted integrand in total spatial order. -/
def outputCost (D : KernelData ε m) (w : ℝ → ℝ) (hω : 0 ≤ ω)
    (u : ℝ → Jet (domain ε) m) (k : ι → ℝ) :=
  (∏ i, w (k i)) * A ω (∑ i, k i) (D.result hω k (fun i => u (k i)))

theorem outputCost_nonneg (D : KernelData ε m) (hω : 0 ≤ ω) (hw : ∀ k, 0 ≤ w k)
    (u : ℝ → Jet (domain ε) m) (k : ι → ℝ) : 0 ≤ outputCost D w hω u k :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => hw _) (A_nonneg hω _ _)

variable [SigmaFinite μ]

omit [DecidableEq ι] [Nonempty ι] in
theorem measurable_joint {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : (ι → ℝ) × (ι → E) → F} {v : ℝ → E} (hg : Continuous g) (hv : StronglyMeasurable v) :
    AEStronglyMeasurable (fun k : ι → ℝ => g (k,fun i => v (k i))) (frequencies ι μ) := by
  have hi := Weights.measurable_tuple (μ := fun _ : ι => μ) (g := fun _ => v)
    (fun _ => hv.aestronglyMeasurable)
  have hc : AEStronglyMeasurable (fun k : ι → ℝ => (k,fun i => v (k i))) (frequencies ι μ) :=
    (continuous_id' : Continuous (fun k : ι → ℝ => k)).aestronglyMeasurable.prodMk hi
  exact hg.comp_aestronglyMeasurable hc

set_option maxHeartbeats 800000 in
theorem result_joint (D : KernelData ε m) (hω : 0 ≤ ω) :
    Continuous (fun p : (ι → ℝ) × (ι → Jet (domain ε) m) => D.result hω p.1 p.2) :=
  D.output_continuous (X := (ι → ℝ) × (ι → Jet (domain ε) m))
    (ω := fun _ => ω) (k := Prod.fst) (u := Prod.snd)
    continuous_const (fun _ => hω) continuous_fst continuous_snd

set_option maxHeartbeats 800000 in
theorem result_measurable (D : KernelData ε m) (hω : 0 ≤ ω)
    (hu : StronglyMeasurable u) :
    AEStronglyMeasurable (fun k : ι → ℝ => D.result hω k (fun i => u (k i)))
      (frequencies ι μ) :=
  measurable_joint (μ := μ) (ι := ι) (E := Jet (domain ε) m) (F := Jet (domain ε) m)
    (result_joint (ι := ι) D hω) hu

set_option maxHeartbeats 800000 in
theorem outputCost_measurable (D : KernelData ε m) (hω : 0 ≤ ω)
    (hu : Weighted μ w ω u) :
    AEStronglyMeasurable (outputCost D w hω u) (frequencies ι μ) := by
  have hm : Measurable (fun k : ι → ℝ => ∏ i, w (k i)) :=
    Finset.measurable_prod _ fun i _ => hu.weight.comp (measurable_pi_apply i)
  have hk : Continuous (fun p : (ι → ℝ) × (ι → Jet (domain ε) m) => ∑ i, p.1 i) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_fst)
  have hc := (A_joint (ε := ε) (m := m) ω).comp (hk.prodMk (result_joint (ι := ι) D hω))
  exact hm.aestronglyMeasurable.mul (measurable_joint (μ := μ) (ι := ι)
    (E := Jet (domain ε) m) (F := ℝ) hc hu.strong)

def tameConstant (D : KernelData ε m) (t : ℝ) :=
  (m+1:ℝ)*D.c*D.Q*t^m * ∫ z, majorant D.α z ∂strip

theorem tameConstant_nonneg (D : KernelData ε m) (ht : 1 ≤ t) : 0 ≤ tameConstant D t := by
  have hc := D.hc
  have hQ := (D.weight.profile (Nat.zero_le m)).nonneg
  exact mul_nonneg (by positivity) (integral_nonneg (majorant_nonneg _))

theorem outputCost_integral (D : KernelData ε m) (hω : 0 ≤ ω)
    (hu : Weighted μ w ω u) (ht : 1 ≤ t) :
    let F := outputCost (ι := ι) D w hω u
    let ν := frequencies ι μ
    Integrable F ν ∧
      (∫ k, F k ∂ν) ≤ tameConstant D t * (Fintype.card ι + 1:ℝ)^m *
        (8 * ∫ k, reserve D.order w t ω u k ∂μ)^Fintype.card ι := by
  intro F ν
  let C := tameConstant D t * (Fintype.card ι + 1:ℝ)^m * 8^Fintype.card ι
  let v := fun _ : ι => reserve D.order w t ω u
  let g := fun k : ι → ℝ => ∏ i, v i (k i)
  have hg : Integrable g ν := Integrable.fintype_prod (fun _ => (hu.reserve_integral hω D.order t).1)
  have hh (k : ι → ℝ) : F k ≤ C * g k := by
    have h := (D.tuple hω k (fun i => u (k i))).tame ht
    refine (mul_le_mul_of_nonneg_left h
      (show 0 ≤ ∏ i, w (k i) from Finset.prod_nonneg fun _ _ => hu.nonneg _)).trans_eq ?_
    simp only [KernelData.tuple, Tuple.budget, C, tameConstant, g, v, reserve,
      Finset.prod_mul_distrib]
    ring
  have hF : Integrable F ν := (hg.const_mul C).mono' (outputCost_measurable D hω hu)
    (Eventually.of_forall fun k => by
      rw [Real.norm_of_nonneg (outputCost_nonneg D hω hu.nonneg _ _)]
      exact hh k)
  refine ⟨hF,(integral_mono hF (hg.const_mul C) hh).trans_eq ?_⟩
  rw [integral_const_mul, show (∫ k, g k ∂ν) = ∏ i, ∫ r, v i r ∂μ from
    integral_fintype_prod_eq_prod (E := fun _ => ℝ) (μ := fun _ => μ) v]
  unfold v C
  rw [Finset.prod_const, Finset.card_univ, mul_pow]
  ring

/-- Absolute convergence in order m when only the first-order
integral is small. Neither the constant 1/8 nor the scale ω carry a
loss depending on m. -/
theorem all_orders_summable (D : KernelData ε m) (hω : 0 ≤ ω)
    (hu : Weighted μ w ω u)
    (hl : weightedMass μ w ω (fun k => firstJet D.order (u k)) < 1/8) :
    (∀ n : ℕ, Integrable (outputCost D w hω u) (frequencies (Fin (n+1)) μ)) ∧
      Summable (fun n : ℕ => ∫ k, outputCost D w hω u k ∂frequencies (Fin (n+1)) μ) := by
  obtain ⟨t,ht,hsmall⟩ := hu.reserve_small hω D.order hl
  have hs : 0 ≤ 8 * ∫ k, reserve D.order w t ω u k ∂μ :=
    mul_nonneg (by norm_num) (integral_nonneg fun k => mul_nonneg (hu.nonneg k)
      (tameCost_nonneg D.order ht hω _ _))
  have hg := Series.summable_majorant m _ (tameConstant_nonneg D ht) hs hsmall
  have hm (n : ℕ) := outputCost_integral (ι := Fin (n+1)) D hω hu ht
  refine ⟨fun n => (hm n).1, Summable.of_nonneg_of_le
    (fun _ => integral_nonneg (outputCost_nonneg D hω hu.nonneg u)) ?_
      ((summable_nat_add_iff 1).mpr hg)⟩
  intro n
  simpa only [Fintype.card_fin] using (hm n).2

end GsqgSingular.GraphKernel
