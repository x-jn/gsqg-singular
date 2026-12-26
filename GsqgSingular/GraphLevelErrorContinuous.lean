/- Jianuo Xu, 2026. CC BY 4.0.
   Joint continuity follows the argument in Horizontal/GraphContinuous.lean
   with a regular integrable horizontal majorant. -/
module

public import GsqgSingular.GraphLevelModeJet
public import GsqgSingular.GraphLevelPeriodicTaylor
public import GsqgSingular.Horizontal.GraphContinuous

@[expose] public section

/-!
# Continuity of the periodic correction in the full vertical jet norm
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace GsqgSingular.GraphLevel.ErrorMode
open Horizontal Horizontal.VerticalJet
open GraphKernel (Profile degree_le delta delta_le strip)

/-- Fixed physical data and period. The inherited profile is shared
with the infinite-strip multiplier. -/
structure Family (ε : ℝ) (m : ℕ) extends KernelData ε m where
  L : ℝ
  δ : ℝ
  period : Period α L δ

namespace Family

variable {ι : Type*} [Fintype ι] {m : ℕ} {ε : ℝ} (D : Family ε m)

abbrev tuple {ω : ℝ} (hω : 0 ≤ ω) (k : ι → ℝ) (u : ι → Jet (domain ε) m) :=
  D.toKernelData.tuple hω k u

variable {X : Type*} [TopologicalSpace X] {ω : X → ℝ} {k : X → ι → ℝ}
    {u : X → ι → Jet (domain ε) m} {y : X → ℝ}

theorem density_continuous (hω : Continuous ω) (hk : Continuous k) (hu : Continuous u)
    (hy : Continuous y) (hy' : ∀ x, y x ∈ domain ε)
    {q : ℝ → ℂ} (hq : Profile (domain ε) q D.Q) (j : ι → ℕ) (z : Point) :
    Continuous (fun x => density D.α D.L D.δ q (ω x) (k x)
      (fun i => value (j i) (u x i)) (y x) z) := by
  let K := fun x => coefficient (Fintype.card ι - 1) D.α D.L D.δ q (y x) z
  have hK : Continuous K := by
    have hq' := hq.continuous
    unfold K coefficient
    fun_prop
  have hs (x : X) (hx : K x ≠ 0) : y x - z.2 ∈ domain ε := by
    by_contra h
    exact hx (by simp [K,coefficient,hq.support _ h])
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun a => K a * ∏ i,
    delta (ω a) (k a i) (y a) (value (j i) (u a i)) z) (𝓝 x)
    (𝓝 (K x * ∏ i, delta (ω x) (k x i) (y x) (value (j i) (u x i)) z))
  by_cases hx : K x = 0
  · rw [hx, zero_mul]
    let b := fun a => ∏ i, 2 * ‖u a i‖
    have hb : Continuous b := continuous_finsetProd _ fun i _ =>
      continuous_const.mul (((continuous_apply i).comp hu).norm)
    refine squeeze_zero_norm' (a := fun a => ‖K a‖ * b a) ?_ ?_
    · refine Eventually.of_forall fun a => ?_
      rw [norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
        (norm_nonneg _)
      intro i _
      rw [two_mul]
      exact (delta_le ..).trans (add_le_add
        ((value_le _ _ _).trans (norm_component_le _ _ _ _))
        ((value_le _ _ _).trans (norm_component_le _ _ _ _)))
    · have hc : Continuous (fun a => ‖K a‖ * b a) := hK.norm.mul hb
      simpa only [hx, norm_zero, zero_mul] using hc.tendsto x
  have hshift : Tendsto (fun a => y a - z.2) (𝓝 x) (𝓝[domain ε] (y x - z.2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hy.sub continuous_const).tendsto x, ?_⟩
    filter_upwards [(hK.tendsto x).eventually_ne hx] with a ha using hs a ha
  have hy₀ := tendsto_nhdsWithin_iff.mpr ⟨hy.tendsto x, Eventually.of_forall hy'⟩
  refine (hK.tendsto x).mul (tendsto_finsetProd _ fun i _ => ?_)
  have hi := ((continuous_apply i).comp hu).tendsto x
  have hp : Continuous (fun a => Complex.exp (Complex.I * (↑(-(ω a * k a i * z.1)) : ℂ))) := by
    fun_prop
  exact (value_tendsto (j i) hi hy₀ (hy' x)).sub
    ((hp.tendsto x).mul (value_tendsto (j i) hi hshift (hs x hx)))

variable [FirstCountableTopology X]

/-- The component indexed by a given distribution of vertical derivatives
is jointly continuous through the boundary of either closed band. -/
theorem part_continuous (hω : Continuous ω) (hs : ∀ x, 0 ≤ ω x)
    (hk : Continuous k) (hu : Continuous u) (hy : Continuous y)
    (hy' : ∀ x, y x ∈ domain ε) {j : Option ι → ℕ} (hj : (∑ i, j i) ≤ m) :
    Continuous (fun x => part (D.tuple (hs x) (k x) (u x)) D.L D.δ j (y x)) := by
  let F := fun x => density D.α D.L D.δ (iteratedDeriv (j none) D.q)
    (ω x) (k x) (fun i => value (j (some i)) (u x i)) (y x)
  let B := fun x => size D.α D.L D.Q (fun i => A (ω x) (k x i) (u x i))
  have hB : Continuous B := by
    refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
    unfold A P
    refine continuous_finsetSum _ fun l _ => Continuous.mul ?_ ?_
    · exact (continuous_const.add (hω.mul ((continuous_apply i).comp hk).abs)).pow _
    · exact ((coord _ m l).continuous.comp ((continuous_apply i).comp hu)).norm
  have hq := D.weight.profile ((degree_le j none).trans hj)
  have hb (x : X) (z : Point) : ‖F x z‖ ≤ B x * GraphKernel.tail D.α (D.L/2) z.1 :=
    density_bound D.period hq (ω x) (k x) (bounded (D.tuple (hs x) (k x) (u x)) hj) (y x) z
  have ht : Integrable (fun z : Point => GraphKernel.tail D.α (D.L/2) z.1) strip :=
    (GraphKernel.tail_mass D.ha (half_pos D.period.pos)).1.comp_fst _
  apply continuous_iff_continuousAt.mpr
  intro x
  refine continuousAt_of_dominated (F := F) ?_ ?_
    (ht.const_mul (B x+1)) ?_
  · exact Eventually.of_forall fun a =>
      (density_integrable D.period hq (ω a) (k a)
        (bounded (D.tuple (hs a) (k a) (u a)) hj) (y a)).aestronglyMeasurable
  · filter_upwards [(hB.tendsto x).eventually (gt_mem_nhds
      (lt_add_one (B x)))] with a ha
    exact Eventually.of_forall fun z => (hb a z).trans
      (mul_le_mul_of_nonneg_right ha.le (tail_nonneg _ _ _))
  · exact Eventually.of_forall fun z => (D.density_continuous hω hk hu hy hy' hq
      (fun i => j (some i)) z).continuousAt

variable [DecidableEq ι]

/-- Fix the domain in the codomain independently of frequency and scale. -/
def result {ω : ℝ} (hω : 0 ≤ ω) (k : ι → ℝ) (u : ι → Jet (domain ε) m) :
    Jet (domain ε) m := output (D.tuple hω k u) D.period

theorem result_leibniz {ω : ℝ} (hω : 0 ≤ ω) (k : ι → ℝ) (u : ι → Jet (domain ε) m)
    (r : Fin (m+1)) (y : domain ε) :
    coord (domain ε) m r (D.result hω k u) y =
      ∑ j ∈ distributions ι r.val, (Nat.multinomial Finset.univ j : ℂ) *
        part (D.tuple hω k u) D.L D.δ j y :=
  output_leibniz (D.tuple hω k u) D.period r y

/-- Joint continuity in the Banach norm of the full jet. -/
theorem output_continuous (hω : Continuous ω) (hs : ∀ x, 0 ≤ ω x)
    (hk : Continuous k) (hu : Continuous u) :
    Continuous (fun x => D.result (hs x) (k x) (u x)) := by
  let v := fun x => D.result (hs x) (k x) (u x)
  have hc (r : Fin (m+1)) : Continuous (fun x => coord (domain ε) m r (v x)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : X × domain ε => coord (domain ε) m r (v z.1) z.2)
    simp only [v, D.result_leibniz]
    refine continuous_finsetSum _ fun j hj => continuous_const.mul ?_
    exact D.part_continuous (hω.comp continuous_fst) (fun z => hs z.1)
      (hk.comp continuous_fst) (hu.comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd) (fun z => z.2.property)
      ((mem_distributions.mp hj).trans_le (Nat.le_of_lt_succ r.isLt))
  have hv : Continuous (fun x => (v x).val) :=
    (PiLp.continuous_toLp 1 _).comp (continuous_pi hc)
  exact hv.subtype_mk (fun x => (v x).property)

end Family
end GsqgSingular.GraphLevel.ErrorMode
