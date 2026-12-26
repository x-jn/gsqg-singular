/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelOrders

@[expose] public section

/-!
# Joint continuity of the graph multiplier

All frequencies, the horizontal scale, the inputs and the evaluation
point may vary simultaneously. At a zero of the translated profile the
integrand tends to zero without requiring a continuous zero extension
of the input jets across a boundary.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace GsqgSingular.Horizontal
open VerticalJet GraphKernel

variable {ι : Type*} [Fintype ι] {m : ℕ} {ε : ℝ} {E : Set ℝ} [CompactSpace E]

theorem value_add (j : ℕ) (u v : Jet E m) : value j (u+v) = value j u + value j v := by
  rw [value, map_add, rep_add]
  rfl

theorem value_smul (j : ℕ) (c : ℂ) (u : Jet E m) : value j (c • u) = c • value j u := by
  rw [value, map_smul, rep_smul]
  rfl

theorem value_sub (j : ℕ) (u v : Jet E m) : value j (u-v) = value j u - value j v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ v, value_add, value_smul, neg_one_smul, sub_eq_add_neg]

theorem value_tendsto {X : Type*} {l : Filter X} {u : X → Jet E m} {y : X → ℝ}
    {u₀ : Jet E m} {y₀ : ℝ} (j : ℕ) (hu : Tendsto u l (𝓝 u₀))
    (hy : Tendsto y l (𝓝[E] y₀)) (hy₀ : y₀ ∈ E) :
    Tendsto (fun x => value j (u x) (y x)) l (𝓝 (value j u₀ y₀)) := by
  have h₀ : Tendsto (fun x => value j u₀ (y x)) l (𝓝 (value j u₀ y₀)) :=
    ((continuousOn_rep E (component E m j u₀)) y₀ hy₀).tendsto.comp hy
  have hd : Tendsto (fun x => value j (u x - u₀) (y x)) l (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall (fun x =>
      (value_le j (u x - u₀) (y x)).trans (norm_component_le _ _ _ _)))
      (tendsto_iff_norm_sub_tendsto_zero.mp hu)
  simpa only [value_sub, Pi.sub_apply, sub_add_cancel, zero_add] using hd.add h₀

/-- Parameters independent of the frequency tuple and the clock. -/
structure KernelData (ε : ℝ) (m : ℕ) where
  α : ℝ
  c : ℝ
  Q : ℝ
  χ : ℝ → ℝ
  q : ℝ → ℂ
  ha : 1 < α
  hb : α < 2
  hc : 0 ≤ c
  small : 0 < ε
  upper : ε ≤ 1/10
  order : 0 < m
  cutoff : Measurable χ
  bound : ∀ r, |χ r| ≤ 1
  weight : GraphKernel.ProfileJet ε m q Q

namespace KernelData

variable (D : KernelData ε m)

def tuple {ω : ℝ} (hω : 0 ≤ ω) (k : ι → ℝ) (u : ι → Jet (domain ε) m) :
    GraphKernel.Tuple ι m :=
  ⟨D.α, D.c, ε, ω, D.Q, D.χ, D.q, k, u, D.ha, D.hb, D.hc, D.small, D.upper,
   hω, D.order, D.cutoff, D.bound, D.weight⟩

variable {X : Type*} [TopologicalSpace X] {ω : X → ℝ} {k : X → ι → ℝ}
    {u : X → ι → Jet (domain ε) m} {y : X → ℝ}

theorem density_continuous (hω : Continuous ω) (hk : Continuous k) (hu : Continuous u)
    (hy : Continuous y) (hy' : ∀ x, y x ∈ domain ε)
    {q : ℝ → ℂ} (hq : Profile (domain ε) q D.Q) (j : ι → ℕ) (z : Point) :
    Continuous (fun x => modeDensity D.α D.c D.χ q (ω x) (k x)
      (fun i => value (j i) (u x i)) (y x) z) := by
  let K := fun x => coefficient (Fintype.card ι - 1) D.α D.c D.χ q (y x) z
  have hK : Continuous K := (coefficient_continuous _ _ _ _ hq.continuous z).comp hy
  have hs (x : X) (hx : K x ≠ 0) : y x - z.2 ∈ domain ε := by
    by_contra h
    exact hx (hq.coefficient_zero _ _ _ _ h)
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

variable [FirstCountableTopology X] [Nonempty ι]

/-- The component indexed by a given distribution of vertical derivatives
is jointly continuous through the boundary of either closed band. -/
theorem part_continuous (hω : Continuous ω) (hs : ∀ x, 0 ≤ ω x)
    (hk : Continuous k) (hu : Continuous u) (hy : Continuous y)
    (hy' : ∀ x, y x ∈ domain ε) {j : Option ι → ℕ} (hj : (∑ i, j i) ≤ m) :
    Continuous (fun x => (D.tuple (hs x) (k x) (u x)).part j (y x)) := by
  let F := fun x => modeDensity D.α D.c D.χ (iteratedDeriv (j none) D.q)
    (ω x) (k x) (fun i => value (j (some i)) (u x i)) (y x)
  let B := fun x => D.c * D.Q * 8^Fintype.card ι * ∏ i, A (ω x) (k x i) (u x i)
  have hB : Continuous B := by
    refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
    unfold A P
    refine continuous_finsetSum _ fun l _ => Continuous.mul ?_ ?_
    · exact (continuous_const.add (hω.mul ((continuous_apply i).comp hk).abs)).pow _
    · exact ((coord _ m l).continuous.comp ((continuous_apply i).comp hu)).norm
  have hq := D.weight.profile ((degree_le j none).trans hj)
  have hsum : (∑ i, j (some i)) + 0 ≤ m := by
    rw [Fintype.sum_option] at hj
    omega
  have hb (x : X) (z : Point) : ‖F x z‖ ≤ B x * majorant D.α z := by
    obtain ⟨i,hi,hl,_⟩ := exists_free (hs x) (k x) (fun i => j (some i)) D.order hsum
    have hh := jet_inputs D.upper (hs x) (k x) (u x) (fun i => j (some i)) i hi hl
    simpa only [pow_zero, one_mul] using
      modeDensity_bound D.ha D.hb D.hc D.bound hq hh (hy' x) z
  apply continuous_iff_continuousAt.mpr
  intro x
  refine continuousAt_of_dominated (F := F) ?_ ?_
    ((majorant_integrable D.ha D.hb 3).const_mul (B x+1)) ?_
  · exact Eventually.of_forall fun a =>
      ((D.tuple (hs a) (k a) (u a)).integrable hj (hy' a)).aestronglyMeasurable
  · filter_upwards [(hB.tendsto x).eventually (gt_mem_nhds
      (lt_add_one (B x)))] with a ha
    exact Eventually.of_forall fun z => (hb a z).trans
      (mul_le_mul_of_nonneg_right ha.le (majorant_nonneg _ _))
  · exact Eventually.of_forall fun z => (D.density_continuous hω hk hu hy hy' hq
      (fun i => j (some i)) z).continuousAt

variable [DecidableEq ι]

/-- Fix the domain in the codomain independently of frequency and scale. -/
def result {ω : ℝ} (hω : 0 ≤ ω) (k : ι → ℝ) (u : ι → Jet (domain ε) m) :
    Jet (domain ε) m := (D.tuple hω k u).output

theorem result_leibniz {ω : ℝ} (hω : 0 ≤ ω) (k : ι → ℝ) (u : ι → Jet (domain ε) m)
    (r : Fin (m+1)) (y : domain ε) :
    coord (domain ε) m r (D.result hω k u) y =
      ∑ j ∈ distributions ι r.val, (Nat.multinomial Finset.univ j : ℂ) *
        (D.tuple hω k u).part j y :=
  (D.tuple hω k u).output_leibniz r y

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

end KernelData
end GsqgSingular.Horizontal
