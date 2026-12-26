/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelFirst
public import GsqgSingular.GraphKernelPrincipal
public import GsqgSingular.GraphKernelConvergence
public import GsqgSingular.GraphKernelStrong
public import GsqgSingular.GraphKernelSymmetry
public import GsqgSingular.GraphKernelShift

@[expose] public section

/-!
# Graph estimates for the normalized two-sided bump

The main statement here applies to the uncut potential and every
finite smooth cutoff. It bounds the physical mixed derivatives of the
graph difference in total order. The only smallness test is at order one.

* `Tuple.free`, `Tuple.total` and `Tuple.strong_coord` are the mode
  estimates for (nl:free), (nl:total) and (nl:strong).
* `Tuple.principal_uniform` recovers every component after disk deletion.
* `synthesis` and `graph_frozen` identify the absolutely converging
  expansion (nl:exp) and the normalized multiplier (nl:linear).
* `signed_cutoff` gives the power saving in physical mixed derivatives
  when truncating horizontally and vertically at the same scale.
* `firstWave_tangent` identifies the first variation in (nl:wave).
  `firstWave_regular` takes a common radius for all derivative orders.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet
open GraphLevel (signedDensity)

variable {m : ℕ} {α ε σ d : ℝ} {φ χ ρ : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
  {μ : Measure ℝ} [SigmaFinite μ] {u : ℝ → Jet (domain ε) m} {f : Field}

/-- One finite constant controls all mixed derivatives. For each
vertical index the horizontal derivatives exist in the sup norm. -/
def Regular (ε : ℝ) (m : ℕ) (σ : ℝ) (K : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (f : Field) : Prop :=
  let F := fun X => graphDifference K σ (signedDensity φ) f (σ*X)
  (∀ X, ContDiffOn ℝ m (F X) (domain ε)) ∧
  ∃ B : ℝ, 0 ≤ B ∧ ∀ j : Fin (m+1), ∃ V : ℝ → C(domain ε,ℂ),
    ContDiff ℝ (m-j.val : ℕ) V ∧
    (∀ X : ℝ, ∀ y : domain ε, V X y =
      iteratedDerivWithin j.val (fun t => (F X t:ℂ)) (domain ε) y) ∧
    ∀ h ≤ m-j.val, ∀ X : ℝ, ‖iteratedDeriv h V X‖ ≤ B

theorem signed_regular (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hm : 0 < m) (hu : Data μ σ u) (hσ : 0 ≤ σ)
    (hs : mass μ σ (fun k => firstJet hm (u k)) ≤ 1/32)
    (hf : Measurable f) (hrep : Represents μ u f)
    (hK : Agrees K α (greenConstant α) χ)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1) :
    Regular ε m σ K φ f := by
  obtain ⟨Q,hq⟩ := signed_profileJet h m
  let D : KernelData ε m :=
    ⟨α, greenConstant α, Q, χ, fun t => (signedDensity φ t:ℂ),
      ha, hb, (greenConstant_pos ha hb).le, h₀, hε, hm, hχ, hχb, hq⟩
  have he : D.q = fun t => (signedDensity φ t:ℂ) := rfl
  have hs' : mass μ σ (fun k => firstJet D.order (u k)) < 1/8 :=
    lt_of_le_of_lt hs (by norm_num)
  obtain ⟨hi,hg⟩ := all_orders_summable D hσ hu.unitWeight
    (by simpa only [weightedMass, mass, one_mul] using hs')
  refine ⟨fun X => (graph_vertical D he hK hu hσ hs hf hrep (σ*X)).1,
    ∑' n, budgetIntegral μ D hσ u n, ?_, ?_⟩
  · exact tsum_nonneg fun n => integral_nonneg (outputCost_nonneg D hσ (fun _ => zero_le_one) u)
  intro j
  obtain ⟨hc,hj,_⟩ := graph_mixed D he hK hu hσ hs hf hrep j
  refine ⟨mixedSeries μ D hσ u j 0, hc, hj, ?_⟩
  intro r hr X
  rw [(mixed_regular D hσ hu hs' j).2 r hr]
  have hb' (n : ℕ) := mixedTerm_bound D hσ u hr n X (hi n)
  exact (Summable.of_norm_bounded hg hb').hasSum.norm_le_of_bounded hg.hasSum hb'

/-- The same first order radius suffices at every finite total order for both
the full plane and the rectangular truncation in the one band equation. -/
theorem regular_graph (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hm : 0 < m) (hu : Data μ σ u) (hσ : 0 ≤ σ)
    (hs : mass μ σ (fun k => firstJet hm (u k)) ≤ 1/32)
    (hf : Measurable f) (hrep : Represents μ u f) :
    Regular ε m σ (potential α (greenConstant α)) φ f ∧
    ∀ ρ : ℝ → ℝ, Window ρ → ∀ d : ℝ, 8 ≤ d →
      Regular ε m σ (cutoff ρ d α (greenConstant α)) φ f := by
  constructor
  · exact signed_regular ha hb h h₀ hε hm hu hσ hs hf hrep
      (agrees_full α (greenConstant α)) measurable_const (by simp)
  · intro ρ hρ d hd
    exact signed_regular ha hb h h₀ hε hm hu hσ hs hf hrep
      (agrees_cutoff _ _ hρ.one hd)
      (hρ.smooth.continuous.measurable.comp (measurable_id.div_const d)) (fun _ => hρ.bound _)

theorem firstJet_unique (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hm : 0 < m)
    {v : Jet (domain ε) m} {w : Jet (domain ε) 1}
    (he : EqOn (value 0 v) (value 0 w) (domain ε)) : firstJet hm v = w := by
  obtain ⟨hl,hd⟩ := domain_geometry h₀ hε
  apply coord_zero_injective _ _ hl hd
  apply ContinuousMap.ext
  intro y
  have hh : value 0 (firstJet hm v) y = value 0 w y := by
    rw [firstJet_value]
    exact he y.property
  rw [value, value, Compactness.rep_of_mem _ y.property, Compactness.rep_of_mem _ y.property,
    component_eq _ _ (Nat.zero_le _)] at hh
  exact hh

/-- Only the first order coefficients enter the radius for all orders. -/
theorem HarmonicPair.regular {g : ℝ → ℂ} {a r : ℝ}
    {v w : Jet (domain ε) 1} (hp : HarmonicPair α ε φ σ a g v w)
    (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hσ : 0 ≤ σ) (he : Band.GraphMode (Band.density φ) (α-1) σ 0 a g)
    (hg : ContDiff ℝ ∞ g) (hs : |r| * (A σ 1 v + A σ (-1) w) ≤ 1/32) :
    ∀ m : ℕ, 0 < m →
      Regular ε m σ (potential α (greenConstant α)) φ (r • firstWave g) ∧
      ∀ ρ : ℝ → ℝ, Window ρ → ∀ d : ℝ, 8 ≤ d →
        Regular ε m σ (cutoff ρ d α (greenConstant α)) φ (r • firstWave g) := by
  intro j hj
  have hf (j : ℕ) : ContDiffOn ℝ j g (domain ε) := (hg.of_le (by simp)).contDiffOn
  obtain ⟨V,W,_,hP⟩ := harmonic_pair ha hb h h₀ hε hσ hj he (hf j)
  have hv : firstJet hj V = v := firstJet_unique h₀ hε hj (hP.1.trans hp.1.symm)
  have hw : firstJet hj W = w := by
    refine firstJet_unique h₀ hε hj (fun t ht => ?_)
    simp only [hP.2.1,hp.2.1,hP.1 ht,hp.1 ht]
  have he' : (fun k => firstJet hj (pairData V W r k)) = pairData v w r := by
    rw [← hv,← hw]
    funext k
    unfold pairData firstJet
    split_ifs <;> simp only [map_smul,map_zero]
  refine regular_graph ha hb h h₀ hε hj (pairData_spec V W σ r).1 hσ ?_
    (measurable_const.smul (firstWave_measurable hg.continuous.measurable)) (hP.represents r)
  rw [he', (pairData_spec v w σ r).2]
  exact hs

/-- A single positive amplitude works simultaneously for every finite
number of derivatives of the nonlinear potential on the leading wave. -/
theorem firstWave_regular {g : ℝ → ℂ} {a : ℝ}
    (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hσ : 0 ≤ σ) (he : Band.GraphMode (Band.density φ) (α-1) σ 0 a g)
    (hg : ContDiff ℝ ∞ g) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, |r| ≤ R → ∀ m : ℕ, 0 < m →
      Regular ε m σ (potential α (greenConstant α)) φ (r • firstWave g) ∧
      ∀ ρ : ℝ → ℝ, Window ρ → ∀ d : ℝ, 8 ≤ d →
        Regular ε m σ (cutoff ρ d α (greenConstant α)) φ (r • firstWave g) := by
  have hf (j : ℕ) : ContDiffOn ℝ j g (domain ε) := (hg.of_le (by simp)).contDiffOn
  obtain ⟨v,w,_,hp⟩ := harmonic_pair ha hb h h₀ hε hσ Nat.zero_lt_one he (hf 1)
  let N := A σ 1 v + A σ (-1) w
  have hN : 0 ≤ N := add_nonneg (A_nonneg hσ _ _) (A_nonneg hσ _ _)
  refine ⟨1/32/(1+N), by positivity, ?_⟩
  intro r hr
  refine hp.regular ha hb h h₀ hε hσ he hg ?_
  have hh := (le_div_iff₀ (by positivity : 0 < 1+N)).mp hr
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg r)).trans hh

end GsqgSingular.GraphKernel
