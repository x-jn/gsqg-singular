/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.GraphContinuous
public import GsqgSingular.Horizontal.Lift

@[expose] public section

/-!
# The graph operators in the path Banach space

The coefficient is the integral of the differentiated singular potential
against the product of the graph differences. It is multilinear already
on the full vertical jets, by uniqueness from the zeroth coordinate.
The lift uses the same frequency sum and test identities at every time.
-/

noncomputable section
open Set MeasureTheory Function
namespace GsqgSingular.Horizontal.KernelData
open VerticalJet GraphKernel Weights

variable {ι : Type*} [Fintype ι] {m : ℕ} {ε ω : ℝ} (D : KernelData ε m)

/-- The pre-integral coefficient with the singular kernel included. -/
def integrand (ω : ℝ) (k : ι → ℝ) (u : ι → Jet (domain ε) m) (y : domain ε) :
    Point → ℂ :=
  modeDensity D.α D.c D.χ D.q ω k (fun i => value 0 (u i)) y

variable [Nonempty ι]

theorem integrand_integrable (hω : 0 ≤ ω) (k : ι → ℝ) (u : ι → Jet (domain ε) m)
    (y : domain ε) : Integrable (D.integrand ω k u y) strip := by
  have hi := (D.tuple hω k u).integrable (j := 0) (by simp) y.property
  change Integrable (modeDensity D.α D.c D.χ (iteratedDeriv 0 D.q) ω k
    (fun i => value 0 (u i)) y) strip at hi
  rw [iteratedDeriv_zero] at hi
  exact hi

variable [DecidableEq ι]

theorem output_apply (hω : 0 ≤ ω) (k : ι → ℝ) (u : ι → Jet (domain ε) m)
    (y : domain ε) : coord (domain ε) m 0 (D.result hω k u) y =
      ∫ z, D.integrand ω k u y z ∂strip :=
  (D.tuple hω k u).output_apply y

omit [Nonempty ι] in
theorem integrand_update (ω : ℝ) (k : ι → ℝ) (u : ι → Jet (domain ε) m)
    (i : ι) (a : Jet (domain ε) m) (y : domain ε) (z : Point) :
    D.integrand ω k (update u i a) y z =
      coefficient (Fintype.card ι - 1) D.α D.c D.χ D.q y z *
      (delta ω (k i) y (value 0 a) z *
        ∏ l ∈ Finset.univ.erase i, delta ω (k l) y (value 0 (u l)) z) := by
  unfold integrand modeDensity
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [update_self]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl fun l hl => ?_))
  rw [update_of_ne (Finset.mem_erase.mp hl).1]

theorem output_add (hω : 0 ≤ ω) (k : ι → ℝ) (u : ι → Jet (domain ε) m)
    (i : ι) (a b : Jet (domain ε) m) :
    D.result hω k (update u i (a+b)) =
      D.result hω k (update u i a) + D.result hω k (update u i b) := by
  obtain ⟨hl,hd⟩ := domain_geometry D.small D.upper
  apply coord_zero_injective _ _ hl hd
  refine ContinuousMap.ext fun y => ?_
  rw [map_add, add_apply, D.output_apply, D.output_apply, D.output_apply,
    ← integral_add (D.integrand_integrable hω _ _ y) (D.integrand_integrable hω _ _ y)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [D.integrand_update, value_add, delta, Pi.add_apply]
  ring

theorem output_smul (hω : 0 ≤ ω) (k : ι → ℝ) (u : ι → Jet (domain ε) m)
    (i : ι) (c : ℂ) (a : Jet (domain ε) m) :
    D.result hω k (update u i (c • a)) =
      c • D.result hω k (update u i a) := by
  obtain ⟨hl,hd⟩ := domain_geometry D.small D.upper
  apply coord_zero_injective _ _ hl hd
  refine ContinuousMap.ext fun y => ?_
  rw [map_smul, smul_apply, D.output_apply, D.output_apply, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [D.integrand_update, value_smul, delta, Pi.smul_apply, smul_eq_mul]
  ring

/-- The multiplier of fixed scale at a single frequency tuple. -/
def symbol (hω : 0 ≤ ω) (k : ι → ℝ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : ι => Jet (domain ε) m) (Jet (domain ε) m) where
  toFun u := D.result hω k u
  map_update_add' := by
    intro _ u i a b
    exact D.output_add hω k u i a b
  map_update_smul' := by
    intro _ u i c a
    exact D.output_smul hω k u i c a

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    (W : Weights T)

/-- Simultaneous evaluation of the symbol at all points of the clock. -/
def path (k : ι → ℝ) (u : ι → C(T, Jet (domain ε) m)) : C(T, Jet (domain ε) m) :=
  ⟨fun t => D.symbol (W.ω_pos t).le k (fun i => u i t),
    D.output_continuous W.ω.continuous (fun t => (W.ω_pos t).le)
      continuous_const (continuous_pi fun i => (u i).continuous)⟩

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [CompactSpace T] [FirstCountableTopology T] in
private theorem eval_update [DecidableEq ι] (u : ι → C(T, Jet (domain ε) m))
    (i : ι) (a : C(T, Jet (domain ε) m)) (t : T) :
    (fun l => update u i a l t) = update (fun l => u l t) i (a t) := by
  funext l
  by_cases h : l = i
  · subst l; simp
  · simp [h]

def kernel (k : ι → ℝ) : MultilinearMap (RingHom.id ℂ)
    (fun _ : ι => C(T, Jet (domain ε) m)) C(T, Jet (domain ε) m) where
  toFun := D.path W k
  map_update_add' := by
    intro _ u i a b
    refine ContinuousMap.ext fun t => ?_
    simp only [path, ContinuousMap.coe_mk, eval_update, add_apply,
      MultilinearMap.map_update_add]
  map_update_smul' := by
    intro _ u i c a
    refine ContinuousMap.ext fun t => ?_
    simp only [path, ContinuousMap.coe_mk, eval_update, smul_apply,
      MultilinearMap.map_update_smul, RingHom.id_apply]

theorem kernel_continuous :
    Continuous (fun z : (ι → ℝ) × (ι → C(T, Jet (domain ε) m)) =>
      D.kernel W z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine D.output_continuous (W.ω.continuous.comp continuous_snd)
    (fun z => (W.ω_pos z.2).le) continuous_fst.fst (continuous_pi fun i => ?_)
  exact ((continuous_apply i).comp continuous_fst.snd).eval continuous_snd

/-- Uniform constant depending on the fixed profile and kernel. -/
def cost := (m+1 : ℝ) * D.c * D.Q * ∫ z, majorant D.α z ∂strip

theorem cost_nonneg : 0 ≤ D.cost := by
  have hq := (D.weight.profile (Nat.zero_le _)).nonneg
  have hc := D.hc
  exact mul_nonneg (by positivity) (integral_nonneg (majorant_nonneg _))

omit [CompactSpace T] in
theorem kernel_bound (k : ι → ℝ) (u : ι → C(T, Jet (domain ε) m)) (t : T) :
    A (W.ω t) (∑ i, k i) (D.kernel W k u t) ≤
      D.cost * (Fintype.card ι + 1 : ℝ)^m * 8^Fintype.card ι *
      ∏ i, A (W.ω t) (k i) (u i t) := by
  refine ((D.tuple (W.ω_pos t).le k (fun i => u i t)).total).trans_eq ?_
  simp only [cost, tuple]
  ring

variable {μ : ι → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    {ν : Measure ℝ} [SigmaFinite ν] {U : ι → Weights T}

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- The Dₙ operator, characterized by its frequency pushforward. -/
theorem operator
    (hac : (Measure.pi μ).map (fun k => ∑ i, k i) ≪ ν)
    (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t)
    (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t) :
    ∃ L : ContinuousMultilinearMap ℂ (fun i => (U i).Space (μ i) (domain ε) m)
        (W.Space ν (domain ε) m),
      ‖L‖ ≤ D.cost * (Fintype.card ι + 1 : ℝ)^m * 8^Fintype.card ι ∧
      ∀ u, Integrable (fun k => D.kernel W k (inputs u k)) (Measure.pi μ) ∧
        Tests (Measure.pi μ) (fun k => ∑ i, k i)
        (fun k => D.kernel W k (inputs u k)) ν (coeff (L u)) := by
  have hc := D.cost_nonneg
  refine lift_kernel hac (D.kernel W) (D.kernel_continuous W) hρ hw (by positivity) ?_
  intro k u t
  refine (D.kernel_bound W k u t).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun i _ => A_nonneg (W.ω_pos t).le _ _)
    (fun i _ => A_mono (W.ω_pos t).le (hω t i) _ _)) (by positivity)

end GsqgSingular.Horizontal.KernelData
