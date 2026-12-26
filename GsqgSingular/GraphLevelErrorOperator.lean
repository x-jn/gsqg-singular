/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelErrorContinuous
public import GsqgSingular.Horizontal.Lift

@[expose] public section

/-!
# The periodic correction in the path Banach space

The coefficient is the integral of the differentiated smooth correction
against the product of the graph differences. It is multilinear already
on the full vertical jets, by uniqueness from the zeroth coordinate.
The lift uses the same frequency sum and test identities at every time.
-/

noncomputable section
open Set MeasureTheory Function
namespace GsqgSingular.GraphLevel.ErrorMode.Family
open Horizontal Horizontal.VerticalJet Horizontal.Weights
open GraphKernel (strip delta tailMass)

variable {ι : Type*} [Fintype ι] {m : ℕ} {ε ω : ℝ} (D : Family ε m)

/-- The pre-integral coefficient with the periodic correction included. -/
def integrand (ω : ℝ) (k : ι → ℝ) (u : ι → Jet (domain ε) m) (y : domain ε) :
    Point → ℂ :=
  density D.α D.L D.δ D.q ω k (fun i => value 0 (u i)) y

theorem integrand_integrable (hω : 0 ≤ ω) (k : ι → ℝ) (u : ι → Jet (domain ε) m)
    (y : domain ε) : Integrable (D.integrand ω k u y) strip := by
  have hq : GraphKernel.Profile (domain ε) D.q D.Q := by
    simpa only [iteratedDeriv_zero] using D.weight.profile (Nat.zero_le m)
  exact density_integrable D.period hq ω k
    (bounded (D.tuple hω k u) (j := 0) (by simp)) y

variable [DecidableEq ι]

theorem output_apply (hω : 0 ≤ ω) (k : ι → ℝ) (u : ι → Jet (domain ε) m)
    (y : domain ε) : coord (domain ε) m 0 (D.result hω k u) y =
      ∫ z, D.integrand ω k u y z ∂strip :=
  ErrorMode.output_apply (D.tuple hω k u) D.period y

theorem integrand_update (ω : ℝ) (k : ι → ℝ) (u : ι → Jet (domain ε) m)
    (i : ι) (a : Jet (domain ε) m) (y : domain ε) (z : Point) :
    D.integrand ω k (update u i a) y z =
      coefficient (Fintype.card ι - 1) D.α D.L D.δ D.q y z *
      (delta ω (k i) y (value 0 a) z *
        ∏ l ∈ Finset.univ.erase i, delta ω (k l) y (value 0 (u l)) z) := by
  unfold integrand density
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

omit [Fintype ι] [DecidableEq ι] [CompactSpace T] [FirstCountableTopology T] in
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

/-- The complete period dependence is in the factor L^(1-α). -/
def operatorCost := (m+1 : ℝ) * D.Q * errorSize D.α * (6 * tailMass D.α (D.L/2))

theorem operatorCost_nonneg : 0 ≤ D.operatorCost := by
  have hq := (D.weight.profile (Nat.zero_le _)).nonneg
  have hc := errorSize_nonneg D.ha D.hb
  have hα := sub_pos.mpr D.ha
  have hL := D.period.pos
  unfold operatorCost tailMass
  positivity

theorem operatorCost_formula :
    D.operatorCost = ((m+1 : ℝ) * D.Q * errorSize D.α *
      (6 * 2 * (1 + 1/(D.α-1)) / (2:ℝ)^(1-D.α))) * D.L^(1-D.α) := by
  unfold operatorCost tailMass
  rw [Real.div_rpow D.period.pos.le (by norm_num : (0:ℝ) ≤ 2)]
  ring

variable [Nonempty ι]

omit [CompactSpace T] in
theorem kernel_bound (k : ι → ℝ) (u : ι → C(T, Jet (domain ε) m)) (t : T) :
    A (W.ω t) (∑ i, k i) (D.kernel W k u t) ≤
      D.operatorCost * (Fintype.card ι + 1 : ℝ)^m * 8^Fintype.card ι *
      ∏ i, A (W.ω t) (k i) (u i t) := by
  refine (total (D.tuple (W.ω_pos t).le k (fun i => u i t)) D.period).trans ?_
  simp only [size,tuple,KernelData.tuple]
  have hn : errorRatio D.L ^ (Fintype.card ι - 1) ≤ 4^Fintype.card ι :=
    (pow_le_pow_left₀ (errorRatio_pos D.period.pos).le D.period.ratio _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  have hp : 0 ≤ ∏ i, A (W.ω t) (k i) (u i t) :=
    Finset.prod_nonneg fun _ _ => A_nonneg (W.ω_pos t).le _ _
  have hc := D.operatorCost_nonneg
  calc
    _ = D.operatorCost * (Fintype.card ι + 1 : ℝ)^m *
        (errorRatio D.L ^ (Fintype.card ι-1) * 2^Fintype.card ι) *
         ∏ i, A (W.ω t) (k i) (u i t) := by unfold operatorCost; ring
    _ ≤ D.operatorCost * (Fintype.card ι + 1 : ℝ)^m *
        (4^Fintype.card ι * 2^Fintype.card ι) * ∏ i, A (W.ω t) (k i) (u i t) := by gcongr
    _ = _ := by rw [← mul_pow]; norm_num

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
      ‖L‖ ≤ D.operatorCost * (Fintype.card ι + 1 : ℝ)^m * 8^Fintype.card ι ∧
      ∀ u, Integrable (fun k => D.kernel W k (inputs u k)) (Measure.pi μ) ∧
        Tests (Measure.pi μ) (fun k => ∑ i, k i)
        (fun k => D.kernel W k (inputs u k)) ν (coeff (L u)) := by
  have hc := D.operatorCost_nonneg
  refine lift_kernel hac (D.kernel W) (D.kernel_continuous W) hρ hw (by positivity) ?_
  intro k u t
  refine (D.kernel_bound W k u t).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun i _ => A_nonneg (W.ω_pos t).le _ _)
    (fun i _ => A_mono (W.ω_pos t).le (hω t i) _ _)) (by positivity)

end GsqgSingular.GraphLevel.ErrorMode.Family
