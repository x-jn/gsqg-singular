/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Multilinear.lean
   and Gsqg/KernelFubini.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a.
   CC BY 4.0. Uses the one-input kernel and the total-order weights. -/
module

public import GsqgSingular.GraphKernelOrders
public import GsqgSingular.Horizontal.StarProduct
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

/-!
# Absolute convergence and Fourier inversion for graph coefficients

The frequency measure is any sigma-finite Borel measure, so each integral
includes the integer atoms in the mixed convention. Evaluation of the
synthesized vertical jet takes place in the very same function space as
the horizontal product. Joint measurability is proved for the zero
extensions and the rearrangement uses a single product majorant.
-/

noncomputable section
open MeasureTheory Set Filter Function

namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet Horizontal.StarProduct

variable {ι : Type*} [Fintype ι] {μ : Measure ℝ} {m : ℕ} {ε ω α c Q y : ℝ}
  {χ : ℝ → ℝ} {q : ℝ → ℂ}

abbrev frequencies (ι : Type*) [Fintype ι] (μ : Measure ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => μ

/-- Joint measurability including both endpoints of each closed piece. -/
theorem rep_uncurry {X : Type*} [MeasurableSpace X] {E : Set ℝ} [CompactSpace E]
    {f : X → C(E, ℂ)} (hf : StronglyMeasurable f) :
    Measurable (uncurry (fun x => Compactness.rep (f x))) := by
  have hEc : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  let T := Prod.map (id : X → X) (Subtype.val : E → ℝ)
  have hT : MeasurableEmbedding T :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal hEc.measurableSet)
  let F := fun p : X × E => f p.1 p.2
  have hF : Measurable F :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun y x => f x y)
      (fun x => (f x).continuous) (fun y => (ContinuousMap.measurable_eval y).comp
        hf.measurable)).comp measurable_swap
  have heq : uncurry (fun x => Compactness.rep (f x)) = extend T F (fun _ => 0) := by
    funext p
    rcases p with ⟨x,t⟩
    by_cases ht : t ∈ E
    · rw [uncurry_apply_pair, Compactness.rep_of_mem _ ht]
      exact (hT.injective.extend_apply F (fun _ => 0) (x,⟨t,ht⟩)).symm
    · rw [extend_apply' _ _ _ (by
            rintro ⟨u,hu⟩
            exact ht ((show (u.2:ℝ) = t from congrArg Prod.snd hu) ▸ u.2.property))]
      simp [Compactness.rep, ht]
  rw [heq]
  exact hT.measurable_extend hF measurable_const

/-- A chosen strongly measurable Fourier representative, with finite
unweighted total-order mass at the scale in question. -/
structure Data (μ : Measure ℝ) (ω : ℝ) {ε : ℝ} {m : ℕ}
    (u : ℝ → Jet (domain ε) m) : Prop where
  strong : StronglyMeasurable u
  finite : Integrable (fun k => A ω k (u k)) μ

def mass (μ : Measure ℝ) (ω : ℝ) {ε : ℝ} {m : ℕ} (u : ℝ → Jet (domain ε) m) :=
  ∫ k, A ω k (u k) ∂μ

theorem mass_nonneg (μ : Measure ℝ) (hω : 0 ≤ ω) (u : ℝ → Jet (domain ε) m) :
    0 ≤ mass μ ω u := integral_nonneg fun _ => A_nonneg hω _ _

variable {u : ℝ → Jet (domain ε) m}

theorem Data.integrable (h : Data μ ω u) (hω : 0 ≤ ω) : Integrable u μ :=
  h.finite.mono' h.strong.aestronglyMeasurable (Eventually.of_forall fun k => norm_le_A hω k _)

theorem Data.joint (h : Data μ ω u) (j : ℕ) :
    Measurable (uncurry (fun k => value j (u k))) :=
  rep_uncurry ((component _ _ j).continuous.comp_stronglyMeasurable h.strong)

def phase (t : ℝ) := Complex.exp ((t:ℂ) * Complex.I)

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

theorem phase_sum (x : ℝ) (k : ι → ℝ) :
    phase ((∑ i, k i)*x) = ∏ i, phase (k i*x) := by
  simp only [phase, Finset.sum_mul, Complex.ofReal_sum, Complex.exp_sum]

theorem Data.scalar_integrable (h : Data μ ω u) (hω : 0 ≤ ω) (j : ℕ) (x y : ℝ) :
    Integrable (fun k => phase (k*x) * value j (u k) y) μ := by
  have hm : Measurable (fun k => value j (u k) y) :=
    (h.joint j).comp (f := fun k => (k, y)) (by fun_prop)
  refine (h.integrable hω).norm.mono' (Measurable.aestronglyMeasurable
    (by unfold phase; fun_prop)) (Eventually.of_forall fun k => ?_)
  rw [norm_mul, norm_phase, one_mul]
  exact (value_le ..).trans (norm_component_le ..)

theorem synth_value (hu : Integrable u μ) (j : ℕ) (x y : ℝ) :
    (∫ k, phase (k*x) * value j (u k) y ∂μ) = value j (synth μ u x) y := by
  by_cases hy : y ∈ domain ε
  · have he := synth_map ((ContinuousMap.evalCLM ℂ ⟨y,hy⟩).comp (component _ _ j)) hu x
    simp only [value, Compactness.rep_of_mem _ hy]
    exact he
  · simp [value, Compactness.rep, hy]

/-- One physical difference, with its full phase. -/
def phased (ω x y : ℝ) (j : ℕ) (u : ℝ → Jet (domain ε) m) (k : ℝ) (z : Point) : ℂ :=
  phase (k*x) * value j (u k) y - phase (k*(x-ω*z.1)) * value j (u k) (y-z.2)

theorem phased_eq (ω x y : ℝ) (j : ℕ) (u : ℝ → Jet (domain ε) m) (k : ℝ) (z : Point) :
    phased ω x y j u k z = phase (k*x) * delta ω k y (value j (u k)) z := by
  have he : phase (k*(x-ω*z.1)) =
      phase (k*x) * Complex.exp (Complex.I * (↑(-(ω * k * z.1)) : ℂ)) := by
    rw [phase, phase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [phased, he, delta, mul_sub, mul_assoc]

theorem Data.phased_integral (h : Data μ ω u) (hω : 0 ≤ ω) (j : ℕ) (x y : ℝ) (z : Point) :
    (∫ k, phased ω x y j u k z ∂μ) =
      value j (synth μ u x) y - value j (synth μ u (x-ω*z.1)) (y-z.2) := by
  rw [← synth_value (h.integrable hω), ← synth_value (h.integrable hω)]
  exact integral_sub (h.scalar_integrable hω j x y) (h.scalar_integrable hω j _ _)

variable {U : ι → ℝ → Jet (domain ε) m} {j : ι → ℕ}

def jointDensity (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ) (ω x y : ℝ)
    (j : ι → ℕ) (U : ι → ℝ → Jet (domain ε) m) (k : ι → ℝ) (z : Point) :=
  coefficient (Fintype.card ι - 1) α c χ q y z *
    ∏ i, phased ω x y (j i) (U i) (k i) z

def spectral (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ) (ω x y : ℝ)
    (j : ι → ℕ) (U : ι → ℝ → Jet (domain ε) m) (k : ι → ℝ) :=
  phase ((∑ i, k i)*x) * mode α c χ q ω k (fun i => value (j i) (U i (k i))) y

def physical (μ : Measure ℝ) (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ) (ω x y : ℝ)
    (j : ι → ℕ) (U : ι → ℝ → Jet (domain ε) m) (z : Point) :=
  coefficient (Fintype.card ι - 1) α c χ q y z *
    ∏ i, (value (j i) (synth μ (U i) x) y -
      value (j i) (synth μ (U i) (x-ω*z.1)) (y-z.2))

theorem joint_measurable (α c x y : ℝ) (j : ι → ℕ)
    (hχ : Measurable χ) (hq : Continuous q) (hu : ∀ i, Data μ ω (U i)) :
    Measurable (uncurry (jointDensity α c χ q ω x y j U)) := by
  apply ((coefficient_measurable _ α c y hχ hq).comp measurable_snd).mul
  apply Finset.measurable_prod
  intro i _
  have h₁ : Measurable (fun p : (ι → ℝ) × Point => value (j i) (U i (p.1 i)) y) :=
    ((hu i).joint (j i)).comp (f := fun p : (ι → ℝ) × Point => (p.1 i, y)) (by fun_prop)
  have h₂ : Measurable (fun p : (ι → ℝ) × Point => value (j i) (U i (p.1 i)) (y-p.2.2)) :=
    ((hu i).joint (j i)).comp (f := fun p : (ι → ℝ) × Point => (p.1 i, y-p.2.2)) (by fun_prop)
  have hu' : Measurable (fun p : (ι → ℝ) × Point => phase (p.1 i*x)) := by
    unfold phase; fun_prop
  have hv' : Measurable (fun p : (ι → ℝ) × Point => phase (p.1 i*(x-ω*p.2.1))) := by
    unfold phase; fun_prop
  exact (hu'.mul h₁).sub (hv'.mul h₂)

theorem joint_eq (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ) (ω x y : ℝ)
    (j : ι → ℕ) (U : ι → ℝ → Jet (domain ε) m) (k : ι → ℝ) (z : Point) :
    jointDensity α c χ q ω x y j U k z = phase ((∑ i, k i)*x) *
      modeDensity α c χ q ω k (fun i => value (j i) (U i (k i))) y z := by
  simp only [jointDensity, modeDensity, phased_eq, Finset.prod_mul_distrib, phase_sum]
  ring

theorem integral_spectral (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ) (ω x y : ℝ)
    (j : ι → ℕ) (U : ι → ℝ → Jet (domain ε) m) (k : ι → ℝ) :
    (∫ z, jointDensity α c χ q ω x y j U k z ∂strip) = spectral α c χ q ω x y j U k := by
  simp_rw [joint_eq, integral_const_mul]
  rfl

variable [SigmaFinite μ]

theorem integral_physical (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ) (x y : ℝ) (j : ι → ℕ)
    (hω : 0 ≤ ω) (hu : ∀ i, Data μ ω (U i)) (z : Point) :
    (∫ k, jointDensity α c χ q ω x y j U k z ∂frequencies ι μ) =
      physical μ α c χ q ω x y j U z := by
  unfold jointDensity physical
  rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (μ := fun _ : ι => μ) (fun i k => phased ω x y (j i) (U i) k z)]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => (hu i).phased_integral hω (j i) x y z)

/-- Integrable majorant for all frequency variables and the singular kernel. -/
theorem product_majorant (ha : 1 < α) (hb : α < 2)
    (C : ℝ) {w : ι → ℝ → ℝ} (hw : ∀ i, Integrable (w i) μ) :
    let g := fun p : (ι → ℝ) × Point => (∏ i, w i (p.1 i)) * (C * majorant α p.2)
    Integrable g ((frequencies ι μ).prod strip) ∧
    (∫ p, g p ∂(frequencies ι μ).prod strip) =
      (∏ i, ∫ k, w i k ∂μ) * (C * ∫ z, majorant α z ∂strip) := by
  let u := fun k : ι → ℝ => ∏ i, w i (k i)
  have hu : Integrable u (frequencies ι μ) := Integrable.fintype_prod hw
  refine ⟨hu.mul_prod ((majorant_integrable ha hb 3).const_mul C), ?_⟩
  dsimp only
  rw [integral_prod_mul (μ := frequencies ι μ) (ν := strip) u (fun z => C * majorant α z)]
  rw [integral_const_mul, show (∫ k, u k ∂frequencies ι μ) = ∏ i, ∫ k, w i k ∂μ from
    integral_fintype_prod_eq_prod (E := fun _ => ℝ) (μ := fun _ => μ) w]

/-- Fubini at every positive arity. Each of the vertical orders may use
the full available order if all other slots have one order in reserve. -/
theorem inversion (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1) (hq : Profile (domain ε) q Q)
    (hω : 0 ≤ ω) (hε : ε ≤ 1/10) (hu : ∀ i, Data μ ω (U i))
    (i : ι) (hi : j i ≤ m) (hl : ∀ l, l ≠ i → j l + 1 ≤ m)
    (hy : y ∈ domain ε) (x : ℝ) :
    let F := jointDensity α c χ q ω x y j U
    let S := spectral α c χ q ω x y j U
    let M := physical μ α c χ q ω x y j U
    Integrable (uncurry F) ((frequencies ι μ).prod strip) ∧
    Integrable S (frequencies ι μ) ∧ Integrable M strip ∧
    (∫ k, ‖S k‖ ∂frequencies ι μ) ≤
      (∏ l, mass μ ω (U l)) * (c*Q*8^Fintype.card ι * ∫ z, majorant α z ∂strip) ∧
    (∫ k, S k ∂frequencies ι μ) = ∫ z, M z ∂strip := by
  intro F S M
  let C := c*Q*8^Fintype.card ι
  let w := fun l k => A ω k (U l k)
  have hm := joint_measurable α c x y j hχ hq.continuous hu
  obtain ⟨hg,he⟩ := product_majorant ha hb C (w := w) (fun l => (hu l).finite)
  have hbound (p : (ι → ℝ) × Point) :
      ‖uncurry F p‖ ≤ (∏ l, w l (p.1 l)) * (C * majorant α p.2) := by
    have h := jet_inputs (h := 0) hε hω p.1 (fun l => U l (p.1 l)) j i hi hl
    have hh := modeDensity_bound ha hb hc hχb hq h hy p.2
    rw [pow_zero, one_mul] at hh
    change ‖F p.1 p.2‖ ≤ _
    rw [show F p.1 p.2 = _ from joint_eq α c χ q ω x y j U p.1 p.2,
      norm_mul, norm_phase, one_mul]
    exact hh.trans_eq (by unfold C w; ring)
  have hI : Integrable (uncurry F) ((frequencies ι μ).prod strip) :=
    hg.mono' hm.aestronglyMeasurable (Eventually.of_forall hbound)
  have hS : Integrable S (frequencies ι μ) :=
    hI.integral_prod_left.congr (Eventually.of_forall (integral_spectral _ _ _ _ _ _ _ _ _))
  have hM : Integrable M strip := hI.integral_prod_right.congr
    (Eventually.of_forall (integral_physical α c χ q x y j hω hu))
  refine ⟨hI, hS, hM, ?_, ?_⟩
  · refine (integral_mono hS.norm hI.norm.integral_prod_left ?_).trans ?_
    · intro k
      change ‖S k‖ ≤ ∫ z, ‖F k z‖ ∂strip
      rw [show S k = ∫ z, F k z ∂strip from (integral_spectral _ _ _ _ _ _ _ _ _ _).symm]
      exact norm_integral_le_integral_norm _
    · rw [← integral_prod _ hI.norm]
      exact (integral_mono hI.norm hg hbound).trans_eq he
  · have hh := integral_integral_swap hI
    unfold F at hh
    simp_rw [integral_spectral, integral_physical α c χ q x y j hω hu] at hh
    exact hh

end GsqgSingular.GraphKernel
