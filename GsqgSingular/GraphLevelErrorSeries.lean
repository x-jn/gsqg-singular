/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Multilinear.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   The smooth periodic correction requires only a displacement bound. -/
module

public import GsqgSingular.GraphLevelPeriodicTaylor

@[expose] public section

/-!
# Integrated series for the true periodic graph correction

Absolute convergence and the strip change of variables are established
before subtracting any two physical graph potentials.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology

namespace GsqgSingular.GraphLevel.ErrorMode
open GraphKernel (primitive strip tailMass Profile displacement)

variable {α L δ ω y Q : ℝ} {E : Set ℝ} {q : ℝ → ℂ} {p : ℝ → ℝ}
  {Δ : Point → ℝ} {x : Point} {f : Field} {K G : ℝ → ℝ → ℝ}

structure Height (E : Set ℝ) (p : ℝ → ℝ) (Q y : ℝ) (Δ : Point → ℝ) : Prop where
  regular : Continuous p
  bound : ∀ t, |p t| ≤ Q
  support : ∀ t ∉ E, p t = 0
  width : ∀ t ∈ E, |y-t| ≤ 3
  measurable : Measurable Δ
  small : ∀ z, y-z.2 ∈ E → |Δ z| ≤ 1/8

theorem Height.profile (h : Height E p Q y Δ) : Profile E (fun u => (p u : ℂ)) Q :=
  ⟨Complex.continuous_ofReal.comp h.regular, fun u => by simpa using h.bound u,
    fun u hu => by simp [h.support u hu]⟩

theorem Height.zero (h : Height E p Q y Δ) : Height E p Q y 0 :=
  ⟨h.regular,h.bound,h.support,h.width,measurable_const, fun _ _ => by norm_num⟩

theorem Height.vertical (h : Height E p Q y Δ) {z : Point} (hz : y-z.2 ∈ E) :
    |z.2| ≤ 3 := by simpa only [sub_sub_cancel] using h.width _ hz

theorem Height.slab (h : Height E p Q y Δ) {z : Point} (hz : y-z.2 ∈ E) :
    |z.2 + Δ z| ≤ 4 := (abs_add_le _ _).trans (by linarith [h.vertical hz,h.small z hz])

def graphDensity (K : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (y : ℝ) (Δ : Point → ℝ) (z : Point) : ℝ :=
  -(p (y-z.2) * primitive K z.1 (z.2+Δ z))

theorem Height.integrable (h : Height E p Q y Δ) (hK : StripKernel K) :
    Integrable (graphDensity K p y Δ) strip := by
  have hm : Measurable (graphDensity K p y Δ) :=
    ((h.regular.measurable.comp (measurable_const.sub measurable_snd)).mul
      (hK.measurable_primitive.comp
        (measurable_fst.prodMk (measurable_snd.add h.measurable)))).neg
  have hw := hK.integrable_window 4
  rw [Measure.volume_eq_prod] at hw
  have hmass := hw.abs.integral_prod_left
  have hQ := h.profile.nonneg
  have hi : Integrable (fun z : Point => Q * ∫ u, |window K 4 (z.1,u)|) strip :=
    (hmass.const_mul Q).comp_fst _
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw.prod_right_ae] with z hz
  rw [graphDensity,Real.norm_eq_abs,abs_neg,abs_mul]
  by_cases he : y-z.2 ∈ E
  · exact mul_le_mul (h.bound _) (primitive_le_window (by norm_num) (h.slab he) hz)
      (abs_nonneg _) hQ
  · rw [h.support _ he,abs_zero,zero_mul]
    exact mul_nonneg hQ (integral_nonneg fun _ => abs_nonneg _)

theorem Height.restrict (h : Height E p Q x.2 (displacement ω f x)) (hK : StripKernel K) :
    graphPotential K ω p f x =
      ∫ z, graphDensity K p x.2 (displacement ω f x) z ∂strip := by
  have hs (z : Point) (hz : graphDensity K p x.2 (displacement ω f x) z ≠ 0) :
      x.2-z.2 ∈ E := by
    by_contra hn
    exact hz (by simp [graphDensity, h.support _ hn])
  rw [graphPotential,GraphKernel.physical_coordinates (h.integrable hK) hs h.width,← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [← integral_neg]
  have hzero (t : ℝ) (ht : t ∉ E) :
      -(p t * primitive K r (separation ω f x (r,t))) = 0 := by simp [h.support t ht]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have he : separation ω f x (r,t) = (x.2-t) + displacement ω f x (r,x.2-t) := by
    simp [separation,displacement]
    ring
  simp only [he,graphDensity,sub_sub_cancel]

theorem primitive_sub {r v : ℝ} (hK : Integrable (fun u => window K 4 (r,u)))
    (hG : Integrable (fun u => window G 4 (r,u))) (hv : |v| ≤ 4) :
    primitive (K-G) r v = primitive K r v - primitive G r v := by
  rw [← primitive_window (K := K-G) (r := r) (by norm_num : (0:ℝ) ≤ 4) hv,
    ← primitive_window (K := K) (r := r) (by norm_num : (0:ℝ) ≤ 4) hv,
    ← primitive_window (K := G) (r := r) (by norm_num : (0:ℝ) ≤ 4) hv,
    primitive,primitive,primitive,← intervalIntegral.integral_sub
      hK.intervalIntegrable hG.intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro u _
  by_cases hu : u ∈ Icc (-4:ℝ) 4 <;> simp [window,hu]

theorem Height.subtract (h : Height E p Q x.2 (displacement ω f x))
    (hK : StripKernel K) (hG : StripKernel G) :
    graphPotential (K-G) ω p f x = graphPotential K ω p f x - graphPotential G ω p f x := by
  rw [h.restrict (hK.sub hG),h.restrict hK,h.restrict hG,
    ← integral_sub (h.integrable hK) (h.integrable hG)]
  have h₁ := hK.integrable_window 4
  have h₂ := hG.integrable_window 4
  rw [Measure.volume_eq_prod] at h₁ h₂
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁.prod_right_ae,
    Measure.quasiMeasurePreserving_fst.ae h₂.prod_right_ae] with z h₁z h₂z
  by_cases he : x.2-z.2 ∈ E
  · unfold graphDensity
    rw [primitive_sub h₁z h₂z (h.slab he)]
    ring
  · simp [graphDensity,h.support _ he]

def term (α L δ : ℝ) (q : ℝ → ℂ) (y : ℝ) (Δ : Point → ℝ) (n : ℕ) (z : Point) : ℂ :=
  coefficient n α L δ q y z * (Δ z : ℂ) ^ (n+1)

theorem term_measurable (H : Period α L δ) (hq : Continuous q) (hΔ : Measurable Δ)
    (y : ℝ) (n : ℕ) : Measurable (term α L δ q y Δ n) := by
  have hc : Measurable (coefficient n α L δ q y) :=
    ((hq.measurable.comp (f := fun z : Point => y-z.2) (by fun_prop)).mul
      (Complex.measurable_ofReal.comp (jet_measurable H n))).neg.div_const _
  exact hc.mul ((Complex.measurable_ofReal.comp hΔ).pow_const (n+1))

theorem term_bound (H : Period α L δ) (h : Height E p Q y Δ) (n : ℕ) (z : Point) :
    ‖term α L δ (fun u => (p u : ℂ)) y Δ n z‖ ≤
      Q * errorSize α * (1/8) * (1/2)^n * GraphKernel.tail α (L/2) z.1 := by
  have hc := errorSize_nonneg H.ha H.hb
  have hd := errorRatio_pos H.pos
  have ht := tail_nonneg α L z
  have hQ := h.profile.nonneg
  by_cases he : y-z.2 ∈ E
  · have hu : errorRatio L * |Δ z| ≤ 1/2 :=
      (mul_le_mul H.ratio (h.small z he) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [term,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (coefficient_bound H _ _ _ _) (by positivity)).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    calc
      _ = |p (y-z.2)| * errorSize α * |Δ z| * (errorRatio L * |Δ z|)^n *
          GraphKernel.tail α (L/2) z.1 := by rw [pow_succ, mul_pow]; ring
      _ ≤ _ := by gcongr; exacts [h.bound _, h.small z he]
  · simp only [term,coefficient,h.support _ he,Complex.ofReal_zero,zero_mul,neg_zero,zero_div,norm_zero]
    positivity

theorem term_hasSum (H : Period α L δ) (h : Height E p Q y Δ) (z : Point) :
    HasSum (fun n => term α L δ (fun u => (p u : ℂ)) y Δ n z)
      ((graphDensity (periodError α L δ) p y Δ z -
        graphDensity (periodError α L δ) p y 0 z : ℝ) : ℂ) := by
  by_cases he : y-z.2 ∈ E
  · have hs := primitive_series H z.1 (h.vertical he) (h.small z he)
    have hv : |z.2| < 4 := (h.vertical he).trans_lt (by norm_num)
    have hsum := (Complex.ofRealCLM.hasSum hs).mul_left (-(p (y-z.2) : ℂ))
    have h₀ : ((graphDensity (periodError α L δ) p y Δ z -
        graphDensity (periodError α L δ) p y 0 z : ℝ) : ℂ) =
        -(p (y-z.2) : ℂ) * Complex.ofRealCLM (primitive (periodError α L δ) z.1 (z.2+Δ z) -
          primitive (periodError α L δ) z.1 z.2) := by
      simp only [graphDensity,Pi.zero_apply,add_zero,Complex.ofRealCLM_apply]
      push_cast
      ring
    rw [h₀]
    refine hsum.congr_fun ?_
    intro n
    simp only [term,coefficient,jet_apply _ _ _ _ hv,primitiveTerm,Complex.ofRealCLM_apply,
      Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
    ring
  · simp [term,coefficient,graphDensity,h.support _ he]

/-- Absolutely convergent expansion for the difference of the two genuine
graph potentials, with order zero subtracted. -/
theorem graph_series (H : Period α L δ) (h : Height E p Q x.2 (displacement ω f x)) :
    let a := term α L δ (fun u => (p u : ℂ)) x.2 (displacement ω f x)
    let D := graphPotential (onPeriod L (periodicKernel α δ)) ω p
    let G := graphPotential (Riesz.G α) ω p
    (∀ n, Integrable (a n) strip) ∧ Summable (fun n => ∫ z, ‖a n z‖ ∂strip) ∧
    HasSum (fun n => ∫ z, a n z ∂strip)
      (((D f x - G f x) - (D 0 x - G 0 x) : ℝ) : ℂ) := by
  intro a D G
  have hK : StripKernel (onPeriod L (periodicKernel α δ)) := (torus_kernel H.ha H.hb).scaled_strip L (δ^α) H.hd
  have hG : StripKernel (Riesz.G α) := full_kernel H.ha H.hb _
  have he := periodError_strip H.ha H.hb H.hd L
  have h₀ : Height E p Q x.2 (displacement ω 0 x) := by
    rw [GraphKernel.displacement_zero]
    exact h.zero
  have ht : Integrable (fun z : Point => GraphKernel.tail α (L/2) z.1) strip :=
    (GraphKernel.tail_mass H.ha (half_pos H.pos)).1.comp_fst _
  have hi (n : ℕ) : Integrable (a n) strip :=
    (ht.const_mul _).mono' (term_measurable H h.profile.continuous h.measurable _ n).aestronglyMeasurable
      (Eventually.of_forall (term_bound H h n))
  have hs : Summable (fun n => ∫ z, ‖a n z‖ ∂strip) := by
    have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left (Q * errorSize α * (1/8))
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) ?_
      (hg.mul_right (∫ z : Point, GraphKernel.tail α (L/2) z.1 ∂strip))
    intro n
    rw [← integral_const_mul]
    exact integral_mono (hi n).norm (ht.const_mul _) (term_bound H h n)
  refine ⟨hi,hs,?_⟩
  unfold D G
  rw [← h.subtract hK hG,← h₀.subtract hK hG]
  change HasSum _ ((graphPotential (periodError α L δ) ω p f x -
    graphPotential (periodError α L δ) ω p 0 x : ℝ) : ℂ)
  rw [h.restrict he,h₀.restrict he,GraphKernel.displacement_zero,
    ← integral_sub (h.integrable he) (h.zero.integrable he),← integral_complex_ofReal]
  have heq : (fun z => ∑' n, a n z) =ᵐ[strip] (fun z =>
      ((graphDensity (periodError α L δ) p x.2 (displacement ω f x) z -
        graphDensity (periodError α L δ) p x.2 0 z : ℝ) : ℂ)) :=
    Eventually.of_forall fun z => (term_hasSum H h z).tsum_eq
  rw [← integral_congr_ae heq]
  exact hasSum_integral_of_summable_integral_norm hi hs

end GsqgSingular.GraphLevel.ErrorMode
