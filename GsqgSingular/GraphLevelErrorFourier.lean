/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Multilinear.lean
   and Gsqg/KernelFubini.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a.
   CC BY 4.0. The smooth periodic correction has a horizontal majorant. -/
module

public import GsqgSingular.GraphLevelErrorSeries
public import GsqgSingular.GraphKernelSynthesis

@[expose] public section

/-!
# Fourier inversion of the true periodic correction

The product measures may be discrete. All vertical slots can use their
full order. No derivative of an input is needed to control the tail.
-/

noncomputable section
open MeasureTheory Set Filter Function
namespace GsqgSingular.GraphLevel.ErrorMode
open Horizontal Horizontal.VerticalJet Horizontal.StarProduct
open GraphKernel (phase phased phased_eq phase_sum norm_phase frequencies Profile Data
  value_measurable mass mass_nonneg strip tailMass Represents displacement)

variable {ι : Type*} [Fintype ι] {μ : Measure ℝ} {m : ℕ} {ε ω α L δ Q y : ℝ}
  {q : ℝ → ℂ}
variable {U : ι → ℝ → Jet (domain ε) m} {j : ι → ℕ}

def jointDensity (α L δ : ℝ) (q : ℝ → ℂ) (ω x y : ℝ)
    (j : ι → ℕ) (U : ι → ℝ → Jet (domain ε) m) (k : ι → ℝ) (z : Point) :=
  coefficient (Fintype.card ι - 1) α L δ q y z *
    ∏ i, phased ω x y (j i) (U i) (k i) z

def spectral (α L δ : ℝ) (q : ℝ → ℂ) (ω x y : ℝ)
    (j : ι → ℕ) (U : ι → ℝ → Jet (domain ε) m) (k : ι → ℝ) :=
  phase ((∑ i, k i)*x) * mode α L δ q ω k (fun i => value (j i) (U i (k i))) y

def physical (μ : Measure ℝ) (α L δ : ℝ) (q : ℝ → ℂ) (ω x y : ℝ)
    (j : ι → ℕ) (U : ι → ℝ → Jet (domain ε) m) (z : Point) :=
  coefficient (Fintype.card ι - 1) α L δ q y z *
    ∏ i, (value (j i) (synth μ (U i) x) y -
      value (j i) (synth μ (U i) (x-ω*z.1)) (y-z.2))

theorem joint_measurable (H : Period α L δ) (x y : ℝ) (j : ι → ℕ)
    (hq : Continuous q) (hu : ∀ i, Data μ ω (U i)) :
    Measurable (uncurry (jointDensity α L δ q ω x y j U)) := by
  have hc (n : ℕ) : Measurable (coefficient n α L δ q y) :=
    ((hq.measurable.comp (f := fun z : Point => y-z.2) (by fun_prop)).mul
      (Complex.measurable_ofReal.comp (jet_measurable H n))).neg.div_const _
  apply ((hc _).comp measurable_snd).mul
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

theorem joint_eq (α L δ : ℝ) (q : ℝ → ℂ) (ω x y : ℝ)
    (j : ι → ℕ) (U : ι → ℝ → Jet (domain ε) m) (k : ι → ℝ) (z : Point) :
    jointDensity α L δ q ω x y j U k z = phase ((∑ i, k i)*x) *
      density α L δ q ω k (fun i => value (j i) (U i (k i))) y z := by
  simp only [jointDensity, density, phased_eq, Finset.prod_mul_distrib, phase_sum]
  ring

theorem integral_spectral (α L δ : ℝ) (q : ℝ → ℂ) (ω x y : ℝ)
    (j : ι → ℕ) (U : ι → ℝ → Jet (domain ε) m) (k : ι → ℝ) :
    (∫ z, jointDensity α L δ q ω x y j U k z ∂strip) = spectral α L δ q ω x y j U k := by
  simp_rw [joint_eq, integral_const_mul]
  rfl

variable [SigmaFinite μ]

theorem integral_physical (α L δ : ℝ) (q : ℝ → ℂ) (x y : ℝ) (j : ι → ℕ)
    (hω : 0 ≤ ω) (hu : ∀ i, Data μ ω (U i)) (z : Point) :
    (∫ k, jointDensity α L δ q ω x y j U k z ∂frequencies ι μ) =
      physical μ α L δ q ω x y j U z := by
  unfold jointDensity physical
  rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (μ := fun _ : ι => μ) (fun i k => phased ω x y (j i) (U i) k z)]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => (hu i).phased_integral hω (j i) x y z)

theorem product_majorant (H : Period α L δ)
    (C : ℝ) {w : ι → ℝ → ℝ} (hw : ∀ i, Integrable (w i) μ) :
    let g := fun p : (ι → ℝ) × Point => (∏ i, w i (p.1 i)) * (C * GraphKernel.tail α (L/2) p.2.1)
    Integrable g ((frequencies ι μ).prod strip) ∧
    (∫ p, g p ∂(frequencies ι μ).prod strip) =
      (∏ i, ∫ k, w i k ∂μ) * (C * (6 * tailMass α (L/2))) := by
  let u := fun k : ι → ℝ => ∏ i, w i (k i)
  have hu : Integrable u (frequencies ι μ) := Integrable.fintype_prod hw
  have ht : Integrable (fun z : Point => GraphKernel.tail α (L/2) z.1) strip :=
    (GraphKernel.tail_mass H.ha (half_pos H.pos)).1.comp_fst _
  refine ⟨hu.mul_prod (ht.const_mul C), ?_⟩
  dsimp only
  rw [integral_prod_mul (μ := frequencies ι μ) (ν := strip) u (fun z => C * GraphKernel.tail α (L/2) z.1)]
  rw [integral_const_mul, GraphKernel.integral_tail H.ha (half_pos H.pos),
    show (∫ k, u k ∂frequencies ι μ) = ∏ i, ∫ k, w i k ∂μ from
      integral_fintype_prod_eq_prod (E := fun _ => ℝ) (μ := fun _ => μ) w]

def factor (α L Q : ℝ) (n : ℕ) :=
  Q * errorSize α * errorRatio L ^ (n-1) * 2^n * (6 * tailMass α (L/2))

theorem inversion (H : Period α L δ) (hq : Profile (domain ε) q Q)
    (hω : 0 ≤ ω) (hu : ∀ i, Data μ ω (U i)) (hj : ∀ i, j i ≤ m) (x y : ℝ) :
    let F := jointDensity α L δ q ω x y j U
    let S := spectral α L δ q ω x y j U
    let M := physical μ α L δ q ω x y j U
    Integrable (uncurry F) ((frequencies ι μ).prod strip) ∧
    Integrable S (frequencies ι μ) ∧ Integrable M strip ∧
    (∫ k, ‖S k‖ ∂frequencies ι μ) ≤
      (∏ l, mass μ ω (U l)) * factor α L Q (Fintype.card ι) ∧
    (∫ k, S k ∂frequencies ι μ) = ∫ z, M z ∂strip := by
  intro F S M
  let C := Q * errorSize α * errorRatio L ^ (Fintype.card ι - 1) * 2^Fintype.card ι
  let w := fun l k => A ω k (U l k)
  have hm := joint_measurable H x y j hq.continuous hu
  obtain ⟨hg,he⟩ := product_majorant H C (w := w) (fun l => (hu l).finite)
  have hbound (p : (ι → ℝ) × Point) :
      ‖uncurry F p‖ ≤ (∏ l, w l (p.1 l)) * (C * GraphKernel.tail α (L/2) p.2.1) := by
    have h : Bounded (fun i => value (j i) (U i (p.1 i))) (fun l => w l (p.1 l)) := by
      refine ⟨fun _ => value_measurable _ _,fun i t => ?_⟩
      simpa only [w,pow_zero,one_mul] using
        value_le_A hω (p.1 i) (U i (p.1 i)) (h := 0) (hj i) t
    have hh := density_bound H hq ω p.1 h y p.2
    change ‖F p.1 p.2‖ ≤ _
    rw [show F p.1 p.2 = _ from joint_eq α L δ q ω x y j U p.1 p.2,
      norm_mul, norm_phase, one_mul]
    exact hh.trans_eq (by unfold size C; ring)
  have hI : Integrable (uncurry F) ((frequencies ι μ).prod strip) :=
    hg.mono' hm.aestronglyMeasurable (Eventually.of_forall hbound)
  have hS : Integrable S (frequencies ι μ) :=
    hI.integral_prod_left.congr (Eventually.of_forall (integral_spectral _ _ _ _ _ _ _ _ _))
  have hM : Integrable M strip := hI.integral_prod_right.congr
    (Eventually.of_forall (integral_physical α L δ q x y j hω hu))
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
    simp_rw [integral_spectral, integral_physical α L δ q x y j hω hu] at hh
    exact hh

variable {p : ℝ → ℝ} {f : Field} {x : Point} {u : ℝ → Jet (domain ε) m}

/-- The contribution in degree n+1 before integration over frequencies. -/
def diagonal (α L δ : ℝ) (p : ℝ → ℝ) (ω : ℝ) (u : ℝ → Jet (domain ε) m)
    (x : Point) (n : ℕ) (k : Fin (n+1) → ℝ) :=
  spectral α L δ (fun y => (p y:ℂ)) ω x.1 x.2 (fun _ => 0) (fun _ => u) k

omit [SigmaFinite μ] in
theorem diagonal_physical (α L δ : ℝ) (hs : ∀ t ∉ domain ε, p t = 0)
    (ω : ℝ) (hx : x.2 ∈ domain ε) (hrep : Represents μ u f) (n : ℕ) :
    physical μ α L δ (fun y => (p y:ℂ)) ω x.1 x.2 (fun _ : Fin (n+1) => 0) (fun _ => u) =
      term α L δ (fun y => (p y:ℂ)) x.2 (displacement ω f x) n := by
  funext z
  by_cases hz : x.2-z.2 ∈ domain ε
  · simp only [physical, term, hrep.displacement ω hx hz, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  · simp [physical, term, coefficient, hs _ hz]

def diagonalCost (α L Q M : ℝ) := 2*M*Q*errorSize α*(6*tailMass α (L/2))
def ratio (L M : ℝ) := 2*M*errorRatio L

theorem diagonal_integral (H : Period α L δ) (h : Height (domain ε) p Q x.2 (displacement ω f x))
    (hu : Data μ ω u) (hω : 0 ≤ ω) (hx : x.2 ∈ domain ε) (hrep : Represents μ u f) (n : ℕ) :
    let S := diagonal α L δ p ω u x n
    Integrable S (frequencies (Fin (n+1)) μ) ∧
      (∫ k, ‖S k‖ ∂frequencies (Fin (n+1)) μ) ≤
        diagonalCost α L Q (mass μ ω u) * ratio L (mass μ ω u)^n ∧
      (∫ k, S k ∂frequencies (Fin (n+1)) μ) =
        ∫ z, term α L δ (fun y => (p y:ℂ)) x.2 (displacement ω f x) n z ∂strip := by
  obtain ⟨_,hi,_,hle,he⟩ := inversion (j := fun _ : Fin (n+1) => 0) (U := fun _ => u)
    H h.profile hω (fun _ => hu) (fun _ => Nat.zero_le m) x.1 x.2
  rw [diagonal_physical _ _ _ h.support _ hx hrep] at he
  refine ⟨hi, hle.trans_eq ?_, he⟩
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,factor,Nat.add_sub_cancel,
    diagonalCost,ratio]
  simp only [mul_pow,pow_succ]
  ring

/-- The full frequency series converges absolutely to the physical
periodic graph correction after subtracting its flat value. -/
theorem synthesis (H : Period α L δ)
    (hp : Continuous p) (hpb : ∀ y, |p y| ≤ Q) (hps : ∀ y ∉ domain ε, p y = 0)
    (hu : Data μ ω u) (hω : 0 ≤ ω) (hm : 0 < m) (hε : ε ≤ 1/10)
    (hx : x.2 ∈ domain ε) (hf : Measurable f) (hrep : Represents μ u f)
    (hs : mass μ ω u ≤ 1/32) :
    let S := diagonal α L δ p ω u x
    let M := fun n => ∫ k, S n k ∂frequencies (Fin (n+1)) μ
    let D := graphPotential (onPeriod L (periodicKernel α δ)) ω p
    let G := graphPotential (Riesz.G α) ω p
    let Y := (((D f x - G f x) - (D 0 x - G 0 x) : ℝ) : ℂ)
    (∀ n, Integrable (S n) (frequencies (Fin (n+1)) μ)) ∧
    Summable (fun n => ∫ k, ‖S n k‖ ∂frequencies (Fin (n+1)) μ) ∧
    HasSum M Y ∧ HasSum (fun n => M (n+1)) (Y - M 0) ∧
    ‖Y - M 0‖ ≤ diagonalCost α L Q (mass μ ω u) * ratio L (mass μ ω u) *
      (1-ratio L (mass μ ω u))⁻¹ := by
  intro S M D G Y
  have hsmall := hu.small hω hm hε hx hrep hs
  have h : Height (domain ε) p Q x.2 (displacement ω f x) :=
    ⟨hp,hpb,hps,GraphKernel.domain_width hε hx,GraphKernel.displacement_measurable _ hf _,
      fun z hz => (hsmall.bound z hz).trans (by linarith)⟩
  have hdiag := diagonal_integral H h hu hω hx hrep
  obtain ⟨_,_,hseries⟩ := graph_series H h
  have he : M = fun n => ∫ z, term α L δ (fun y => (p y:ℂ)) x.2 (displacement ω f x) n z
      ∂strip := funext fun n => (hdiag n).2.2
  rw [← he] at hseries
  have ht : HasSum (fun n => M (n+1)) (Y - M 0) := by
    simpa [Y,D,G] using (hasSum_nat_add_iff' 1).mpr hseries
  have hM := mass_nonneg μ hω u
  have hR := errorRatio_pos H.pos
  have hr : 0 ≤ ratio L (mass μ ω u) := by unfold ratio; positivity
  have hr' : ratio L (mass μ ω u) < 1 := by
    have hle := mul_le_mul (by linarith : 2*mass μ ω u ≤ 1/16) H.ratio hR.le (by norm_num)
    unfold ratio
    linarith
  have hg := hasSum_geometric_of_lt_one hr hr'
  refine ⟨fun n => (hdiag n).1, ?_, hseries, ht, ?_⟩
  · exact Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => (hdiag n).2.1) (hg.summable.mul_left _)
  · apply ht.norm_le_of_bounded (hg.mul_left _)
    intro n
    refine (norm_integral_le_integral_norm _).trans ((hdiag (n+1)).2.1.trans_eq ?_)
    rw [pow_succ]
    ring

end GsqgSingular.GraphLevel.ErrorMode
