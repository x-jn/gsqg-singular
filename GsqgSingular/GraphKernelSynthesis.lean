/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelExpansion
public import GsqgSingular.GraphKernelFourier

@[expose] public section

/-!
# Identification of the nonlinear series with the graph potential

Every homogeneous contribution is an integral over its independent
frequencies. The zeroth graph potential remains separate. In particular
the result applies unchanged for pure Lebesgue frequency measure.
-/

noncomputable section
open MeasureTheory Set Filter
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet Horizontal.StarProduct

variable {μ : Measure ℝ} {m : ℕ} {ε ω α c Q : ℝ}
  {χ p : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {f : Field} {x : Point}
  {u : ℝ → Jet (domain ε) m}

theorem domain_width (hε : ε ≤ 1/10) {y : ℝ} (hy : y ∈ domain ε) :
    ∀ t ∈ domain ε, |y-t| ≤ 3 := by
  intro t ht
  rcases hy with hy|hy <;> rcases ht with ht|ht <;>
    exact abs_le.mpr ⟨by linarith [hy.1,ht.2], by linarith [hy.2,ht.1]⟩

/-- The graph and its synthesized coefficient agree on both closed
components. No values are imposed off the two components. -/
def Represents (μ : Measure ℝ) (u : ℝ → Jet (domain ε) m) (f : Field) : Prop :=
  ∀ x : Point, x.2 ∈ domain ε → value 0 (synth μ u x.1) x.2 = (f x:ℂ)

theorem Represents.displacement (h : Represents μ u f) (ω : ℝ)
    (hx : x.2 ∈ domain ε) {z : Point} (hz : x.2-z.2 ∈ domain ε) :
    value 0 (synth μ u x.1) x.2 - value 0 (synth μ u (x.1-ω*z.1)) (x.2-z.2) =
      (GraphKernel.displacement ω f x z : ℂ) := by
  rw [h x hx, h (x.1-ω*z.1,x.2-z.2) hz]
  exact (Complex.ofReal_sub ..).symm

theorem phased_bound (u : ℝ → Jet (domain ε) m) (hω : 0 ≤ ω)
    (hm : 0 < m) (hε : ε ≤ 1/10) (hx : x.2 ∈ domain ε) {z : Point}
    (hz : x.2-z.2 ∈ domain ε) (k : ℝ) :
    ‖phased ω x.1 x.2 0 u k z‖ ≤ 2*A ω k (u k) ∧
    ‖phased ω x.1 x.2 0 u k z‖ ≤ 2*A ω k (u k)*PV.radius z := by
  rw [phased_eq, norm_mul, norm_phase, one_mul]
  refine ⟨?_, ?_⟩
  · simpa only [pow_zero, one_mul, delta] using
      delta_free_le_A (h := 0) (j := 0) hω (u k) (Nat.zero_le _) k x.2 z
  · simpa only [pow_zero, one_mul, delta] using
      delta_le_A (h := 0) (j := 0) (k := k) hε hω (u k) hm hx hz

/-- The coefficient mass controls both displacement bounds that enter
the primitive Taylor expansion. -/
theorem Data.small (hu : Data μ ω u) (hω : 0 ≤ ω)
    (hm : 0 < m) (hε : ε ≤ 1/10) (hx : x.2 ∈ domain ε)
    (hrep : Represents μ u f) (hs : mass μ ω u ≤ 1/32) :
    Small (domain ε) x.2 (2*mass μ ω u) (2*mass μ ω u) (displacement ω f x) := by
  have hp := mass_nonneg μ hω u
  have hi (z : Point) : Integrable (fun k => phased ω x.1 x.2 0 u k z) μ :=
    (hu.scalar_integrable hω _ _ _).sub (hu.scalar_integrable hω _ _ _)
  have hnorm (z : Point) (hz : x.2-z.2 ∈ domain ε) :
      |displacement ω f x z| ≤ ∫ k, ‖phased ω x.1 x.2 0 u k z‖ ∂μ := by
    have hh := norm_integral_le_integral_norm (μ := μ) (fun k => phased ω x.1 x.2 0 u k z)
    rwa [hu.phased_integral hω, hrep.displacement ω hx hz, Complex.norm_real,
      Real.norm_eq_abs] at hh
  refine ⟨by positivity, by positivity, by linarith, ?_, ?_⟩
  · intro z hz
    rw [mass, ← integral_const_mul]
    exact (hnorm z hz).trans (integral_mono (hi z).norm (hu.finite.const_mul _)
      (fun k => (phased_bound u hω hm hε hx hz k).1))
  · intro z hz
    rw [mass, ← integral_const_mul, ← integral_mul_const]
    exact (hnorm z hz).trans (integral_mono (hi z).norm ((hu.finite.const_mul _).mul_const _)
      (fun k => (phased_bound u hω hm hε hx hz k).2))

/-- The contribution in degree n+1 before integration over frequencies. -/
def diagonal (α c : ℝ) (χ p : ℝ → ℝ) (ω : ℝ) (u : ℝ → Jet (domain ε) m)
    (x : Point) (n : ℕ) (k : Fin (n+1) → ℝ) :=
  spectral α c χ (fun y => (p y:ℂ)) ω x.1 x.2 (fun _ => 0) (fun _ => u) k

theorem diagonal_physical (α c : ℝ) (χ : ℝ → ℝ) (hs : ∀ t ∉ domain ε, p t = 0)
    (ω : ℝ) (hx : x.2 ∈ domain ε) (hrep : Represents μ u f) (n : ℕ) :
    physical μ α c χ (fun y => (p y:ℂ)) ω x.1 x.2 (fun _ : Fin (n+1) => 0) (fun _ => u) =
      term α c χ (fun y => (p y:ℂ)) x.2 (displacement ω f x) n := by
  funext z
  by_cases hz : x.2-z.2 ∈ domain ε
  · simp only [physical, term, hrep.displacement ω hx hz, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  · simp [physical, term, coefficient, hs _ hz]

variable [SigmaFinite μ]

theorem diagonal_integral (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hp : Continuous p) (hpb : ∀ y, |p y| ≤ Q) (hps : ∀ y ∉ domain ε, p y = 0)
    (hu : Data μ ω u) (hω : 0 ≤ ω) (hm : 0 < m) (hε : ε ≤ 1/10)
    (hx : x.2 ∈ domain ε) (hrep : Represents μ u f) (n : ℕ) :
    let S := diagonal α c χ p ω u x n
    Integrable S (frequencies (Fin (n+1)) μ) ∧
      (∫ k, ‖S k‖ ∂frequencies (Fin (n+1)) μ) ≤
        (8*mass μ ω u)^(n+1) * (c*Q*∫ z, majorant α z ∂strip) ∧
      (∫ k, S k ∂frequencies (Fin (n+1)) μ) =
        ∫ z, term α c χ (fun y => (p y:ℂ)) x.2 (displacement ω f x) n z ∂strip := by
  have hq : Profile (domain ε) (fun y => (p y:ℂ)) Q :=
    ⟨Complex.continuous_ofReal.comp hp, by simpa using hpb, fun y hy => by simp [hps y hy]⟩
  obtain ⟨_,hi,_,hle,he⟩ := inversion (j := fun _ : Fin (n+1) => 0) (U := fun _ => u)
    ha hb hc hχ hχb hq hω hε (fun _ => hu) 0 (Nat.zero_le m) (fun _ _ => hm) hx x.1
  rw [diagonal_physical _ _ _ hps _ hx hrep] at he
  refine ⟨hi, hle.trans_eq ?_, he⟩
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  ring

/-- The physical identity (nl:exp) with absolute convergence in the
product frequency measures, including the degree-one contribution. -/
theorem synthesis (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c) (hK : Agrees K α c χ)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hp : Continuous p) (hpb : ∀ y, |p y| ≤ Q) (hps : ∀ y ∉ domain ε, p y = 0)
    (hu : Data μ ω u) (hω : 0 ≤ ω) (hm : 0 < m) (hε : ε ≤ 1/10)
    (hx : x.2 ∈ domain ε) (hf : Measurable f) (hrep : Represents μ u f)
    (hs : mass μ ω u ≤ 1/32) :
    let S := diagonal α c χ p ω u x
    let M := fun n => ∫ k, S n k ∂frequencies (Fin (n+1)) μ
    let D := GraphLevel.graphPotential K ω p
    (∀ n, Integrable (S n) (frequencies (Fin (n+1)) μ)) ∧
    Summable (fun n => ∫ k, ‖S n k‖ ∂frequencies (Fin (n+1)) μ) ∧
    HasSum M ((D f x - D 0 x : ℝ) : ℂ) ∧
    HasSum (fun n => M (n+1)) (((D f x - D 0 x : ℝ) : ℂ) - M 0) ∧
    ‖((D f x - D 0 x : ℝ) : ℂ) - M 0‖ ≤
      64*c*Q*(mass μ ω u)^2*(1-8*mass μ ω u)⁻¹ * ∫ z, majorant α z ∂strip := by
  intro S M D
  have hdiag := diagonal_integral ha hb hc hχ hχb hp hpb hps hu hω hm hε hx hrep
  have hsmall := hu.small hω hm hε hx hrep hs
  obtain ⟨_,_,hseries,hrem⟩ := graph_series ha hb hc hK hχ hχb hp hpb hps
    (domain_width hε hx) hf hsmall (by linarith)
  have he : M = fun n => ∫ z, term α c χ (fun y => (p y:ℂ)) x.2 (displacement ω f x) n z
      ∂strip := funext fun n => (hdiag n).2.2
  rw [← he] at hseries
  refine ⟨fun n => (hdiag n).1, ?_, hseries, ?_, ?_⟩
  · have hg := summable_geometric_of_lt_one
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mass_nonneg μ hω u)) (by linarith)
    exact Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => (hdiag n).2.1)
      (((summable_nat_add_iff 1).mpr hg).mul_right _)
  · simpa using (hasSum_nat_add_iff' 1).mpr hseries
  · rw [he]
    refine hrem.trans_eq ?_
    rw [show 4 * (2*mass μ ω u) = 8*mass μ ω u by ring]
    ring

end GsqgSingular.GraphKernel
