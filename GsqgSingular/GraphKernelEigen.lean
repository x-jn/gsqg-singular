/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelBand
public import GsqgSingular.GraphKernelWave
public import GsqgSingular.Horizontal.GraphContinuous

@[expose] public section

/-!
# The true first harmonic of the graph potential

A smooth growing mode for the positive frequency gives two jets at
frequencies ±1. Their Fourier integral is the signed real displacement
in (nl:wave) and their derivative multiplier is κa times that graph.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ComplexConjugate ContDiff
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet Horizontal.StarProduct

variable {α κ a ε r : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {m : ℕ}
  {v w : Jet (domain ε) m}

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_mul, mul_neg]

theorem firstWave_eq (f : ℝ → ℂ) (x y : ℝ) :
    (firstWave f (x,y):ℂ) = -(phase x * f y + phase (-x) * conj (f y)) := by
  rw [phase_neg, ← map_mul, Complex.add_conj]
  simp [firstWave]

theorem firstWave_odd (x y : ℝ) (hs : f (-y) = -conj (f y)) :
    firstWave f (-x,-y) = -firstWave f (x,y) := by
  simp only [firstWave, phase_neg, hs, mul_neg, ← map_mul, Complex.neg_re, Complex.conj_re]

theorem firstWave_bound (f : ℝ → ℂ) (x y : ℝ) : |firstWave f (x,y)| ≤ 2 * ‖f y‖ := by
  rw [firstWave, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq
    (by rw [norm_mul,norm_phase,one_mul])) (by norm_num)

theorem firstWave_lipschitz (f : ℝ → ℂ) (x y t : ℝ) :
    |firstWave f (x,y) - firstWave f (x,t)| ≤ 2 * ‖f y - f t‖ := by
  simpa only [firstWave, mul_sub, Complex.sub_re] using
    firstWave_bound (fun y => f y - f t) x y

theorem firstWave_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (firstWave f) := by
  have hu : ContDiff ℝ ∞ (fun z : Point => (z.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hh : ContDiff ℝ ∞ (fun z : Point => phase z.1 * f z.2) :=
    (hu.mul (contDiff_const (c := Complex.I))).cexp.mul (hf.comp contDiff_snd)
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp hh)

theorem firstWave_measurable (hf : Measurable f) : Measurable (firstWave f) := by
  unfold firstWave phase
  fun_prop

theorem signed_ae_domain (h : Band.Bump ε φ) (hε : ε ≤ 1/10) :
    ∀ᵐ t ∂Band.both (Band.density φ), t ∈ domain ε := by
  apply (h.graph_ae hε).mpr
  refine Eventually.of_forall fun t ht => ?_
  have he := abs_lt.mp ((h.even_active hε t).mp ht)
  rcases le_total t 0 with ht'|ht'
  · rw [abs_of_nonpos ht'] at he
    exact Or.inl ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg ht'] at he
    exact Or.inr ⟨by linarith, by linarith⟩

theorem generator_neg_conj (α : ℝ) (φ : ℝ → ℝ) (κ : ℝ) (g : ℝ → ℂ) (y : ℝ) :
    generator α φ (-κ) (fun t => conj (g t)) y = conj (generator α φ κ g y) := by
  simp only [generator, frozen, blockIntegral, blockDensity, abs_neg, ← integral_conj,
    map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg,
    mul_neg, neg_mul]

theorem generator_smul (α : ℝ) (φ : ℝ → ℝ) (κ : ℝ) (c : ℂ) (g : ℝ → ℂ) (y : ℝ) :
    generator α φ κ (c • g) y = c * generator α φ κ g y := by
  have he : blockDensity α κ y (fun t => (GraphLevel.signedDensity φ t:ℂ) * (c • g) t) =
      fun t => c * blockDensity α κ y (fun t => (GraphLevel.signedDensity φ t:ℂ) * g t) t := by
    funext t
    simp only [blockDensity, Pi.smul_apply, smul_eq_mul]
    ring
  rw [generator, frozen, blockIntegral, he, integral_const_mul, generator, frozen, blockIntegral,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Both frequencies in the normalization of (nl:wave). -/
def HarmonicPair (α ε : ℝ) (φ : ℝ → ℝ) (κ a : ℝ) (f : ℝ → ℂ)
    (v w : Jet (domain ε) m) : Prop :=
  EqOn (value 0 v) f (domain ε) ∧ value 0 w = (fun t => conj (value 0 v t)) ∧
    ∀ y ∈ domain ε, generator α φ κ (value 0 v) y = ((κ*a:ℝ):ℂ) * value 0 v y ∧
      generator α φ (-κ) (value 0 w) y = ((κ*a:ℝ):ℂ) * value 0 w y

theorem jet_representative (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hf : ContDiffOn ℝ m f (domain ε)) :
    ∃ v : Jet (domain ε) m, EqOn (value 0 v) f (domain ε) := by
  obtain ⟨v,hv,_⟩ := (domain_iff_unique_jet m h₀ hε f).mp hf
  refine ⟨v, fun t ht => ?_⟩
  rw [value, Compactness.rep_of_mem _ ht, component_eq _ _ (Nat.zero_le _)]
  exact hv ⟨t,ht⟩

theorem harmonic_pair (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hκ : 0 ≤ κ) (hm : 0 < m)
    (he : Band.GraphMode (Band.density φ) (α-1) κ 0 a f)
    (hf : ContDiffOn ℝ m f (domain ε)) :
    ∃ v w : Jet (domain ε) m, v ≠ 0 ∧ HarmonicPair α ε φ κ a f v w := by
  obtain ⟨v,hv⟩ := jet_representative h₀ hε hf
  have hc : ContDiffOn ℝ m (fun t => conj (f t)) (domain ε) :=
    Complex.conjCLE.contDiff.comp_contDiffOn hf
  obtain ⟨w,hw⟩ := jet_representative h₀ hε hc
  have hw' : value 0 w = fun t => conj (value 0 v t) := by
    funext t
    by_cases ht : t ∈ domain ε
    · rw [hw ht,hv ht]
    · simp [value,Compactness.rep,ht]
  have ht : f =ᵐ[Band.both (Band.density φ)] value 0 v := by
    filter_upwards [signed_ae_domain h hε] with y hy using (hv hy).symm
  obtain ⟨hne,Q,hq,hgen⟩ := graphMode_jet_of_rep ha hb h h₀ hε hκ hm he v ht
  refine ⟨v,w,hne,hv,hw',fun y hy => ?_⟩
  have h₁ := (single_generator ha hb h h₀ hε hm hq κ v hy).symm
  rw [hgen,value_smul,Pi.smul_apply,smul_eq_mul] at h₁
  refine ⟨h₁,?_⟩
  rw [hw', generator_neg_conj,h₁,map_mul,Complex.conj_ofReal]

end GsqgSingular.GraphKernel
