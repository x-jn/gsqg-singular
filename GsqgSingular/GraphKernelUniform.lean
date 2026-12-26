/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelJoint
public import GsqgSingular.CarrierSize
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Uniform first variation of the graph velocity

The radius of the real amplitude and the quadratic remainder constant
are chosen before the frequency and its growing mode. Only the first
vertical jet of that mode enters these constants.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet
open GraphLevel (signedDensity)

variable {α ε σ a S D R C r c : ℝ} {φ : ℝ → ℝ} {g : ℝ → ℂ} {m : ℕ}
  {v w : Jet (domain ε) m}

theorem HarmonicPair.bound (hp : HarmonicPair α ε φ σ a g v w)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hσ : 0 ≤ σ) (hS : σ ≤ S)
    (hg : Band.JetBound ε g m D) :
    A σ 1 v + A σ (-1) w ≤ 2 * ((1+S)^m * |D|) := by
  have hv : ‖v‖ ≤ |D| := by
    rw [← Carrier.size_value h₀ hε,Carrier.value_eq_cut hp.1]
    exact (Carrier.size_le_of_bound h₀ hε hg).trans (le_abs_self D)
  have hw : ‖w‖ ≤ |D| := (Carrier.jet_conj_norm h₀ hε v w hp.2.1).trans_le hv
  rw [two_mul]
  refine add_le_add ((A_le hσ 1 v).trans ?_) ((A_le hσ (-1) w).trans ?_)
  · exact mul_le_mul (pow_le_pow_left₀ (P_nonneg hσ 1)
      (by simpa only [P,abs_one,mul_one] using add_le_add_right hS 1) _)
      hv (norm_nonneg _) (pow_nonneg (by linarith) _)
  · exact mul_le_mul (pow_le_pow_left₀ (P_nonneg hσ (-1))
      (by simpa only [P,abs_neg,abs_one,mul_one] using add_le_add_right hS 1) _)
      hw (norm_nonneg _) (pow_nonneg (by linarith) _)

def firstPotential (K : ℝ → ℝ → ℝ) (σ : ℝ) (φ : ℝ → ℝ) (g : ℝ → ℂ) (r : ℝ)
    (z : Point) : ℝ :=
  GraphLevel.graphPotential K σ (signedDensity φ) (r • firstWave g) (σ*z.1,z.2)

def firstVelocity (α σ : ℝ) (φ : ℝ → ℝ) (g : ℝ → ℂ) (r : ℝ) (z : Point) : ℝ :=
  deriv (fun X => firstPotential (potential α (greenConstant α)) σ φ g r (X,z.2)) z.1

structure Variation (α ε σ a R C : ℝ) (φ : ℝ → ℝ) (g : ℝ → ℂ) : Prop where
  smooth : ∀ r : ℝ, |r| ≤ R →
    ContDiffOn ℝ ∞ (firstPotential (potential α (greenConstant α)) σ φ g r) (univ ×ˢ domain ε)
  truncated : ∀ r : ℝ, |r| ≤ R → ∀ ρ : ℝ → ℝ, Window ρ → ∀ d : ℝ, 8 ≤ d →
    ContDiffOn ℝ ∞ (firstPotential (cutoff ρ d α (greenConstant α)) σ φ g r)
      (univ ×ˢ domain ε)
  horizontal : ∀ r : ℝ, |r| ≤ R → ∀ y ∈ domain ε, ∀ X : ℝ,
    HasDerivAt (fun s => firstPotential (potential α (greenConstant α)) σ φ g r (s,y))
      (firstVelocity α σ φ g r (X,y)) X
  error : ∀ r : ℝ, |r| ≤ R → ∀ y ∈ domain ε, ∀ X : ℝ,
    |firstVelocity α σ φ g r (X,y) - σ*a*r*firstWave g (σ*X,y)| ≤ C*r^2
  tangent : ∀ y ∈ domain ε, ∀ X : ℝ,
    HasDerivAt (fun r => firstVelocity α σ φ g r (X,y)) (σ*a*firstWave g (σ*X,y)) 0

/-- Uniform over a bounded frequency interval and all normalized
eigenfunctions with a common first derivative bound. -/
theorem uniform_variation (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hS : 0 ≤ S) (D : ℝ) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ R * (1 + 2 * ((1+S)^1 * |D|)) ≤ 1/32 ∧
    ∀ σ ∈ Icc 0 S, ∀ a : ℝ, ∀ g : ℝ → ℂ,
      Band.SmoothWave ε φ (α-1) σ a g → Band.JetBound ε g 1 D →
      Variation α ε σ a R C φ g := by
  obtain ⟨Q,hq⟩ := signed_profile h
  have hQ : ∀ y, |signedDensity φ y| ≤ Q := by simpa using hq.bound
  let B := greenConstant α * Q * ∫ z, majorant α z ∂strip
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (greenConstant_pos ha hb).le hq.nonneg)
    (integral_nonneg (majorant_nonneg α))
  let N := 2 * ((1+S)^1 * |D|)
  have hN : 0 ≤ N := by unfold N; positivity
  have hw : (1/32/(1+N))*(1+N) ≤ 1/32 := (le_div_iff₀ (by positivity)).mp le_rfl
  refine ⟨1/32/(1+N),512*B*N^2 + 1,by positivity,by positivity,hw,?_⟩
  intro σ hσ a g hg hd
  have hf : ContDiff ℝ 1 g := hg.smooth.of_le (by simp)
  obtain ⟨v,w,_,hp⟩ := harmonic_pair ha hb h h₀ hε hσ.1 Nat.zero_lt_one hg.mode hf.contDiffOn
  have hm : A σ 1 v + A σ (-1) w ≤ N := hp.bound h₀ hε hσ.1 hσ.2 hd
  have hs (r : ℝ) (hr : |r| ≤ 1/32/(1+N)) : |r| * (A σ 1 v + A σ (-1) w) ≤ 1/32 :=
    (mul_le_mul_of_nonneg_left (hm.trans (le_add_of_nonneg_left zero_le_one))
      (abs_nonneg _)).trans ((le_div_iff₀ (by positivity : 0 < 1+N)).mp hr)
  have hreg (r : ℝ) (hr : |r| ≤ 1/32/(1+N)) :=
    hp.regular ha hb h h₀ hε hσ.1 hg.mode hg.smooth (hs r hr)
  refine ⟨?_,?_,?_,?_,fun _ hy X => firstWave_tangent ha hb h h₀ hε hσ.1 hg.mode hf hy X⟩
  · intro r hr
    exact potential_infty ha hb h h₀ hε (agrees_full α (greenConstant α)) measurable_const
      (by simp) fun m hm => (hreg r hr m hm).1
  · intro r hr ρ hρ d hd'
    exact potential_infty ha hb h h₀ hε (agrees_cutoff α (greenConstant α) hρ.one hd')
      (hρ.smooth.continuous.measurable.comp (measurable_id.div_const d))
      (fun _ => hρ.bound _) fun m hm => (hreg r hr m hm).2 ρ hρ d hd'
  · intro r hr y hy X
    exact (hp.error ha hb h hε hσ.1 Nat.zero_lt_one hf.continuous.measurable hQ
      (hs r hr) hy X).1.hasDerivAt
  · intro r hr y hy X
    have hn := add_nonneg (A_nonneg hσ.1 1 v) (A_nonneg hσ.1 (-1) w)
    refine (hp.error ha hb h hε hσ.1 Nat.zero_lt_one hf.continuous.measurable hQ
      (hs r hr) hy X).2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg r))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hm 2)
      (show 0 ≤ 512*B by positivity)).trans (le_add_of_nonneg_right zero_le_one)

/-- At phase zero, the full nonlinear velocity points down on the
positive strip throughout a fixed multiple of the linear growth rate. -/
theorem Variation.negative (hv : Variation α ε σ a R C φ g)
    (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hr' : r ≤ R)
    (hs : C*r ≤ c*σ*a) {y : ℝ} (hy : y ∈ Band.I ε) (hg : c ≤ (g y).re) :
    firstVelocity α σ φ g r (0,y) ≤ -(c*σ*a*r) := by
  have h₁ := (le_abs_self _).trans (hv.error r ((abs_of_nonneg hr).trans_le hr')
    y (Or.inr hy) 0)
  simp only [mul_zero,firstWave,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
    one_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hs hr
  have h₃ := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*σ*a*r by positivity)
  linarith only [h₁,h₂,h₃]

theorem firstWave_periodic (g : ℝ → ℂ) (x y : ℝ) :
    firstWave g (x+2*Real.pi,y) = firstWave g (x,y) := by
  simp only [firstWave,phase,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
    add_mul,Complex.exp_periodic _]

/-- Horizontal periodicity is inherited from the input. The kernel in
this identity is arbitrary, including the unperiodized plane kernel. -/
theorem firstPotential_periodic {T : ℝ} (hT : σ*T = 2*Real.pi)
    (K : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (g : ℝ → ℂ) (r X y : ℝ) :
    firstPotential K σ φ g r (X+T,y) = firstPotential K σ φ g r (X,y) := by
  unfold firstPotential GraphLevel.graphPotential
  apply congrArg Neg.neg
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have he : σ*X + 2*Real.pi - σ*s = σ*X - σ*s + 2*Real.pi := by ring
  simp only [GraphLevel.separation,Pi.smul_apply,mul_add,hT,he,firstWave_periodic]

theorem Variation.periodic (hv : Variation α ε σ a R C φ g)
    {T y : ℝ} (hT : σ*T = 2*Real.pi) (hr : |r| ≤ R) (hy : y ∈ domain ε) :
    Function.Periodic (fun X => firstVelocity α σ φ g r (X,y)) T := by
  intro X
  have hd := (hv.horizontal r hr y hy (X+T)).comp X ((hasDerivAt_id' X).add_const T)
  simp only [Function.comp_def,mul_one,firstPotential_periodic hT] at hd
  exact hd.deriv.symm.trans (hv.horizontal r hr y hy X).deriv

end GsqgSingular.GraphKernel
