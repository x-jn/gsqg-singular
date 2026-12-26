/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierEmbedding
public import GsqgSingular.HyperplaneResolvent
public import GsqgSingular.BandSmoothForced

@[expose] public section

/-!
# The pointwise inverse at every signed integer harmonic

The constants can be chosen before ω, μ, the order j and the harmonic k.
Only |k| = 1 carries the factor μ⁻². In particular no high frequency
regularity is required beyond the vertical order of the forcing.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Horizontal Horizontal.VerticalJet GraphKernel Hyperplane MeasureTheory Filter
open scoped RealInnerProductSpace
open Band (Scales density both)

def InverseBound (α ε ω μ : ℝ) (φ : ℝ → ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ k : ℤ, ∀ F f : ℝ → ℂ, Regular ε F → Regular ε f →
    Equation α ε ω μ φ j k F f → ∀ m,
      size ε m f ≤ C m * harmonicWeight μ k * size ε m F

variable {α ε ω μ R : ℝ} {φ : ℝ → ℝ}

theorem harmonic_weight_one_le (hμ : 0 < μ) (hu : μ ≤ 1) (k : ℤ) :
    1 ≤ harmonicWeight μ k := by
  unfold harmonicWeight
  split
  · exact (one_le_inv₀ (by positivity : 0 < μ^2)).mpr
      (pow_le_one₀ hμ.le hu)
  · exact le_rfl

theorem signed_harmonic {k : ℤ} (hk : k ≠ 0) :
    |(k : ℝ)| = 1 ∨ 2 ≤ |(k : ℝ)| := by
  have ht : |k| = 1 ∨ 2 ≤ |k| := by
    have hp : 0 < |k| := abs_pos.mpr hk
    omega
  rcases ht with ht|ht
  · left; exact_mod_cast ht
  · right; exact_mod_cast ht

theorem force_bound {κ ζ P A B D W X : ℝ}
    (hk : κ ≠ 0) (hz : 0 ≤ ζ) (hD : 0 ≤ D) (hW : 1 ≤ W) (hX : 0 ≤ X)
    (hP : P ≤ A * W * (B * X)) :
    D * (P + |κ| * X / (ζ + |κ|)) ≤ D * (A*B + 1) * W * X := by
  have hl : |κ| * X / (ζ + |κ|) ≤ X := by
    rw [div_le_iff₀ (add_pos_of_nonneg_of_pos hz (abs_pos.mpr hk))]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hz) hX).trans_eq
      (mul_comm _ _)
  have hs := add_le_add hP (hl.trans (le_mul_of_one_le_left hX hW))
  exact (mul_le_mul_of_nonneg_left hs hD).trans_eq (by ring)

theorem scaled_bound (H : Region α ε ω φ) {F : ℝ → ℂ} (hF : Regular ε F)
    (κ : ℝ) (m : ℕ) :
    Band.JetBound ε (fun z => Complex.I * (κ:ℂ) * F z) m (|κ| * size ε m F) := by
  have h := bound_of_size H.small H.upper (hF.smul (Complex.I * (κ:ℂ))) m
  rw [size_smul H.small H.upper hF,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs] at h
  exact h

theorem region_of_scales (s : Scales (α-1) R ε) (h : Band.Bump ε φ) (hω : 0 ≤ ω) :
    Region α ε ω φ :=
  ⟨by linarith [s.exponent.1],by linarith [s.exponent.2],s.pos,s.thin,hω,h⟩

variable [IsProbabilityMeasure (density φ)]

theorem harmonic_inverse (s : Scales (α-1) R ε) (h : Band.Bump ε φ) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ {ω μ : ℝ} {x y : Band.Space (density φ)},
      Tuned (density φ) (α-1) R μ ω → ⟪Band.e (density φ),x⟫ = 1 →
      Band.Mode (density φ) (α-1) ω 0 μ x y →
      Resolves α ε ω μ φ ∧ InverseBound α ε ω μ φ C := by
  have hfin : IsFiniteMeasure (both (density φ)) := by unfold both; infer_instance
  obtain ⟨A,hA,hL⟩ := graph_harmonic s h.profile
  choose D hD hS using fun m => Band.forced_regular s h m
  let B := measureFactor (both (density φ))
  have hB : 0 ≤ B := measureFactor_nonneg _
  let C (m : ℕ) := D m * (A*B+1)
  have hC (m : ℕ) : 0 < C m :=
    mul_pos (hD m) (add_pos_of_nonneg_of_pos (mul_nonneg hA.le hB) zero_lt_one)
  refine ⟨C,hC,?_⟩
  intro ω μ x y ht hx hm
  have hω := ht.pos s h.profile
  have hμ := ht.small.1
  have H := region_of_scales s h hω.le
  have hW := harmonic_weight_one_le hμ ht.small.2
  have hu (j : ℕ) (hj : 2 ≤ j) (k : ℤ) (F : ℝ → ℂ) (hF : Regular ε F) :
      ∃ f, Regular ε f ∧ Equation α ε ω μ φ j k F f ∧
        (∀ g, Regular ε g → Equation α ε ω μ φ j k F g → g = f) ∧
        ∀ m, size ε m f ≤ C m * harmonicWeight μ k * size ε m F := by
    by_cases hk : k = 0
    · subst k
      refine ⟨0,Regular.zero _,Equation.mean α ε ω μ φ j _,
        fun _ hg he => he.mean_unique hω hμ (by omega) hg,fun m => ?_⟩
      rw [size_zero H.small H.upper]
      exact mul_nonneg (mul_nonneg (hC _).le (zero_le_one.trans (hW _)))
        (hF.size_nonneg H.small H.upper)
    have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
    have hk' := signed_harmonic hk
    let ν := both (density φ)
    let w : FullGraph (density φ) := (hF.memLp ν).toLp F
    obtain ⟨u,he,hb,_⟩ := hL ht hx hm hj' hk' w
    let κ := ω*(k:ℝ)
    let ζ := j*(ω*μ)
    have hκ : κ ≠ 0 := mul_ne_zero hω.ne' (by exact_mod_cast hk)
    have hζ : 0 ≤ ζ := mul_nonneg (Nat.cast_nonneg _) (mul_pos hω hμ).le
    let G := fun t => Complex.I * (κ:ℂ) * F t
    have hG : Regular ε G := hF.smul _
    have he' : ResolventEquation (density φ) (α-1) κ ζ G u := by
      apply ResolventEquation.congr he _ .rfl
      filter_upwards [(hF.memLp ν).coeFn_toLp] with z hz
      change _ = Complex.I * (κ:ℂ) * ((hF.memLp ν).toLp F) z
      rw [hz]
    have hU (m : ℕ) : ∃ v : Jet (domain ε) m,
        value 0 v =ᵐ[ν] u ∧ ‖v‖ ≤ C m * harmonicWeight μ k * size ε m F := by
      obtain ⟨v,hv,hb'⟩ := hS m κ ζ hκ hζ u G _ (scaled_bound H hF κ m) he'
      refine ⟨v,hv,hb'.trans (force_bound hκ hζ (hD m).le (hW k)
        (hF.size_nonneg H.small H.upper) ?_)⟩
      exact hb.trans (mul_le_mul_of_nonneg_left (hF.lp_bound H.small H.upper m ν)
        (mul_nonneg hA.le (zero_le_one.trans (hW _))))
    obtain ⟨f,hf,hfu,hb'⟩ := H.simultaneous hU
    have hef : ResolventEquation (density φ) (α-1) κ ζ G f := he'.congr .rfl hfu
    refine ⟨f,hf,(H.equation_iff hF hf).mpr hef,?_,hb'⟩
    intro g hg heg
    exact H.regular_eq hg hf (graph_resolvent_unique s h.profile ht hx hm hj' hk'
      (hG.memLp ν) (hg.memLp ν) (hf.memLp ν) ((H.equation_iff hF hg).mp heg) hef)
  constructor
  · intro j hj k F hF
    obtain ⟨f,hf,he,huniq,_⟩ := hu j hj k F hF
    exact ⟨f,⟨hf,he⟩,fun g hg => huniq g hg.1 hg.2⟩
  · intro j hj k F f hF hf he
    obtain ⟨g,_,_,huniq,hb⟩ := hu j hj k F hF
    rw [huniq f hf he]
    exact hb

end GsqgSingular.Carrier
