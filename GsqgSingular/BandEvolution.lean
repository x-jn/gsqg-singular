/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandProfile
public import GsqgSingular.BandMode
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Growth of the linearized frozen strip

In real quadratures P and Q, corresponding to the complex Fourier
components P and iQ, the equations are P' = k K Q and Q' = -k D P.
Time differentiation is taken in the norm of the weighted L² space.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace ContDiff
namespace GsqgSingular.Band

variable {ν : Measure ℝ} {q R ε k B a : ℝ} {x y : Space ν}

def Frozen (ν : Measure ℝ) (q k B : ℝ) (P Q : ℝ → Space ν) : Prop :=
  ∀ t : ℝ, ∃ u v : Space ν, HasDerivAt P u t ∧ HasDerivAt Q v t ∧
    (∀ z, ⟪u,z⟫_ℝ = k * weak ν q k B 0 (Q t) z) ∧
    (∀ z, ⟪v,z⟫_ℝ = -k * weak ν q k B 2 (P t) z)

def exponential (k a : ℝ) (x : Space ν) (t : ℝ) := exp (k*a*t) • x

theorem exponential_deriv (k a : ℝ) (x : Space ν) (t : ℝ) :
    HasDerivAt (exponential k a x) ((exp (k*a*t) * (k*a)) • x) t := by
  unfold exponential
  simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (k*a)).exp.smul_const x)

theorem exponential_norm (k a : ℝ) (x : Space ν) (t : ℝ) :
    ‖exponential k a x t‖ = exp (k*a*t) * ‖x‖ := by
  rw [exponential, norm_smul, norm_of_nonneg (exp_pos _).le]

theorem exponential_unbounded (hk : 0 < k) (ha : 0 < a) (hx : x ≠ 0) :
    Tendsto (fun t => ‖exponential k a x t‖) atTop atTop := by
  simp_rw [exponential_norm]
  exact (tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (mul_pos hk ha))).atTop_mul_const (norm_pos_iff.mpr hx)

theorem Mode.evolves [IsProbabilityMeasure ν] (hm : Mode ν q k B a x y)
    (s : Scales q R ε) (p : Profile ε ν) :
    Frozen ν q k B (exponential k a x) (exponential k a y) := by
  obtain ⟨A,hs,hA⟩ := form_bilinear s p k B 2
  obtain ⟨K₀,hs',hK⟩ := form_bilinear s p k B 0
  intro t
  refine ⟨_,_,exponential_deriv k a x t, exponential_deriv k a y t, fun z => ?_, fun z => ?_⟩
  · rw [real_inner_smul_left, exponential, weak_eq hs' hK, Hilbert.smul_left,
      ← weak_eq hs' hK, hm.1]
    ring
  · rw [real_inner_smul_left, exponential, weak_eq hs hA, Hilbert.smul_left,
      ← weak_eq hs hA, hm.2]
    ring

/-- Nonempty frozen instability bands for actual smooth strips and
for every α in the open singular interval. -/
theorem smooth_frozen_growth {α : ℝ} (hα : α ∈ Ioo (1:ℝ) 2) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ), Scales (α-1) R ε ∧ Bump ε φ ∧
      IsProbabilityMeasure (density φ) ∧ Profile ε (density φ) ∧
      ContDiff ℝ ∞ (b φ) ∧ HasCompactSupport (b φ) ∧ Function.Even (b φ) ∧
      (∀ z : ℝ, |z| ≤ 1 - ε → b φ z = 1) ∧
      0 < Bstar (density φ) (α-1) ∧
      ∀ B ∈ Ico 0 (Bstar (density φ) (α-1)),
        0 < kc (density φ) (α-1) B ∧
        ∀ k ∈ Ioo 0 (kc (density φ) (α-1) B),
          ∃ (a : ℝ) (x y : Space (density φ)), 0 < a ∧ x ≠ 0 ∧
            Frozen (density φ) (α-1) k B (exponential k a x) (exponential k a y) ∧
            Tendsto (fun t => ‖exponential k a x t‖) atTop atTop := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  obtain ⟨R,ε,hε,hs⟩ := scales_exist hq
  obtain ⟨φ,hφ⟩ := bump_exists hε
  have s := hs ε hε le_rfl
  have hp := hφ.probability
  have p := hφ.profile
  refine ⟨R,ε,φ,s,hφ,hp,p,hφ.b_smooth,hφ.b_compact s.thin,b_even φ,
    fun _ => hφ.plateau s.thin,Bstar_pos s p,fun B hB => ⟨kc_pos s p hB.1 hB.2,?_⟩⟩
  intro k hk
  obtain ⟨a,x,y,ha,hx,hm⟩ := (mode_exists_iff s p hk.1 hB.1).mpr hk.2
  exact ⟨a,x,y,ha,hx,hm.evolves s p,exponential_unbounded hk.1 ha hx⟩

end GsqgSingular.Band
