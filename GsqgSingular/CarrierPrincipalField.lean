/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalOrder
public import GsqgSingular.CarrierRecursion
public import GsqgSingular.GraphKernelEigen
public import GsqgSingular.LateProfileSnapshot
public import GsqgSingular.LateProfileScales
public import GsqgSingular.LateIterationSpace

@[expose] public section

/-!
# The moving principal mode in the physical strip

The comparison is made on the full horizontal line at each late time.
Restricting the vertical jet to order one before the comparison gives a
constant independent of the derivative order used to construct the wave.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
namespace GsqgSingular.Carrier.Principal

open Set Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open LateProfile.Lattice GraphLevel.ErrorMode.Time
open GraphLevel.Estimates (Bounded)
open scoped ComplexConjugate ENNReal

variable {ε a M R : ℝ} {m i : ℕ} {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {P : Moving} {u : Jet (domain ε) m}
    {U : C(P.Time, Jet (domain ε) m)} {f : ℝ → ℂ}

theorem seed_value {α ω μ : ℝ} {φ : ℝ → ℝ} {p : ℕ} {Z : Coeff}
    (s : Solution α ε ω μ φ f p Z) (hu : value 0 u = Z 1 1) :
    ∀ y ∈ domain ε, value 0 u y = - f y := by
  intro y hy
  rw [hu,s.first,seed,ite_eq_left rfl,Pi.neg_apply,cut_inside hy]

variable (h₀ : 0 < ε) (hε : ε ≤ 1/10) (G : Grid)

theorem ell_realizes (K : ℝ≥0∞) (W : Weights T) (V : C(T, Jet (domain ε) m)) (t : T) :
    Realizes (ell G K W h₀ hε V) t
      (fun z => 2 * (GraphKernel.phase z.1 * value 0 (V t) z.2).re) := by
  intro z hz
  have h := eval_ell h₀ hε G K W V z.1 t ⟨z.2,hz⟩
  rw [YoungStrip.eval, ContinuousLinearMap.comp_apply, coordCLM_apply,
    ←value_inside _ hz] at h
  have hp : Capped.phase G (G.N:ℤ) z.1 = GraphKernel.phase z.1 := by
    change GraphKernel.phase (G.freq (G.N:ℤ) * z.1) = _
    rw [freq_one,one_mul]
  have hn : Capped.phase G (-(G.N:ℤ)) z.1 = conj (GraphKernel.phase z.1) := by
    rw [←GraphKernel.phase_neg]
    change GraphKernel.phase (G.freq (-(G.N:ℤ)) * z.1) = _
    rw [Grid.freq_neg,freq_one,neg_mul,one_mul]
  rw [h,hp,hn,←map_mul,Complex.add_re,Complex.conj_re,←two_mul]

theorem ell_field (K : ℝ≥0∞) (W : Weights T) (V : C(T, Jet (domain ε) m)) (t : T)
    (z : Point) (hz : z.2 ∈ domain ε) :
    field (ell G K W h₀ hε V) t z =
      2 * (GraphKernel.phase z.1 * value 0 (V t) z.2).re :=
  (realizes_of_represents ((hermitian h₀ hε G K W V).represents t) z hz).symm.trans
    (ell_realizes h₀ hε G K W V t z hz)

include h₀ hε G in
theorem single_bound {F : Field} (v : Jet (domain ε) 1) (hv : ‖v‖ ≤ M)
    (he : ∀ z : Point, z.2 ∈ domain ε →
      2 * (GraphKernel.phase z.1 * value 0 v z.2).re = F z) :
    Bounded (GraphLevel.Estimates.domain ε) 1 (8*M) F := by
  let W := LateIteration.uniform (J 0)
  let V : C(J 0, Jet (domain ε) 1) := ContinuousMap.const _ v
  let A := ell G 0 W h₀ hε V
  have hA : Realizes A base F := fun z hz =>
    (ell_realizes h₀ hε G 0 W V base z hz).trans (he z hz)
  have hM := (norm_nonneg _).trans hv
  have ha : ‖A‖ ≤ 2 * Real.exp 0 * 2^1 * M := by
    refine ell_bound h₀ hε G 0 W V (fun _ => rfl) (fun _ => le_rfl) hM ?_
    intro t
    change ‖v‖ ≤ M * 1
    rwa [mul_one]
  apply (hA.bound h₀ hε (by rfl)).enlarge
  change 2^1 * 1 * ‖A‖ ≤ _
  rw [Real.exp_zero] at ha
  linarith

theorem value_real (a : ℝ) (v : Jet (domain ε) m) (y : ℝ) :
    value 0 (a • v) y = (a:ℂ) * value 0 v y := by
  by_cases hy : y ∈ domain ε
  · rw [value_inside _ hy, value_inside _ hy, ←Complex.real_smul]
    exact map_smul ((coordCLM (domain ε) m 0 ⟨y,hy⟩).restrictScalars ℝ) _ _
  simp [value_outside _ hy]

theorem reference_field (P : Moving) (hu : ∀ y ∈ domain ε, value 0 u y = - f y)
    (t : P.Time) (z : Point) (hz : z.2 ∈ domain ε) :
    2 * (GraphKernel.phase z.1 * value 0 (reference P u t) z.2).re =
      P.r t * GraphKernel.firstWave f z := by
  rw [reference_apply, value_real,
    hu _ hz,mul_left_comm,Complex.re_ofReal_mul,mul_neg,Complex.neg_re,GraphKernel.firstWave]
  ring

theorem InTime.field_error (h : InTime P i u U)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (G : Grid) (K : ℝ)
    (hm : 1 ≤ m) (hu : ∀ y ∈ domain ε, value 0 u y = - f y) (hl : |a| ≤ R)
    (t : P.Time) (ht : (t:ℝ) ∈ P.J) :
    Bounded (GraphLevel.Estimates.domain ε) 1
      (8 * max 1 R * P.Q ^ (-(1/4):ℝ) * P.r t)
      ((fun z : Point => field (ell G (ENNReal.ofReal K) P.W h₀ hε U) t (a*z.1,z.2)) -
        fun z : Point => P.r t * GraphKernel.firstWave f (a*z.1,z.2)) := by
  let A := ell G (ENNReal.ofReal K) P.W h₀ hε U
  let F := fun z : Point => field A t z - P.r t * GraphKernel.firstWave f z
  let d := U t - reference P u t
  let M := P.Q ^ (-(1/4):ℝ) * P.r t
  have hd : ‖d‖ ≤ M := h.2 t ht
  have hc : 0+1 ≤ m := by omega
  let v := derivativeCLM (domain ε) m hc d
  have hv : ‖v‖ ≤ M := (norm_shiftLinear_le _ _ hc d).trans hd
  have hF : Bounded (GraphLevel.Estimates.domain ε) 1 (8*M) F := by
    refine single_bound h₀ hε G v hv ?_
    intro z hz
    unfold F A v d
    rw [ell_field h₀ hε G _ _ _ _ _ hz,down_value,Horizontal.value_sub,Pi.sub_apply,
      mul_sub,Complex.sub_re,mul_sub,reference_field P hu t z hz]
  have hM := (norm_nonneg _).trans hd
  have hb := LateProfile.stretch_bound h₀ (le_max_left 1 R) (hl.trans (le_max_right 1 R))
    (by positivity : 0 ≤ 8*M) hF
  rw [pow_one,show 8*M*max 1 R = 8 * max 1 R * P.Q ^ (-(1/4):ℝ) * P.r t by
    unfold M; ring] at hb
  exact hb

end GsqgSingular.Carrier.Principal
