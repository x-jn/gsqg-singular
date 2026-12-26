/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalField

@[expose] public section

/-!
# Physical comparison of the principal harmonic through the full jet order

At a fixed time we freeze the difference with the reference mode.
A two-point horizontal spectrum then costs only an order-dependent
constant, even when the lattice spacing tends to zero.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
namespace GsqgSingular.LateProfile.Lattice

open Set Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open Carrier.Principal GraphLevel.ErrorMode.Time
open GraphLevel.Estimates (Bounded)
open scoped ENNReal

variable {e K a H : ℝ} {m i : ℕ} {G : Grid} {P : Moving}
    {u : Jet (domain e) m} {U : C(P.Time, Jet (domain e) m)} {f : ℝ → ℂ}

def harmonicPrice (m : ℕ) (H : ℝ) := 2^m * (2 * 2^m) * (max 1 H)^m

theorem harmonicPrice_pos (m : ℕ) (H : ℝ) : 0 < harmonicPrice m H := by
  have hh : 0 < max 1 H := zero_lt_one.trans_le (le_max_left _ _)
  unfold harmonicPrice
  positivity

theorem harmonic_error (h : InTime P i u U) (he : 0 < e) (he' : e ≤ 1/10)
    (G : Grid) (K : ℝ) (hu : ∀ y ∈ domain e, value 0 u y = - f y) (hl : |a| ≤ H)
    (t : P.Time) (ht : (t:ℝ) ∈ P.J) :
    Bounded (GraphLevel.Estimates.domain e) m
      (harmonicPrice m H * P.Q ^ (-(1/4):ℝ) * P.r t)
      ((fun z : Point => field (ell G (ENNReal.ofReal K) P.W he he' U) t (a*z.1,z.2)) -
        fun z : Point => P.r t * GraphKernel.firstWave f (a*z.1,z.2)) := by
  let F := fun z : Point => field (ell G (ENNReal.ofReal K) P.W he he' U) t z -
    P.r t * GraphKernel.firstWave f z
  let M := P.Q ^ (-(1/4):ℝ) * P.r t
  let d := U t - reference P u t
  have hd : ‖d‖ ≤ M := h.2 t ht
  have hM := (norm_nonneg _).trans hd
  let W := LateIteration.uniform (J 0)
  let V : C(J 0, Jet (domain e) m) := ContinuousMap.const _ d
  let A := ell G 0 W he he' V
  have hA : Realizes A base F := by
    intro z hz
    refine (ell_realizes he he' G 0 W V base z hz).trans ?_
    change 2 * (GraphKernel.phase z.1 * value 0 (U t - reference P u t) z.2).re = _
    unfold F
    rw [ell_field he he' G _ _ _ _ _ hz,Horizontal.value_sub,Pi.sub_apply,
      mul_sub,Complex.sub_re,mul_sub,reference_field P hu t z hz]
  have ha : ‖A‖ ≤ 2 * 2^m * M := by
    have hh := ell_bound he he' G 0 W V (R := 0) (fun _ => rfl) (fun _ => le_rfl)
      hM (fun _ => (show ‖d‖ ≤ M * 1 from hd.trans_eq (mul_one _).symm))
    rwa [Real.exp_zero,mul_one] at hh
  have hF : Bounded (GraphLevel.Estimates.domain e) m (2^m * (2 * 2^m) * M) F := by
    apply (hA.bound he he' rfl).enlarge
    change 2^m * 1 * ‖A‖ ≤ _
    rw [mul_one,mul_assoc (2^m:ℝ) (2 * 2^m)]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have hb := stretch_bound he (le_max_left 1 H) (hl.trans (le_max_right 1 H))
    (by positivity : 0 ≤ 2^m * (2 * 2^m) * M) hF
  rw [show 2^m * (2 * 2^m) * M * (max 1 H)^m =
      harmonicPrice m H * P.Q ^ (-(1/4):ℝ) * P.r t by
    unfold M harmonicPrice
    ring] at hb
  exact hb

end GsqgSingular.LateProfile.Lattice
