/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldFlux
public import GsqgSingular.PreparedOldLateFamily

@[expose] public section

/-!
# The old graph term and the original velocity

On the physical chart, compare the actual analytic substitution with
the integral of the horizontal velocity between the two level sets.
The estimate is relative to the pointwise graph separation. It holds
without monotonicity of either graph in the horizontal variable.
-/


noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

open Real Set Filter
open scoped ENNReal Topology ContDiff
namespace GsqgSingular.PreparedOld.Late
open Horizontal Horizontal.VerticalJet
open StripTimes (q q_pos epsilon nextScale)
open PacketBudget (boxSize cap)
open PeriodicYoung (target)
open YoungStrip.Late (Family price)

variable {α C₀ C H ε l lo A : ℝ} {m : ℕ}
open Causal.Exterior
open LateGraph (Moving)
open YoungStrip.Late (plain)
open PacketBudget (mass cells_pos)
variable {P : Moving} {u v : Graph P ε C H l m}

theorem displacement_le (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32)
    (hr : Capped.Hermitian u) (t : P.Time) (x : ℝ) (y : domain ε) :
    |Capped.field u t (x,y)| ≤ 1/32 := by
  have he := YoungStrip.eval_le x t y (plain P.W ε C H l m u)
  unfold plain at he
  rw [YoungStrip.Late.normalize_eval,YoungStrip.Late.eval_field hr,
    Complex.norm_real,Real.norm_eq_abs,show (YoungStrip.Late.uniform P.W).w t = 1 from rfl,
    one_mul] at he
  exact he.trans hu

/-- The whole segment used to compare two substitutions stays in the
region where the physical vertical window equals one. -/
theorem in_core_band (hε : ε ≤ 1/10)
    (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32) (hv : ‖plain P.W ε C H l m v‖ ≤ 1/32)
    (hr : Capped.Hermitian u) (hs : Capped.Hermitian v)
    (t : P.Time) (x : ℝ) (y : domain ε) {r : ℝ}
    (hz : r ∈ uIcc (y.val + Capped.field u t (x,y)) (y.val + Capped.field v t (x,y))) :
    7/10 ≤ |r| ∧ |r| ≤ 13/10 := by
  have hm {a : ℝ} (ha : |a| ≤ 1/32) :
      y.val + a ∈ Icc (y.val - 1/32) (y.val + 1/32) := by
    obtain ⟨ha,hb⟩ := abs_le.mp ha
    constructor <;> linarith only [ha,hb]
  obtain ⟨hlo,hhi⟩ := uIcc_subset_Icc (hm (displacement_le hu hr t x y))
    (hm (displacement_le hv hs t x y)) hz
  rcases y.property with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [abs_of_neg (show r < 0 by linarith only [hhi,h₂,hε])]
    constructor <;> linarith only [hlo,hhi,h₁,h₂,hε]
  · rw [abs_of_pos (show 0 < r by linarith only [hlo,h₁,hε])]
    constructor <;> linarith only [hlo,hhi,h₁,h₂,hε]

theorem in_chart (hε : ε ≤ 1/10) (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32)
    (hr : Capped.Hermitian u) (t : P.Time) (x : ℝ) (y : domain ε) :
    |y.val + Capped.field u t (x,y)| ≤ 2 :=
  (in_core_band hε hu hu hr hr t x y left_mem_uIcc).2.trans (by norm_num)

theorem localized_graph (hε : ε ≤ 1/10) (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32)
    (hr : Capped.Hermitian u) (t : P.Time) (x : ℝ) (y : domain ε)
    (L : ℝ) (R : Input α C₀ l) :
    localized C H L R (x/L,y.val + Capped.field u t (x,y)) =
      speed C H L R (x/L,y.val + Capped.field u t (x,y)) := by
  obtain ⟨ha,hb⟩ := in_core_band hε hu hu hr hr t x y left_mem_uIcc
  exact localized_core C H L R _ ha hb

/-- This identity uses the prepared velocity itself. It holds at every
horizontal coordinate of the periodic extension. -/
theorem Represents.flux {R : P.Time → Input α C₀ l} {L U : P.Time → ℝ}
    {g : Graph P ε C H l m → Graph P ε C H l m}
    (h : Represents P ε C H l m R L U g)
    (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32) (hv : ‖plain P.W ε C H l m v‖ ≤ 1/32)
    (hr : Capped.Hermitian u) (hs : Capped.Hermitian v)
    (hΞ : 0 < cutoff α C C₀ l) (t : P.Time) (ht : 0 < L t) (x : ℝ) (y : domain ε) :
    Form.atPoint P ε C H l m x t y (g u - g v) =
      ((U t * PreparedOld.flux (speed C H (L t) (R t)) (x/L t)
        (y.val + Capped.field u t (x,y)) (y.val + Capped.field v t (x,y)) : ℝ) : ℂ) := by
  have hS : ContDiff ℝ ∞ (stream C H (L t) (R t)) :=
    plane_smooth hΞ (div_pos ht (cells_pos H l)) _ _
  rw [h.difference hu hv hr hs,speed,flux_stream hS]

theorem Represents.localized_flux {R : P.Time → Input α C₀ l} {L U : P.Time → ℝ}
    {g : Graph P ε C H l m → Graph P ε C H l m}
    (h : Represents P ε C H l m R L U g) (hε : ε ≤ 1/10)
    (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32) (hv : ‖plain P.W ε C H l m v‖ ≤ 1/32)
    (hr : Capped.Hermitian u) (hs : Capped.Hermitian v)
    (hΞ : 0 < cutoff α C C₀ l) (t : P.Time) (ht : 0 < L t) (x : ℝ) (y : domain ε) :
    Form.atPoint P ε C H l m x t y (g u - g v) =
      ((U t * PreparedOld.flux (localized C H (L t) (R t)) (x/L t)
        (y.val + Capped.field u t (x,y)) (y.val + Capped.field v t (x,y)) : ℝ) : ℂ) := by
  rw [h.flux hu hv hr hs hΞ t ht]
  refine congrArg (fun z : ℝ => ((U t * z : ℝ) : ℂ)) ?_
  unfold PreparedOld.flux
  refine intervalIntegral.integral_congr ?_
  intro s hz
  obtain ⟨ha,hb⟩ := in_core_band hε hv hu hs hr t x y hz
  change -(speed C H (L t) (R t) (x/L t,s)).1 =
    -(localized C H (L t) (R t) (x/L t,s)).1
  rw [localized_core C H (L t) (R t) (x/L t,s) ha hb]

theorem graph_flux (ha : 1 < α) (hu' : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ l : ℝ in atTop, ∀ {P : Moving} {ε : ℝ} {m : ℕ}
      {R : P.Time → Input α C₀ l} {L U : P.Time → ℝ}
      {g : Graph P ε C H l m → Graph P ε C H l m},
      Represents P ε C H l m R L U g → ε ≤ 1/10 →
      ∀ u v, ‖plain P.W ε C H l m u‖ ≤ 1/32 → ‖plain P.W ε C H l m v‖ ≤ 1/32 →
      Capped.Hermitian u → Capped.Hermitian v →
      ∀ t : P.Time, 0 < L t → L t ≤ exp ((2*H+1)*l) →
      ∀ F : Point → Point, EqOn (coord (R t) []) F (box (boxSize α l)) →
      ∀ x : ℝ, |x / L t| ≤ boxSize α l → ∀ y : domain ε,
      ‖Form.atPoint P ε C H l m x t y (g u - g v) -
        ((U t * flux F (x/L t) (y.val + Capped.field u t (x,y))
          (y.val + Capped.field v t (x,y)) : ℝ) : ℂ)‖ ≤
        |U t| * exp (-100000*mass C l) *
          |Capped.field u t (x,y) - Capped.field v t (x,y)| := by
  filter_upwards [field_flux ha hu' hH hC hC₀]
    with l hl P ε m R L U g hg hε u v hu hv hr hs t ht hmax F hf x hx y
  have he := hl (R t) (L t) ht hmax F hf (x/L t) _ _ hx
    (in_chart hε hu hr t x y) (in_chart hε hv hs t x y)
  rw [add_sub_add_left_eq_sub] at he
  rw [hg.difference hu hv hr hs,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

end GsqgSingular.PreparedOld.Late
