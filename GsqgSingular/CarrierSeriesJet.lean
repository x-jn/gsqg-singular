/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierTail
public import GsqgSingular.CarrierTraceMixed

@[expose] public section

/-!
# Signed Taylor tails in the space of vertical jets

Each horizontal derivative is an absolutely summable series of jets.
Only the mass of the corresponding horizontal and vertical orders is
charged. No derivative of an extension beyond the four edges is used.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Finset Horizontal Horizontal.VerticalJet PacketBudget
open scoped ContDiff

variable {ε ρ B r : ℝ} {a j m q : ℕ} {F : Coeff}

def jetRow (V : ℕ → ℤ → Jet (domain ε) m) (r : ℝ) (j a : ℕ) (x : ℝ) :=
  ∑ k ∈ shell j,
    ((r:ℂ)^j * iteratedDeriv a (fun t : ℝ => GraphKernel.phase (k*t)) x) • V j k

def jetSeries (V : ℕ → ℤ → Jet (domain ε) m) (r : ℝ) (q a : ℕ) (x : ℝ) :=
  ∑' n : ℕ, jetRow V r (n+(q+1)) a x

variable {V : ℕ → ℤ → Jet (domain ε) m}

theorem jetRow_derivative (V : ℕ → ℤ → Jet (domain ε) m) (r : ℝ) (j a : ℕ) (x : ℝ) :
    HasDerivAt (jetRow V r j a) (jetRow V r j (a+1) x) x := by
  unfold jetRow
  simp only [iteratedDeriv_succ]
  refine HasDerivAt.fun_sum fun k _ => ?_
  exact (((phase_smooth k).differentiable_iteratedDeriv a
    (by simp) x).hasDerivAt.const_mul ((r:ℂ)^j)).smul_const (V j k)

theorem jetRow_bound (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
    (hV : ∀ j k, ‖V j k‖ ≤ size ε m (F j k))
    (r : ℝ) (a q n : ℕ) (x : ℝ) :
    ‖jetRow V r (n+(q+1)) a x‖ ≤ remainderMass q ε ρ B |r| a m F n := by
  have h₀ (j k) := (norm_nonneg _).trans (hV j k)
  let j := n+(q+1)
  refine (norm_sum_le _ _).trans (le_trans ?_ (min_mass hρ (abs_nonneg r) hB h₀ a j))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [norm_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,phase_iterated]
  simp only [norm_mul,norm_pow,Complex.norm_real,GraphKernel.norm_phase,
    Complex.norm_I,mul_one,Real.norm_eq_abs]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hV j k) (by positivity))
    (by positivity)

theorem jetSeries_hasSum (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
    (hV : ∀ j k, ‖V j k‖ ≤ size ε m (F j k))
    (hs : Summable (remainderMass q ε ρ B |r| a m F)) (x : ℝ) :
    HasSum (fun n => jetRow V r (n+(q+1)) a x) (jetSeries V r q a x) :=
  (Summable.of_norm_bounded hs (fun n => jetRow_bound hρ hB hV r a q n x)).hasSum


theorem jetSeries_bound (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
    (hV : ∀ j k, ‖V j k‖ ≤ size ε m (F j k))
    (hs : Summable (remainderMass q ε ρ B |r| a m F)) (x : ℝ) :
    ‖jetSeries V r q a x‖ ≤ ∑' n, remainderMass q ε ρ B |r| a m F n := by
  have h := fun n => jetRow_bound hρ hB hV r a q n x
  have hu := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hs
  exact (norm_tsum_le_tsum_norm hu).trans (hu.tsum_le_tsum h hs)

theorem jetSeries_derivative (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
    (hV : ∀ j k, ‖V j k‖ ≤ size ε m (F j k))
    (hs : ∀ i, Summable (remainderMass q ε ρ B |r| i m F)) (a : ℕ) (x : ℝ) :
    HasDerivAt (jetSeries V r q a) (jetSeries V r q (a+1) x) x :=
  hasDerivAt_tsum (hs (a+1)) (g := fun n => jetRow V r (n+(q+1)) a)
    (g' := fun n => jetRow V r (n+(q+1)) (a+1))
    (fun n t => jetRow_derivative V r (n+(q+1)) a t)
    (jetRow_bound hρ hB hV r (a+1) q)
    (jetSeries_hasSum hρ hB hV (hs a) x).summable x

theorem jetSeries_iterated (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
    (hV : ∀ j k, ‖V j k‖ ≤ size ε m (F j k))
    (hs : ∀ i, Summable (remainderMass q ε ρ B |r| i m F)) (a : ℕ) (y : domain ε) :
    iteratedDeriv a (fun t => (value 0 (jetSeries V r q 0 t) y).re) =
      fun t => (value 0 (jetSeries V r q a t) y).re := by
  induction a with
  | zero => simp
  | succ a ih =>
    funext x
    rw [iteratedDeriv_succ,ih]
    have hd := ((coordCLM (domain ε) m 0 y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
      (jetSeries_derivative hρ hB hV hs a x)
    simp only [value_inside _ y.property]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).deriv

theorem jetSeries_eval (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
    (hV : ∀ j k, ‖V j k‖ ≤ size ε m (F j k))
    (hv : ∀ j k, value 0 (V j k) = F j k)
    (hs : Summable (remainderMass q ε ρ B |r| 0 m F)) (x : ℝ) (y : domain ε) :
    HasSum (fun n : ℕ => ((r:ℂ)^(n+(q+1)) * synth F (n+(q+1)) x y).re)
      (value 0 (jetSeries V r q 0 x) y).re := by
  let L := coordCLM (domain ε) m 0 y
  have hc (j k) : L (V j k) = F j k y := by
    rw [←hv,value_inside _ y.property]
    rfl
  have h := L.hasSum (jetSeries_hasSum hρ hB hV hs x)
  have hz : L (jetSeries V r q 0 x) = value 0 (jetSeries V r q 0 x) y :=
    (value_inside _ y.property).symm
  rw [hz] at h
  simpa only [jetRow,map_sum,map_smul,hc,iteratedDeriv_zero,smul_eq_mul,
    Complex.reCLM_apply,synth,mul_sum,mul_assoc,Complex.re_sum] using Complex.reCLM.hasSum h

end GsqgSingular.Carrier
