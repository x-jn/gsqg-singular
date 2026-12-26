/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphCost
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Differentiation and translation of the cutoff Fourier series

The first frequency moment bounds both the actual derivative and the
modulus of a translated difference. No analytic continuation of the
compactly supported window is used.
-/

noncomputable section
open Real
open scoped ContDiff
namespace GsqgSingular.LateGraph
open Horizontal.Capped (Grid phase phase_norm)
open PacketBudget

variable {G : Grid} {Δ K ρ B c : ℝ} {i a : ℕ} {C : ℤ → ℂ}

def dxCoeff (G : Grid) (C : ℤ → ℂ) (j : ℤ) := (G.freq j:ℂ) * Complex.I * C j

theorem dxCoeff_norm (G : Grid) (C : ℤ → ℂ) (j : ℤ) :
    ‖dxCoeff G C j‖ = |G.freq j| * ‖C j‖ := by
  rw [dxCoeff,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem dxCoeff_cost (G : Grid) (a : ℕ) (K ρ : ℝ) (C : ℤ → ℂ) :
    windowCost G a K ρ (dxCoeff G C) = derivativeCost G a K ρ C := by
  funext j
  rw [windowCost,dxCoeff_norm,derivativeCost,windowCost,mul_left_comm]

theorem cost_moment (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (G : Grid) (a : ℕ)
    (C : ℤ → ℂ) (j : ℤ) :
    |G.freq j|^a * ‖C j‖ ≤ windowCost G a K ρ C j := by
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) a).trans ?_
  exact le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (mul_nonneg hρ (le_min (abs_nonneg _) hK)))

theorem summable_of_cost (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hs : Summable (windowCost G a K ρ C)) : Summable (fun j => ‖C j‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro j
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
    (Real.one_le_exp (mul_nonneg hρ (le_min (abs_nonneg _) hK))))

theorem CutBound.absolute (h : CutBound G Δ i a K ρ B c) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) :
    Summable (fun j => ‖etaCoeff G Δ i j‖) := summable_of_cost hK hρ h.summable

theorem CutBound.dx (h : CutBound G Δ i a K ρ B c) :
    Summable (windowCost G a K ρ (dxCoeff G (etaCoeff G Δ i))) ∧
      ∑' j, windowCost G a K ρ (dxCoeff G (etaCoeff G Δ i)) j ≤ B/Δ := by
  rw [dxCoeff_cost]
  exact ⟨h.derivative,h.first⟩

theorem CutBound.synthesis (h : CutBound G Δ i a K ρ B c) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (x : ℝ) : HasSum (fun j => phase G j x * etaCoeff G Δ i j) (eta G Δ i x : ℂ) := by
  simpa only [mul_comm] using etaCoeff_synthesis (h.absolute hK hρ).of_norm x

theorem phase_deriv (G : Grid) (C : ℤ → ℂ) (j : ℤ) (x : ℝ) :
    HasDerivAt (fun t => phase G j t * C j) (phase G j x * dxCoeff G C j) x := by
  refine ((wave_deriv (G.freq j) x).mul_const (C j)).congr_deriv ?_
  unfold dxCoeff phase wave
  ring

theorem CutBound.deriv_synthesis (h : CutBound G Δ i a K ρ B c)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (x : ℝ) :
    HasSum (fun j => phase G j x * dxCoeff G (etaCoeff G Δ i) j)
      ((deriv (eta G Δ i) x : ℝ) : ℂ) := by
  let C := etaCoeff G Δ i
  have hm := summable_of_cost hK hρ h.dx.1
  have hs (y : ℝ) : Summable (fun j => phase G j y * dxCoeff G C j) := by
    apply Summable.of_norm
    simp only [norm_mul,phase_norm,one_mul]
    exact hm
  have hd : HasDerivAt (fun t => (eta G Δ i t:ℂ))
      (∑' j, phase G j x * dxCoeff G C j) x := by
    have he (t : ℝ) := (h.synthesis hK hρ t).tsum_eq
    simp_rw [← he]
    exact hasDerivAt_tsum hm (phase_deriv G C)
      (fun j y => by rw [norm_mul,phase_norm,one_mul]) (y₀ := 0)
      (h.synthesis hK hρ 0).summable x
  have hr : HasDerivAt (eta G Δ i) (∑' j, phase G j x * dxCoeff G C j).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  rw [hr.deriv, ← hd.unique hr.ofReal_comp]
  exact (hs x).hasSum

theorem phase_diff (G : Grid) (j : ℤ) (x : ℝ) :
    ‖phase G j x - 1‖ ≤ |x| * |G.freq j| := by
  rw [phase,mul_comm _ Complex.I,mul_comm |x|,← abs_mul,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def diffCoeff (G : Grid) (d : ℝ) (C : ℤ → ℂ) (j : ℤ) :=
  (phase G j (-d) - 1) * C j

theorem diffCoeff_cost (G : Grid) (a : ℕ) (K ρ d : ℝ) (C : ℤ → ℂ) (j : ℤ) :
    windowCost G a K ρ (diffCoeff G d C) j ≤ |d| * derivativeCost G a K ρ C j := by
  have hp := phase_diff G j (-d)
  rw [abs_neg] at hp
  rw [windowCost,diffCoeff,norm_mul,derivativeCost,windowCost]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    (gridWeight_pos _ _ _ _ _).le).trans_eq ?_
  ring

theorem CutBound.diff (h : CutBound G Δ i a K ρ B c) (d : ℝ) :
    Summable (windowCost G a K ρ (diffCoeff G d (etaCoeff G Δ i))) ∧
      ∑' j, windowCost G a K ρ (diffCoeff G d (etaCoeff G Δ i)) j ≤ |d| * (B/Δ) := by
  have hm := diffCoeff_cost G a K ρ d (etaCoeff G Δ i)
  have hb := h.derivative.mul_left |d|
  have hs := Summable.of_nonneg_of_le (fun _ => windowCost_nonneg ..) hm hb
  refine ⟨hs,(hs.tsum_le_tsum hm hb).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.first (abs_nonneg _)

theorem CutBound.diff_synthesis (h : CutBound G Δ i a K ρ B c)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (x d : ℝ) :
    HasSum (fun j => phase G j x * diffCoeff G d (etaCoeff G Δ i) j)
      ((eta G Δ i (x-d):ℂ) - eta G Δ i x) := by
  refine ((h.synthesis hK hρ (x-d)).sub (h.synthesis hK hρ x)).congr_fun (fun j => ?_)
  have hp : phase G j (x-d) = phase G j x * phase G j (-d) := wave_add _ _ _
  rw [hp,diffCoeff]
  ring

theorem phase_iterated (G : Grid) (z : ℂ) (j : ℤ) (n : ℕ) :
    iteratedDeriv n (fun x => phase G j x * z) =
      fun x => phase G j x * (((G.freq j:ℂ) * Complex.I)^n * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    rw [pow_succ',mul_assoc ((G.freq j:ℂ)*Complex.I)]
    exact (phase_deriv G (fun _ => ((G.freq j:ℂ)*Complex.I)^n * z) j x).deriv

theorem series_smooth (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hs : ∀ a : ℕ, Summable (windowCost G a K ρ C)) :
    ContDiff ℝ ∞ (fun x => ∑' j, phase G j x * C j) := by
  refine contDiff_tsum (N := ⊤) (𝕜 := ℝ) (f := fun j x => phase G j x * C j)
    (v := fun a => windowCost G a K ρ C) (fun j => by
      have hh : ContDiff ℝ ∞ (fun x : ℝ => ((G.freq j * x : ℝ):ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
      exact ((hh.mul contDiff_const).cexp).mul contDiff_const)
    (fun n _ => hs n) (fun n j x _ => ?_)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,phase_iterated]
  simp only [norm_mul,phase_norm,one_mul,norm_pow,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  exact cost_moment hK hρ G n C j

theorem eta_smooth {B : ℕ → ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hs : ∀ a : ℕ, CutBound G Δ i a K ρ (B a) c) : ContDiff ℝ ∞ (eta G Δ i) := by
  have he : eta G Δ i = Complex.reCLM ∘ (fun x => ∑' j, phase G j x * etaCoeff G Δ i j) := by
    funext x
    rw [Function.comp_apply,((hs 0).synthesis hK hρ x).tsum_eq]
    rfl
  rw [he]
  exact Complex.reCLM.contDiff.comp (series_smooth hK hρ (fun n => (hs n).summable))

end GsqgSingular.LateGraph
