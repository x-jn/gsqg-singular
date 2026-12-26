/- Jianuo Xu. CC BY 4.0.
   Uses the exact single waves of Jianuo Xu, x-jn/gsqg-blowup, CC BY 4.0,
   commit 5315524442723829cee65b04dccfa85617ac1f0a, Gsqg/Constant.lean. -/
module

public import GsqgSingular.Hamiltonian
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Lack of a kinetic-energy bound from two scalar invariants

For a fixed singular exponent the scalar square mean and the Hamiltonian can
both be held exactly fixed along a sequence of global, stationary solutions
with arbitrarily large velocity square mean. The sequence varies the datum.
It gives no divergence in time on any individual trajectory.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff ENNReal Topology
namespace GsqgSingular

/-- Spatial mean of the squared Euclidean speed. -/
def speedSqMean (v : Point → Point) : ℝ := mean fun x => (v x).1 ^ 2 + (v x).2 ^ 2

/-- Spectral weight for the two velocity components. -/
def speedWeight (α : ℝ) (k : Mode) : ℝ :=
  ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * symbol α k ^ 2

theorem Parseval.speed {α : ℝ} {f : Field} {v : Point → Point} (hv : Continuous v)
    (h : VelocityLaw α f v) :
    HasSum (fun k => speedWeight α k * ‖fourier f k‖ ^ 2) (speedSqMean v) := by
  have h₁ : Continuous (fun x => (v x).1) := hv.fst
  have h₂ : Continuous (fun x => (v x).2) := hv.snd
  have i₁ : IntegrableOn (fun x => (v x).1 ^ 2) cell :=
    (h₁.pow 2).continuousOn.integrableOn_compact Gradient.cell_compact
  have i₂ : IntegrableOn (fun x => (v x).2 ^ 2) cell :=
    (h₂.pow 2).continuousOn.integrableOn_compact Gradient.cell_compact
  rw [speedSqMean, mean, integral_add i₁ i₂, mul_add]
  apply ((parseval h₁).add (parseval h₂)).congr_fun
  intro k
  simp only [speedWeight, (h k).1, (h k).2, norm_mul, norm_neg, Complex.norm_I,
    mul_one, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Complex.ofReal_intCast]
  ring

namespace EqualInvariants
open Constant

def mode (n : ℕ) : Mode := (n, 0)

def scalar (n : ℕ) (a b : ℝ) : Field :=
  fun x => a * wave (mode 1) x + b * wave (mode n) x

def velocity (α : ℝ) (n : ℕ) (a b : ℝ) : Point → Point :=
  fun x => a • flow α (mode 1) x + b • flow α (mode n) x

variable {n : ℕ} {α : ℝ}

private theorem linear {f g : Field} (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) (k : Mode) :
    fourier (fun x => a * f x + b * g x) k =
      (a : ℂ) * fourier f k + (b : ℂ) * fourier g k := by
  have ha : Continuous (fun x => a * f x) := continuous_const.mul hf
  have hb : Continuous (fun x => b * g x) := continuous_const.mul hg
  rw [FourierDeriv.fourier_add ha hb,
    fourier_scale, fourier_scale]

theorem scalar_regular (n : ℕ) (a b : ℝ) : SmoothPeriodic (scalar n a b) :=
  ⟨(contDiff_const.mul (smooth_wave _)).add (contDiff_const.mul (smooth_wave _)),
    by intro x k; simp only [scalar, periodic_wave _ x k]⟩

theorem velocity_smooth (α : ℝ) (n : ℕ) (a b : ℝ) : ContDiff ℝ ∞ (velocity α n a b) :=
  ((smooth_flow α _).const_smul a).add ((smooth_flow α _).const_smul b)

theorem velocity_law (α : ℝ) (n : ℕ) (a b : ℝ) :
    VelocityLaw α (scalar n a b) (velocity α n a b) := by
  intro k
  have h₁ := (smooth_flow α (mode 1)).continuous
  have h₂ := (smooth_flow α (mode n)).continuous
  change fourier (fun x => a * (flow α (mode 1) x).1 + b * (flow α (mode n) x).1) k = _ ∧
    fourier (fun x => a * (flow α (mode 1) x).2 + b * (flow α (mode n) x).2) k = _
  unfold scalar
  rw [linear h₁.fst h₂.fst, linear h₁.snd h₂.snd, linear (smooth_wave _).continuous
    (smooth_wave _).continuous, (wave_law α (mode 1) k).1, (wave_law α (mode n) k).1,
    (wave_law α (mode 1) k).2, (wave_law α (mode n) k).2]
  constructor <;> ring

private theorem vertical_wave (m : ℕ) (x v : Point) (hv : v.1 = 0) :
    fderiv ℝ (wave (mode m)) x v = 0 := by
  rw [show wave (mode m) = (fun y => Real.cos (angle (mode m) y)) from rfl,
    ((angle (mode m)).hasFDerivAt.cos).fderiv]
  change -Real.sin (angle (mode m) x) * angle (mode m) v = 0
  simp [angle_apply, mode, hv]

theorem solves (α : ℝ) (n : ℕ) (a b : ℝ) {S : ℝ} (hS : 0 < S) :
    Solves α (scalar n a b) S (fun _ => scalar n a b) (fun _ => velocity α n a b) where
  positive := hS
  initial := rfl
  smooth := ((scalar_regular n a b).1.comp contDiff_snd).contDiffOn
  velocitySmooth := ((velocity_smooth α n a b).comp contDiff_snd).contDiffOn
  periodic _ _ := (scalar_regular n a b).2
  velocityPeriodic _ _ x k := by simp only [velocity, periodic_flow _ _ x k]
  law _ _ := velocity_law α n a b
  transport _ _ x := by
    have hz : (velocity α n a b x).1 = 0 := by simp [velocity, flow, mode]
    have h₁ := (smooth_wave (mode 1)).differentiable (by simp) x
    have h₂ := (smooth_wave (mode n)).differentiable (by simp) x
    have hd : fderiv ℝ (scalar n a b) x (velocity α n a b x) = 0 := by
      unfold scalar
      rw [fderiv_fun_add (h₁.const_mul a) (h₂.const_mul b),
        fderiv_const_mul h₁, fderiv_const_mul h₂]
      change a * fderiv ℝ (wave (mode 1)) x (velocity α n a b x) +
        b * fderiv ℝ (wave (mode n)) x (velocity α n a b x) = 0
      rw [vertical_wave _ _ _ hz, vertical_wave _ _ _ hz]
      ring
    rw [hd, neg_zero]
    exact hasDerivWithinAt_const _ _ _

private theorem fourier_scalar (n : ℕ) (a b : ℝ) (k : Mode) :
    fourier (scalar n a b) k = (a : ℂ) * ((if k = mode 1 then 1 / 2 else 0) +
      (if k = -mode 1 then 1 / 2 else 0)) + (b : ℂ) * ((if k = mode n then 1 / 2 else 0) +
      (if k = -mode n then 1 / 2 else 0)) := by
  unfold scalar
  rw [linear (smooth_wave _).continuous (smooth_wave _).continuous,
    fourier_wave, fourier_wave]

theorem mean_zero (hn : 1 < n) (a b : ℝ) : mean (scalar n a b) = 0 := by
  apply Complex.ofReal_injective
  rw [← FourierUnique.fourier_zero, fourier_scalar]
  have h₁ : (0 : Mode) ≠ mode n := fun h => by
    have k := congrArg Prod.fst h
    simp only [mode, Prod.fst_zero] at k
    omega
  have h₂ : (0 : Mode) ≠ mode 1 := by decide
  simp [h₁, h₂, h₁.symm, h₂.symm]

/-- All four Fourier atoms are distinct once n exceeds one. -/
theorem weighted (hn : 1 < n) (a b : ℝ) (w : Mode → ℝ) (hw : ∀ k, w (-k) = w k) :
    HasSum (fun k => w k * ‖fourier (scalar n a b) k‖ ^ 2)
      ((w (mode 1) * a ^ 2 + w (mode n) * b ^ 2) / 2) := by
  let atom := fun k c => w k * (c / 2 : ℝ)^2
  have h := ((hasSum_ite_eq (mode 1) (atom (mode 1) a)).add
    (hasSum_ite_eq (-mode 1) (atom (mode 1) a))).add
    ((hasSum_ite_eq (mode n) (atom (mode n) b)).add
      (hasSum_ite_eq (-mode n) (atom (mode n) b)))
  have he : (w (mode 1) * a ^ 2 + w (mode n) * b ^ 2) / 2 =
      (atom (mode 1) a + atom (mode 1) a) + (atom (mode n) b + atom (mode n) b) := by
    unfold atom
    ring
  rw [he]
  apply h.congr_fun
  intro k
  rw [fourier_scalar]
  have h₁ : mode 1 ≠ -mode 1 := by decide
  have h₂ : mode n ≠ -mode n := fun h => by
    have k := congrArg Prod.fst h
    simp only [mode, Prod.fst_neg] at k
    omega
  have h₃ : mode 1 ≠ mode n := fun h => by
    have k := congrArg Prod.fst h
    simp only [mode] at k
    omega
  have h₄ : mode 1 ≠ -mode n := fun h => by
    have k := congrArg Prod.fst h
    simp only [mode, Prod.fst_neg] at k
    omega
  have h₅ : -mode 1 ≠ mode n := fun h => h₄ (neg_eq_iff_eq_neg.mp h)
  have h₆ : -mode 1 ≠ -mode n := by simpa using h₃
  by_cases hp : k = mode 1
  · subst k
    simp [atom, h₁, h₃, h₄, sq_abs, mul_pow]
    exact Or.inl (by ring)
  by_cases hp' : k = -mode 1
  · subst k
    simp [atom, h₁.symm, h₅, h₆, hw, sq_abs, mul_pow]
    exact Or.inl (by ring)
  by_cases hq : k = mode n
  · subst k
    simp [atom, h₂, hp, hp', sq_abs, mul_pow]
    exact Or.inl (by ring)
  by_cases hq' : k = -mode n
  · subst k
    simp [atom, h₂.symm, hp, hp', hw, sq_abs, mul_pow]
    exact Or.inl (by ring)
  simp [hp, hp', hq, hq']

private theorem symbol_mode (α : ℝ) (hn : 0 < n) :
    symbol α (mode n) = (n : ℝ) ^ (α - 2) := by
  have h₀ : mode n ≠ 0 := fun e => by
    have h := congrArg Prod.fst e
    simp only [mode, Prod.fst_zero] at h
    omega
  rw [symbol, ite_eq_right h₀]
  simp only [mode, Int.cast_natCast, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n)]
  congr 1
  push_cast
  ring

private theorem symbol_one (α : ℝ) : symbol α (mode 1) = 1 := by
  rw [symbol_mode α (by decide : 0 < (1 : ℕ)), Nat.cast_one, Real.one_rpow]

theorem scalar_square (hn : 1 < n) (a b : ℝ) :
    mean (fun x => scalar n a b x ^ 2) = (a ^ 2 + b ^ 2) / 2 := by
  apply (Parseval.parseval (scalar_regular n a b).1.continuous).unique
  simpa only [one_mul] using weighted hn a b (fun _ => 1) (fun _ => rfl)

theorem hamiltonian_value (hα : α ≤ 2) (hn : 1 < n) (a b : ℝ) :
    hamiltonian α (scalar n a b) = (a ^ 2 + symbol α (mode n) * b ^ 2) / 4 := by
  apply (Hamiltonian.series hα (scalar_regular n a b)).unique
  have hs := (weighted hn a b (symbol α) (symbol_neg α)).mul_left (1 / 2 : ℝ)
  rw [symbol_one, one_mul] at hs
  rw [show (a ^ 2 + symbol α (mode n) * b ^ 2) / 4 =
    1 / 2 * ((a ^ 2 + symbol α (mode n) * b ^ 2) / 2) by ring]
  exact hs

theorem velocity_square (α : ℝ) (hn : 1 < n) (a b : ℝ) :
    speedSqMean (velocity α n a b) = (a ^ 2 + (n : ℝ) ^ (2 * (α - 1)) * b ^ 2) / 2 := by
  apply (Parseval.speed (velocity_smooth α n a b).continuous (velocity_law α n a b)).unique
  have hs := weighted hn a b (speedWeight α)
    (fun k => by simp [speedWeight, symbol_neg])
  have hw₁ : speedWeight α (mode 1) = 1 := by
    rw [speedWeight, symbol_one]
    norm_num [mode]
  have hw₂ : speedWeight α (mode n) = (n : ℝ) ^ (2 * (α - 1)) := by
    have hp : 0 < n := by omega
    have hr : (0 : ℝ) < n := by exact_mod_cast hp
    rw [speedWeight, symbol_mode α hp]
    simp only [mode, Int.cast_natCast, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [← mul_pow, show (n : ℝ) * (n : ℝ) ^ (α - 2) = (n : ℝ) ^ (α - 1) by
      rw [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add hr, Real.rpow_one]]
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    push_cast
    ring
  simpa only [hw₁, hw₂, one_mul] using hs

private theorem large_mode (ha : 1 < α) (hu : α < 2) (M : ℝ) :
    ∃ n : ℕ, 1 < n ∧ symbol α (mode n) < 1 / 2 ∧ 2 * M < (n : ℝ) ^ (2 * (α - 1)) := by
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ (α - 2)) atTop (𝓝 0) := by
    rw [show α - 2 = -(2 - α) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hu)).comp tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * (α - 1))) atTop atTop :=
    (tendsto_rpow_atTop (mul_pos (by norm_num) (sub_pos.mpr ha))).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, h₁, h₂⟩ := ((eventually_gt_atTop (1 : ℕ)).and
    ((hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (hv.eventually (eventually_gt_atTop (2 * M))))).exists
  exact ⟨n, hn, (symbol_mode α (by omega : 0 < n)).trans_lt h₁, h₂⟩

/-- Arbitrarily high velocity energy at exactly prescribed values of both
scalar invariants. All the resulting shears are global solutions. -/
theorem unbounded (ha : 1 < α) (hu : α < 2) (M : ℝ) :
    ∃ (f : Field) (v : Point → Point), Datum f ∧
      (∀ S : ℝ, 0 < S → Solves α f S (fun _ => f) (fun _ => v)) ∧
      mean (fun x => f x ^ 2) = 1 ∧ hamiltonian α f = 1 / 4 ∧ M < speedSqMean v := by
  obtain ⟨n, hn, hs, hv⟩ := large_mode ha hu M
  let s := symbol α (mode n)
  have hs₀ : 0 < s := by
    unfold s
    rw [symbol_mode α (by omega : 0 < n)]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hs₁ : s < 1 / 2 := hs
  have hden : 0 < 1 - s := by linarith
  let a := Real.sqrt ((1 - 2 * s) / (1 - s))
  let b := Real.sqrt (1 / (1 - s))
  have ha₂ : a ^ 2 = (1 - 2 * s) / (1 - s) :=
    Real.sq_sqrt (div_nonneg (by linarith) hden.le)
  have hb₂ : b ^ 2 = 1 / (1 - s) := Real.sq_sqrt (by positivity)
  refine ⟨scalar n a b, velocity α n a b, ⟨scalar_regular n a b, mean_zero hn a b⟩,
    fun _ => solves α n a b, ?_, ?_, ?_⟩
  · rw [scalar_square hn, ha₂, hb₂, ← add_div]
    field_simp
    ring
  · rw [hamiltonian_value hu.le hn, ha₂, hb₂]
    change ((1 - 2 * s) / (1 - s) + s * (1 / (1 - s))) / 4 = _
    field_simp
    ring
  · rw [velocity_square α hn]
    have hb₁ : 1 ≤ b ^ 2 := by
      rw [hb₂, le_div_iff₀ hden]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hb₁ (Real.rpow_nonneg (Nat.cast_nonneg n) (2 * (α - 1)))
    linarith only [hv, hmul, sq_nonneg a]

/-- Every datum has the same two invariants. The divergence concerns
a sequence of data. Each individual trajectory is stationary. -/
theorem sequence (ha : 1 < α) (hu : α < 2) :
    ∃ (f : ℕ → Field) (v : ℕ → Point → Point),
      (∀ n, Datum (f n) ∧
        (∀ S : ℝ, 0 < S → Solves α (f n) S (fun _ => f n) (fun _ => v n)) ∧
        mean (fun x => f n x ^ 2) = 1 ∧ hamiltonian α (f n) = 1 / 4 ∧
        lifetime α (f n) = ⊤) ∧
      Tendsto (fun n => speedSqMean (v n)) atTop atTop := by
  choose f v h using fun n : ℕ => unbounded ha hu n
  refine ⟨f, v, fun n => ?_, tendsto_atTop_mono (fun n => (h n).2.2.2.2.le)
    tendsto_natCast_atTop_atTop⟩
  obtain ⟨hf, hs, he, hh, _⟩ := h n
  exact ⟨hf, hs, he, hh, lifetime_top (fun S hS => ⟨_, _, hs S hS⟩)⟩

end EqualInvariants
end GsqgSingular
