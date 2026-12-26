/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Total
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-!
# Time-dependent frequency weights in the total-order norm

A path is a continuous map to the closed vertical jet space. At each
frequency we put the time weight and the horizontal powers on its
coordinates before taking the continuous-map norm. This realizes the
precise order of the supremum and the sum in (nl:mass).
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace GsqgSingular.Horizontal
open VerticalJet

structure Weights (T : Type*) [TopologicalSpace T] where
  ω : C(T,ℝ)
  ρ : C(T,ℝ)
  w : C(T,ℝ)
  ω_pos : ∀ t, 0 < ω t
  ρ_nonneg : ∀ t, 0 ≤ ρ t
  w_pos : ∀ t, 0 < w t

namespace Weights

variable {T : Type*} [TopologicalSpace T]
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {μ : Measure ℝ}
    (W : Weights T)

/-- Pointwise weight at time t, before the maximum over t. -/
def factor (k : ℝ) (t : T) : ℝ := Real.exp (W.ρ t * |k|) / W.w t

theorem factor_pos (k : ℝ) (t : T) : 0 < W.factor k t :=
  div_pos (Real.exp_pos _) (W.w_pos _)

theorem factor_continuous : Continuous (fun z : ℝ × T => W.factor z.1 z.2) :=
  ((W.ρ.continuous.comp continuous_snd).mul continuous_fst.abs).rexp.div
    (W.w.continuous.comp continuous_snd) (fun z => (W.w_pos z.2).ne')

def multiplier (q : ℕ) (k : ℝ) (t : T) : ℝ :=
  W.factor k t * P (W.ω t) k ^ q

theorem multiplier_pos (q : ℕ) (k : ℝ) (t : T) : 0 < W.multiplier q k t :=
  mul_pos (W.factor_pos _ _) (pow_pos (P_pos (W.ω_pos t).le _) _)

theorem multiplier_continuous (q : ℕ) :
    Continuous (fun z : ℝ × T => W.multiplier q z.1 z.2) :=
  W.factor_continuous.mul ((continuous_const.add
    ((W.ω.continuous.comp continuous_snd).mul continuous_fst.abs)).pow q)

/-- The unweighted jet path and its weighted derivative array live in
different spaces. Multiplication by unequal powers need not preserve
the derivative equations by itself. -/
def pack (k : ℝ) (u : C(T, Jet E m)) : C(T, ArraySpace E m) where
  toFun t := WithLp.toLp 1 (fun i : Fin (m+1) =>
    (W.multiplier (m-i.val) k t : ℂ) • coord E m i (u t))
  continuous_toFun := by
    refine (PiLp.continuous_toLp 1 _).comp (continuous_pi fun i => ?_)
    have ha : Continuous (fun t : T => W.multiplier (m-i.val) k t) :=
      (W.multiplier_continuous _).comp (continuous_const.prodMk continuous_id)
    exact (Complex.continuous_ofReal.comp ha).smul
      ((coord E m i).continuous.comp u.continuous)

theorem pack_apply (k : ℝ) (u : C(T, Jet E m)) (t : T) (i : Fin (m+1)) :
    W.pack k u t i = (W.multiplier (m-i.val) k t : ℂ) • coord E m i (u t) := rfl

@[simp] theorem pack_zero (k : ℝ) : W.pack k (0 : C(T, Jet E m)) = 0 := by
  refine ContinuousMap.ext fun t => PiLp.ext fun i => ?_
  simp [pack_apply]

theorem pack_add (k : ℝ) (u v : C(T, Jet E m)) :
    W.pack k (u+v) = W.pack k u + W.pack k v := by
  refine ContinuousMap.ext fun t => PiLp.ext fun i => ?_
  simp [pack_apply, smul_add]

theorem pack_smul (k : ℝ) (c : ℂ) (u : C(T, Jet E m)) :
    W.pack k (c • u) = c • W.pack k u := by
  refine ContinuousMap.ext fun t => PiLp.ext fun i => ?_
  simp only [pack_apply, smul_apply, map_smul, PiLp.smul_apply]
  exact smul_comm _ _ _

variable [CompactSpace T]

theorem pack_continuous :
    Continuous (fun z : ℝ × C(T, Jet E m) => W.pack z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine (PiLp.continuous_toLp 1 _).comp (continuous_pi fun i => ?_)
  have ha : Continuous (fun z : (ℝ × C(T, Jet E m)) × T =>
      W.multiplier (m-i.val) z.1.1 z.2) :=
    (W.multiplier_continuous _).comp (continuous_fst.fst.prodMk continuous_snd)
  have hu : Continuous (fun z : (ℝ × C(T, Jet E m)) × T => z.1.2 z.2) :=
    continuous_fst.snd.eval continuous_snd
  exact (Complex.continuous_ofReal.comp ha).smul ((coord E m i).continuous.comp hu)

theorem pack_measurable {f : ℝ → C(T, Jet E m)} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun k => W.pack k (f k)) μ :=
  W.pack_continuous.comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk hf)

omit [CompactSpace T] in
theorem norm_pack_apply (k : ℝ) (u : C(T, Jet E m)) (t : T) :
    ‖W.pack k u t‖ = W.factor k t * A (W.ω t) k (u t) := by
  rw [PiLp.norm_eq_of_L1, A, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pack_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
    (W.multiplier_pos _ _ _), multiplier, mul_assoc]

/-- The individual nonnegative frequency majorant in (nl:mass). -/
def envelope (k : ℝ) (u : C(T, Jet E m)) : ℝ := ‖W.pack k u‖

theorem envelope_nonneg (k : ℝ) (u : C(T, Jet E m)) : 0 ≤ W.envelope k u :=
  norm_nonneg _

theorem envelope_eq (k : ℝ) (u : C(T, Jet E m)) :
    W.envelope k u = ⨆ t, Real.exp (W.ρ t * |k|) / W.w t * A (W.ω t) k (u t) := by
  simp only [envelope, ContinuousMap.norm_eq_iSup_norm (W.pack k u), norm_pack_apply, factor]

theorem le_envelope (k : ℝ) (u : C(T, Jet E m)) (t : T) :
    W.factor k t * A (W.ω t) k (u t) ≤ W.envelope k u := by
  rw [← norm_pack_apply]
  exact (W.pack k u).norm_coe_le_norm t

theorem envelope_le (k : ℝ) (u : C(T, Jet E m)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t, W.factor k t * A (W.ω t) k (u t) ≤ B) : W.envelope k u ≤ B :=
  (ContinuousMap.norm_le _ hB).mpr (fun t => by rw [norm_pack_apply]; exact h t)

/-- Uniform bound independent of frequency. Choosing the slightly larger
constant also covers the empty compact space. -/
def bound : ℝ := 1 + ‖W.w‖

theorem bound_pos : 0 < W.bound := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)

theorem norm_le_envelope (k : ℝ) (u : C(T, Jet E m)) :
    ‖u‖ ≤ W.bound * W.envelope k u := by
  refine (ContinuousMap.norm_le _ (mul_nonneg W.bound_pos.le (W.envelope_nonneg _ _))).mpr ?_
  intro t
  have hw := W.w_pos t
  have h₁ : 1 ≤ W.bound * W.factor k t := by
    rw [factor, ← mul_div_assoc, le_div_iff₀ hw, one_mul]
    have ht : W.w t ≤ W.bound := (W.w.apply_le_norm t).trans
      (le_add_of_nonneg_left zero_le_one)
    exact ht.trans (le_mul_of_one_le_right W.bound_pos.le
      (Real.one_le_exp (mul_nonneg (W.ρ_nonneg _) (abs_nonneg _))))
  refine (norm_le_A (W.ω_pos t).le k (u t)).trans ?_
  refine (le_mul_of_one_le_left (A_nonneg (W.ω_pos t).le k (u t)) h₁).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (W.le_envelope _ _ _) W.bound_pos.le

/-- The extended mass is safe for arbitrary representatives. -/
def mass (μ : Measure ℝ) (f : ℝ → C(T, Jet E m)) : ℝ≥0∞ :=
  ∫⁻ k, ENNReal.ofReal (W.envelope k (f k)) ∂μ

structure Finite (μ : Measure ℝ) (f : ℝ → C(T, Jet E m)) : Prop where
  measurable : AEStronglyMeasurable f μ
  finite : W.mass μ f < ∞

variable {W} {f : ℝ → C(T, Jet E m)}

theorem Finite.pack (hf : W.Finite μ f) : Integrable (fun k => W.pack k (f k)) μ := by
  refine ⟨W.pack_measurable hf.measurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  simpa only [mass, envelope, ofReal_norm] using hf.finite

theorem Finite.envelope (hf : W.Finite μ f) : Integrable (fun k => W.envelope k (f k)) μ :=
  hf.pack.norm

theorem Finite.integrable (hf : W.Finite μ f) : Integrable f μ :=
  (hf.envelope.const_mul W.bound).mono' hf.measurable
    (ae_of_all _ fun k => W.norm_le_envelope k (f k))

theorem Finite.mass_eq (hf : W.Finite μ f) :
    W.mass μ f = ENNReal.ofReal (∫ k, W.envelope k (f k) ∂μ) := by
  exact (ofReal_integral_eq_lintegral_ofReal hf.envelope
    (ae_of_all _ fun k => W.envelope_nonneg k (f k))).symm

theorem finite_iff (hf : AEStronglyMeasurable f μ) :
    W.Finite μ f ↔ Integrable (fun k => W.envelope k (f k)) μ := by
  refine ⟨Finite.envelope, fun h => ⟨hf, ?_⟩⟩
  rw [mass, ← ofReal_integral_eq_lintegral_ofReal h
    (ae_of_all _ fun k => W.envelope_nonneg k (f k))]
  exact ENNReal.ofReal_lt_top

end Weights
end GsqgSingular.Horizontal
