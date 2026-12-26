/- Jianuo Xu. CC BY 4.0.
   The cell uniqueness argument uses the continuous representative step
   of Gsqg/EnergyUnique.lean, x-jn/gsqg-blowup at
   5315524442723829cee65b04dccfa85617ac1f0a (Jianuo Xu, CC BY 4.0). -/
module

public import GsqgSingular.PVKernel
public import GsqgSingular.Parseval
public import GsqgSingular.Symbol
public import GsqgSingular.Wiener

@[expose] public section

/-!
# Pointwise terminal observables

The signed difference ∂₂u₁ − ∂₁u₂ equals Λ^α f. Both this observable and
the operator norm of the derivative are controlled by the angular Wiener
seminorm. At the origin we only require continuity of the velocity because
the Fourier law determines its representative throughout the open cell.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Real Topology

namespace GsqgSingular.Terminal
open Synthesis

variable {α : ℝ} {f g : Field} {u : Point → Point}

/-- Coefficients of Λ^α f. -/
def spectral (α : ℝ) (f : Field) (k : Mode) : ℂ :=
  (freq k ^ α : ℝ) * fourier f k

def fractional (α : ℝ) (f : Field) : Field := realSeries (spectral α f)

def Z (α : ℝ) (f : Field) : ℝ := fractional α f 0

/-- With J(a,b) = (−b,a) this is minus the usual scalar curl. -/
def rotation (u : Point → Point) (x : Point) : ℝ :=
  (fderiv ℝ u x (0,1)).1 - (fderiv ℝ u x (1,0)).2

theorem freq_sq_mul_symbol (ha : 1 < α) (k : Mode) :
    freq k ^ 2 * symbol α k = freq k ^ α := by
  by_cases hk : k = 0
  · simp [hk, Real.zero_rpow (zero_lt_one.trans ha).ne']
  rw [symbol_eq_freq α hk, ← Real.rpow_natCast, ← Real.rpow_add (freq_pos hk)]
  congr 1
  push_cast
  ring

theorem symbol_nonneg (α : ℝ) (k : Mode) : 0 ≤ symbol α k := by
  unfold symbol
  split <;> positivity

theorem norm_spectral (α : ℝ) (f : Field) (k : Mode) :
    ‖spectral α f k‖ = freq k ^ α * ‖fourier f k‖ := by
  rw [spectral, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Wiener.power_nonneg α k)]

theorem eqOn_cell_of_fourier_eq (hf : Continuous f) (hg : Continuous g)
    (he : ∀ k, fourier f k = fourier g k) : EqOn f g cell := by
  have hd : Continuous (fun x => f x - g x) := hf.sub hg
  have h := (Parseval.parseval hd).tsum_eq
  simp only [Parseval.fourier_sub hf hg, he, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, tsum_zero] at h
  have hz : (∫ x in cell, (f x - g x)^2) = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  have hc : Continuous (fun x => (f x - g x)^2) := hd.pow 2
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (hc.continuousOn.integrableOn_compact Gradient.cell_compact)).mp hz
  have heq := Measure.eqOn_of_ae_eq hae hc.continuousOn continuousOn_const
    Gradient.cell_closure_interior.symm.subset
  exact fun _ hx => sub_eq_zero.mp (sq_eq_zero_iff.mp (heq hx))

theorem fderiv_zero_eq (hb : α ≤ 2) (hf : SmoothPeriodic f) (hc : Continuous u)
    (hl : VelocityLaw α f u) :
    fderiv ℝ u 0 = fderiv ℝ (velocity α f) 0 := by
  have hv := (velocity_smooth hb hf).continuous
  have hv' := velocity_law hb hf
  have h₁ := eqOn_cell_of_fourier_eq hc.fst hv.fst
    (fun k => (hl k).1.trans (hv' k).1.symm)
  have h₂ := eqOn_cell_of_fourier_eq hc.snd hv.snd
    (fun k => (hl k).2.trans (hv' k).2.symm)
  have hcell : cell ∈ 𝓝 (0 : Point) := by
    rw [cell, ← Icc_prod_Icc]
    have h := Icc_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
    exact prod_mem_nhds h h
  apply EventuallyEq.fderiv_eq
  filter_upwards [hcell] with x hx
  exact Prod.ext (h₁ hx) (h₂ hx)

theorem fst_regular (hc : ContDiff ℝ ∞ u) (hp : Periodic u) :
    SmoothPeriodic (fun x => (u x).1) :=
  ⟨hc.fst, fun x k => congrArg Prod.fst (hp x k)⟩

theorem snd_regular (hc : ContDiff ℝ ∞ u) (hp : Periodic u) :
    SmoothPeriodic (fun x => (u x).2) :=
  ⟨hc.snd, fun x k => congrArg Prod.snd (hp x k)⟩

theorem rotation_eq (hc : ContDiff ℝ ∞ u) :
    rotation u = fun x => fderiv ℝ (fun y => (u y).1) x (0,1) -
      fderiv ℝ (fun y => (u y).2) x (1,0) := by
  funext x
  rw [fderiv.fst (hc.differentiable (by simp) x), fderiv.snd (hc.differentiable (by simp) x)]
  rfl

theorem rotation_regular (hc : ContDiff ℝ ∞ u) (hp : Periodic u) :
    SmoothPeriodic (rotation u) := by
  have h₁ := Decay.smooth_periodic_deriv (fst_regular hc hp) (0,1)
  have h₂ := Decay.smooth_periodic_deriv (snd_regular hc hp) (1,0)
  rw [rotation_eq hc]
  exact ⟨h₁.1.sub h₂.1, fun x k => congrArg₂ (· - ·) (h₁.2 x k) (h₂.2 x k)⟩

theorem rotation_fourier (ha : 1 < α) (hc : ContDiff ℝ ∞ u) (hp : Periodic u)
    (hl : VelocityLaw α f u) : fourier (rotation u) = spectral α f := by
  have h₁ := fst_regular hc hp
  have h₂ := snd_regular hc hp
  funext k
  rw [rotation_eq hc, Parseval.fourier_sub
    (Decay.smooth_periodic_deriv h₁ (0,1)).1.continuous
    (Decay.smooth_periodic_deriv h₂ (1,0)).1.continuous,
    FourierDeriv.fourier_snd (h₁.1.of_le (by simp)) h₁.2,
    FourierDeriv.fourier_fst (h₂.1.of_le (by simp)) h₂.2, (hl k).1, (hl k).2,
    spectral, ← freq_sq_mul_symbol ha, freq_sq]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem fractional_eq_rotation (ha : 1 < α) (hb : α ≤ 2) (hf : SmoothPeriodic f)
    (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u) :
    fractional α f = rotation u := by
  have hu : u = velocity α f := FourierUnique.velocity_unique hc
    (velocity_smooth hb hf).continuous hp (velocity_periodic _ _) hl (velocity_law hb hf)
  have hs : ContDiff ℝ ∞ u := hu.symm ▸ velocity_smooth hb hf
  rw [fractional, ← rotation_fourier ha hs hp hl, inversion (rotation_regular hs hp)]

theorem Z_eq_rotation (ha : 1 < α) (hb : α ≤ 2) (hf : SmoothPeriodic f)
    (hc : Continuous u) (hl : VelocityLaw α f u) :
    Z α f = (fderiv ℝ u 0 (0,1)).1 - (fderiv ℝ u 0 (1,0)).2 := by
  rw [Z, fractional_eq_rotation ha hb hf (velocity_smooth hb hf).continuous
    (velocity_periodic _ _) (velocity_law hb hf), rotation, fderiv_zero_eq hb hf hc hl]

theorem fractional_hasSum (ha : 1 < α) (hb : α ≤ 2) (hf : SmoothPeriodic f) (x : Point) :
    HasSum (fun k => spectral α f k * basis k x) (fractional α f x : ℂ) := by
  have h := PV.inversion_hasSum (rotation_regular (velocity_smooth hb hf)
    (velocity_periodic _ _)) x
  rw [rotation_fourier ha (velocity_smooth hb hf) (velocity_periodic _ _)
    (velocity_law hb hf), ← fractional_eq_rotation ha hb hf (velocity_smooth hb hf).continuous
    (velocity_periodic _ _) (velocity_law hb hf)] at h
  exact h

theorem Z_hasSum (ha : 1 < α) (hb : α ≤ 2) (hf : SmoothPeriodic f) :
    HasSum (spectral α f) (Z α f : ℂ) := by
  simpa [Z, basis, character] using fractional_hasSum ha hb hf 0

theorem abs_fractional_le (ha : 1 < α) (hb : α ≤ 2) (hf : SmoothPeriodic f) (x : Point) :
    |fractional α f x| ≤ (wiener α f).toReal := by
  have h := (fractional_hasSum ha hb hf x).norm_le_of_bounded (Wiener.hasSum ha hb hf)
    (fun k => by rw [norm_mul, basis_norm, mul_one, norm_spectral])
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

theorem abs_Z_le (ha : 1 < α) (hb : α ≤ 2) (hf : SmoothPeriodic f) :
    |Z α f| ≤ (wiener α f).toReal := abs_fractional_le ha hb hf 0

theorem Z_le_h4 (ha : 1 < α) (hb : α ≤ 2) (hf : SmoothPeriodic f) :
    Z α f ≤ Wiener.embedding * Real.sqrt (hsEnergy 4 (fourier f)) :=
  (le_abs_self _).trans ((abs_Z_le ha hb hf).trans (Wiener.le_h4_of_smooth ha hb hf))

theorem directional_le (v : Point) (k : Mode) :
    ‖(v.1 : ℂ) * k.1 + (v.2 : ℂ) * k.2‖ ≤ 2 * ‖v‖ * freq k := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_intCast,
    Complex.norm_intCast, Prod.norm_def, two_mul, add_mul]
  exact add_le_add
    (mul_le_mul (le_max_left _ _) (abs_fst_le_freq k) (abs_nonneg _) (by positivity))
    (mul_le_mul (le_max_right _ _) (abs_snd_le_freq k) (abs_nonneg _) (by positivity))

theorem component_le (ha : 1 < α) (hb : α ≤ 2) (hf : SmoothPeriodic f)
    (hg : SmoothPeriodic g)
    (h : ∀ k, ‖fourier g k‖ ≤ freq k * symbol α k * ‖fourier f k‖) (x v : Point) :
    ‖fderiv ℝ g x v‖ ≤ 2 * (wiener α f).toReal * ‖v‖ := by
  rw [mul_right_comm]
  have hi := PV.inversion_hasSum (Decay.smooth_periodic_deriv hg v) x
  rw [← Complex.norm_real]
  refine hi.norm_le_of_bounded ((Wiener.hasSum ha hb hf).mul_left (2 * ‖v‖)) ?_
  intro k
  rw [norm_mul, basis_norm, mul_one, Parseval.directional (hg.1.of_le (by simp)) hg.2,
    norm_mul, norm_mul, Complex.norm_I, one_mul]
  refine (mul_le_mul (directional_le v k) (h k) (norm_nonneg _)
    (mul_nonneg (by positivity) (freq_nonneg _))).trans_eq ?_
  rw [← freq_sq_mul_symbol ha]
  ring

theorem fderiv_le_of_smooth (ha : 1 < α) (hb : α ≤ 2) (hf : SmoothPeriodic f)
    (hc : ContDiff ℝ ∞ u) (hp : Periodic u) (hl : VelocityLaw α f u) (x : Point) :
    ‖fderiv ℝ u x‖ ≤ 2 * (wiener α f).toReal := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Prod.norm_def]
  apply max_le
  · have h := component_le ha hb hf (fst_regular hc hp) (by
      intro k
      rw [(hl k).1, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_intCast,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (symbol_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_snd_le_freq k)
        (symbol_nonneg _ _)) (norm_nonneg _)) x v
    rw [fderiv.fst (hc.differentiable (by simp) x)] at h
    exact h
  · have h := component_le ha hb hf (snd_regular hc hp) (by
      intro k
      rw [(hl k).2, norm_mul, norm_mul, norm_mul, Complex.norm_intCast,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (symbol_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_fst_le_freq k)
        (symbol_nonneg _ _)) (norm_nonneg _)) x v
    rw [fderiv.snd (hc.differentiable (by simp) x)] at h
    exact h

theorem fderiv_le_wiener (ha : 1 < α) (hb : α ≤ 2) (hf : SmoothPeriodic f)
    (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u) (x : Point) :
    ‖fderiv ℝ u x‖ ≤ 2 * (wiener α f).toReal := by
  have hu : u = velocity α f := FourierUnique.velocity_unique hc
    (velocity_smooth hb hf).continuous hp (velocity_periodic _ _) hl (velocity_law hb hf)
  exact fderiv_le_of_smooth ha hb hf (hu.symm ▸ velocity_smooth hb hf) hp hl x

theorem fderiv_zero_le_wiener (ha : 1 < α) (hb : α ≤ 2) (hf : SmoothPeriodic f)
    (hc : Continuous u) (hl : VelocityLaw α f u) :
    ‖fderiv ℝ u 0‖ ≤ 2 * (wiener α f).toReal := by
  rw [fderiv_zero_eq hb hf hc hl]
  exact fderiv_le_of_smooth ha hb hf (velocity_smooth hb hf) (velocity_periodic _ _)
    (velocity_law hb hf) 0

end GsqgSingular.Terminal
