/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.EqualInvariants
public import GsqgSingular.Local
public import GsqgSingular.Interaction
public import GsqgSingular.Symbol
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# Strict kinetic growth from the first two lattice shells

Take the scalar cos(x) + cos(x+y). Initially the velocity square mean
saturates a lower bound determined by two scalar invariants. The equation
creates a Fourier mode at (2,1) with nonzero first derivative,
and the spectral gap gives the exact positive coefficient of t² in the gain.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff ENNReal Topology
namespace GsqgSingular.KineticGrowth

variable {α x S t : ℝ} {θ : Path} {u : Velocity}

def d (α : ℝ) := (2 - α) / 2
def exponent (α : ℝ) := α / (2 - α)
def y (α x : ℝ) := x ^ d α
def chord (α : ℝ) :=
  (y α 2 ^ exponent α - 1) / (y α 2 - 1)
private def radial (α x : ℝ) :=
  x * (x ^ (-d α)) ^ 2 - chord α - (1 - chord α) * x ^ (-d α)

private theorem d_pos (hu : α < 2) : 0 < d α := by
  unfold d
  linarith

private theorem unit_lt (hu : α < 2) : 1 < y α 2 :=
  Real.one_lt_rpow (by norm_num) (d_pos hu)

/-- Divide by the positive stream multiplier. The resulting inequality
is the strict increase of secant slopes of a positive power. -/
private theorem radial_identity (hu : α < 2) (hx : 0 < x) :
    y α x * radial α x = y α x ^ exponent α - 1 - chord α * (y α x - 1) := by
  have he : d α * exponent α = 1 - d α := by
    have hz : 2 - α ≠ 0 := (sub_pos.mpr hu).ne'
    unfold d exponent
    field_simp
    ring
  have hp := Real.rpow_pos_of_pos hx (d α)
  unfold radial y
  rw [← Real.rpow_mul hx.le, he, Real.rpow_sub hx, Real.rpow_one, Real.rpow_neg hx.le]
  field_simp
  ring

private theorem radial_one (α : ℝ) : radial α 1 = 0 := by
  unfold radial
  rw [Real.one_rpow]
  ring

private theorem radial_two (hu : α < 2) : radial α 2 = 0 := by
  have hp := unit_lt hu
  have hz : y α 2 ≠ 0 := (zero_lt_one.trans hp).ne'
  apply mul_left_cancel₀ hz
  rw [mul_zero, radial_identity hu (by norm_num), chord, div_mul_cancel₀ _ (sub_pos.mpr hp).ne',
    sub_self]

private theorem radial_pos (ha : 1 < α) (hu : α < 2) (hx : 2 < x) : 0 < radial α x := by
  have hx₀ : 0 < x := by linarith
  have he : 1 < exponent α := by
    rw [exponent, lt_div_iff₀ (sub_pos.mpr hu)]
    linarith
  have hy : y α 2 < y α x := Real.rpow_lt_rpow (by norm_num) hx (d_pos hu)
  have hy₁ := unit_lt hu
  have hy₀ := zero_lt_one.trans (hy₁.trans hy)
  have hs := (strictConvexOn_rpow he).secant_strict_mono_aux2
    (show (1 : ℝ) ∈ Ici (0 : ℝ) from zero_le_one)
    (show y α x ∈ Ici (0 : ℝ) from hy₀.le) hy₁ hy
  rw [Real.one_rpow] at hs
  have hc : chord α * (y α x - 1) < y α x ^ exponent α - 1 :=
    (lt_div_iff₀ (sub_pos.mpr (hy₁.trans hy))).mp hs
  apply (mul_lt_mul_iff_right₀ hy₀).mp
  rw [mul_zero, radial_identity hu hx₀]
  exact sub_pos.mpr hc

/-- The excess over the affine interpolation through the first two shells. -/
def gap (α : ℝ) (k : Mode) :=
  speedWeight α k - chord α - (1 - chord α) * symbol α k

private theorem gap_eq (α : ℝ) {k : Mode} (hk : k ≠ 0) :
    gap α k = radial α (freq k ^ 2) := by
  rw [gap, speedWeight, symbol, ite_eq_right hk, ← freq_sq, radial,
    show -1 + α / 2 = -d α by unfold d; ring]

theorem gap_nonneg (ha : 1 < α) (hu : α < 2) {k : Mode} (hk : k ≠ 0) :
    0 ≤ gap α k := by
  rw [gap_eq α hk]
  have hp : (1 : ℝ) ≤ freq k ^ 2 := one_le_pow₀ (one_le_freq hk)
  rcases hp.eq_or_lt with he | he
  · rw [← he, radial_one]
  have ht : (2 : ℝ) ≤ freq k ^ 2 := by
    rw [freq_sq] at he ⊢
    have h : (1 : ℤ) < k.1 ^ 2 + k.2 ^ 2 := by exact_mod_cast he
    have h' : (2 : ℤ) ≤ k.1 ^ 2 + k.2 ^ 2 := h
    exact_mod_cast h'
  rcases ht.eq_or_lt with he' | he'
  · rw [← he', radial_two hu]
  exact (radial_pos ha hu he').le

theorem gap_pos (ha : 1 < α) (hu : α < 2) {k : Mode} (hk : 2 < freq k ^ 2) :
    0 < gap α k := by
  have hn : k ≠ 0 := by
    rintro rfl
    norm_num at hk
  rw [gap_eq α hn]
  exact radial_pos ha hu hk

private def baseline (α : ℝ) (f : Field) :=
  chord α * mean (fun x => f x ^ 2) + (1 - chord α) * (2 * hamiltonian α f)

private theorem gap_series {f : Field} {v : Point → Point} (hu : α ≤ 2) (hf : SmoothPeriodic f)
    (hv : Continuous v) (hl : VelocityLaw α f v) :
    HasSum (fun k => gap α k * ‖fourier f k‖ ^ 2) (speedSqMean v - baseline α f) := by
  have hs := (Parseval.parseval hf.1.continuous).mul_left (chord α)
  have hh := ((Hamiltonian.series hu hf).mul_left 2).mul_left (1 - chord α)
  apply ((Parseval.speed hv hl).sub (hs.add hh)).congr_fun
  intro k
  unfold gap
  ring

private theorem lower {f : Field} {v : Point → Point} (ha : 1 < α) (hu : α < 2) (hf : Datum f)
    (hv : Continuous v) (hl : VelocityLaw α f v) (k : Mode) :
    gap α k * ‖fourier f k‖ ^ 2 ≤ speedSqMean v - baseline α f := by
  have hs := gap_series hu.le hf.regular hv hl
  rw [← hs.tsum_eq]
  apply hs.summable.le_tsum k
  intro j _
  by_cases h : j = 0
  · simp [h, FourierUnique.fourier_zero, hf.mean_zero]
  exact mul_nonneg (gap_nonneg ha hu h) (sq_nonneg _)

def p : Mode := (1, 0)
def q : Mode := (1, 1)
def r : Mode := (2, 1)

/-- A real zero-mean trigonometric polynomial independent of the exponent. -/
def initial : Field := fun x => Constant.wave p x + Constant.wave q x

private theorem coeff (k : Mode) :
    fourier initial k =
      ((if k = p then 1 / 2 else 0) + (if k = -p then 1 / 2 else 0)) +
      ((if k = q then 1 / 2 else 0) + (if k = -q then 1 / 2 else 0)) := by
  unfold initial
  rw [FourierDeriv.fourier_add (Constant.smooth_wave p).continuous
    (Constant.smooth_wave q).continuous, Constant.fourier_wave, Constant.fourier_wave]

theorem datum : Datum initial where
  regular := ⟨(Constant.smooth_wave p).add (Constant.smooth_wave q), by
    intro x k
    simp only [initial, Constant.periodic_wave _ x k]⟩
  mean_zero := by
    apply Complex.ofReal_injective
    rw [← FourierUnique.fourier_zero, coeff]
    norm_num [p, q, Prod.ext_iff]

private theorem coeff_zero {k : Mode} (hp : k ≠ p) (hp' : k ≠ -p) (hq : k ≠ q) (hq' : k ≠ -q) :
    fourier initial k = 0 := by simp [coeff, hp, hp', hq, hq']

private theorem first_shell : freq p ^ 2 = 1 := by rw [freq_sq]; norm_num [p]
private theorem second_shell : freq q ^ 2 = 2 := by rw [freq_sq]; norm_num [q]
private theorem fifth_shell : freq r ^ 2 = 5 := by rw [freq_sq]; norm_num [r]

private theorem low_gap (hu : α < 2) (k : Mode) :
    gap α k * ‖fourier initial k‖ ^ 2 = 0 := by
  have he : ∀ j : Mode, j = p ∨ j = -p ∨ j = q ∨ j = -q → gap α j = 0 := by
    intro j hj
    rcases hj with rfl | rfl | rfl | rfl
    · rw [gap_eq α (by decide : p ≠ 0), first_shell, radial_one]
    · rw [gap_eq α (by decide : -p ≠ 0), freq_neg, first_shell, radial_one]
    · rw [gap_eq α (by decide : q ≠ 0), second_shell, radial_two hu]
    · rw [gap_eq α (by decide : -q ≠ 0), freq_neg, second_shell, radial_two hu]
  by_cases h : k = p ∨ k = -p ∨ k = q ∨ k = -q
  · rw [he k h, zero_mul]
  push Not at h
  simp [coeff_zero h.1 h.2.1 h.2.2.1 h.2.2.2]

private theorem eq_baseline (hu : α < 2) {v : Point → Point} (hv : Continuous v)
    (hl : VelocityLaw α initial v) : speedSqMean v = baseline α initial := by
  have hs := gap_series hu.le datum.regular hv hl
  apply sub_eq_zero.mp
  rw [← hs.tsum_eq]
  simp_rw [low_gap hu]
  simp

private theorem baseline_law (hu : α < 2) (h : Solves α initial S θ u) (ht : t ∈ Icc 0 S) :
    speedSqMean (u 0) = baseline α (θ t) := by
  have ht₀ := left_mem_Icc.mpr h.positive.le
  have hv := (EnergyUnique.velocity_slice h ht₀).continuous
  have hl : VelocityLaw α initial (u 0) := h.initial ▸ h.law 0 ht₀
  rw [eq_baseline hu hv hl, baseline, baseline, h.l2_eq ht, Hamiltonian.conserved hu.le h ht]

/-- At all smooth times a single mode controls the gain in mean-square speed
from below. The lower bound is strictly positive when that mode is nonzero. -/
theorem gain (ha : 1 < α) (hu : α < 2) (h : Solves α initial S θ u) (ht : t ∈ Icc 0 S) :
    gap α r * ‖fourier (θ t) r‖ ^ 2 ≤ speedSqMean (u t) - speedSqMean (u 0) := by
  have hf : Datum (θ t) := ⟨Lifetime.slice h ht, (h.mean_eq ht).trans datum.mean_zero⟩
  rw [baseline_law hu h ht]
  exact lower ha hu hf (EnergyUnique.velocity_slice h ht).continuous (h.law t ht) r

/-- The initial scalar time derivative at the new frequency. -/
def rate (α : ℝ) : ℝ := (1 - symbol α q) / 4

theorem rate_pos (hu : α < 2) : 0 < rate α := by
  have hs : symbol α q = (y α 2)⁻¹ := by
    rw [symbol, ite_eq_right (by decide : q ≠ 0), ← freq_sq, second_shell,
      show -1 + α / 2 = -d α by unfold d; ring, Real.rpow_neg (by norm_num)]
    rfl
  rw [rate, hs]
  exact div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (unit_lt hu))) (by norm_num)

private theorem rhs_initial (α : ℝ) :
    rhs α (fourier initial) (fourier initial) r = (rate α : ℂ) := by
  have hp : fourier initial p = 1 / 2 := by
    rw [coeff]
    norm_num [p, q, Prod.ext_iff]
  have hq : fourier initial q = 1 / 2 := by
    rw [coeff]
    norm_num [p, q, Prod.ext_iff]
  have sp : symbol α p = 1 := by
    rw [symbol, ite_eq_right (by decide : p ≠ 0), ← freq_sq, first_shell, Real.one_rpow]
  have wp : wedge p q = 1 := by norm_num [wedge, p, q]
  have wq : wedge q p = -1 := by norm_num [wedge, p, q]
  let A : ℂ := 1 / 4
  let B : ℂ := -(symbol α q : ℂ) / 4
  have hs := (hasSum_ite_eq p A).add (hasSum_ite_eq q B)
  have hsum : HasSum (fun k => rhsTerm α (fourier initial) (fourier initial) k (r - k))
      (A + B) := by
    apply hs.congr_fun
    intro k
    unfold rhsTerm
    by_cases hk : k = p
    · subst k
      rw [show r - p = q by decide, hp, hq, sp, wp, ite_eq_left (rfl : p = p),
        ite_eq_right (by decide : p ≠ q)]
      unfold A
      push_cast
      ring
    by_cases hq' : k = q
    · subst k
      rw [show r - q = p by decide, hp, hq, wq, ite_eq_left (rfl : q = q), ite_eq_right hk]
      unfold B
      push_cast
      ring
    rw [ite_eq_right hk, ite_eq_right hq']
    by_cases hnp : k = -p
    · subst k
      rw [coeff_zero (k := r - -p) (by decide) (by decide) (by decide) (by decide)]
      ring
    by_cases hnq : k = -q
    · subst k
      rw [coeff_zero (k := r - -q) (by decide) (by decide) (by decide) (by decide)]
      ring
    rw [coeff_zero hk hnp hq' hnq]
    ring
  rw [rhs, hsum.tsum_eq]
  unfold A B rate
  push_cast
  ring

theorem departure (h : Solves α initial S θ u) :
    HasDerivWithinAt (fun t => fourier (θ t) r) (rate α : ℂ) (Icc 0 S) 0 := by
  have hd := h.coeff_ode (left_mem_Icc.mpr h.positive.le) r
  rw [h.initial, rhs_initial] at hd
  exact hd

/-- An explicit positive coefficient for an initial quadratic gain. -/
def gainCoefficient (α : ℝ) : ℝ := gap α r * (rate α / 2)^2

theorem gainCoefficient_pos (ha : 1 < α) (hu : α < 2) : 0 < gainCoefficient α :=
  mul_pos (gap_pos ha hu (by rw [fifth_shell]; norm_num))
    (sq_pos_of_pos (half_pos (rate_pos hu)))

/-- A quantitative lower bound for the gain along any smooth solution
from the given trigonometric polynomial. -/
theorem quadratic (ha : 1 < α) (hu : α < 2) (h : Solves α initial S θ u) :
    ∃ ε ∈ Ioc 0 S, ∀ t ∈ Ioo 0 ε,
      speedSqMean (u 0) + gainCoefficient α * t ^ 2 < speedSqMean (u t) := by
  have hd := (HasDerivWithinAt.Ioi_iff_Ioo h.positive).mp
    ((departure h).mono Ioo_subset_Icc_self)
  have hs := ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi (0 : ℝ))).mp hd).norm
  have hp := rate_pos hu
  rw [Complex.norm_real, Real.norm_of_nonneg hp.le] at hs
  have he := hs.eventually (lt_mem_nhds (half_lt_self hp))
  obtain ⟨ε, hε, he'⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset h.positive).mp he
  refine ⟨ε, hε, fun t ht => ?_⟩
  have ht' := ht.1
  have hm : rate α / 2 < ‖slope (fun s => fourier (θ s) r) 0 t‖ := he' ht
  rw [slope_def_module, h.initial, coeff_zero (k := r) (by decide) (by decide)
    (by decide) (by decide), sub_zero, sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg ht'.le,
    inv_mul_eq_div] at hm
  have hl := (lt_div_iff₀ ht').mp hm
  have hsq := pow_lt_pow_left₀ hl (mul_pos (half_pos hp) ht').le (by decide : (2 : ℕ) ≠ 0)
  have hgap := gap_pos ha hu (k := r) (by rw [fifth_shell]; norm_num)
  have hstrict := (mul_lt_mul_of_pos_left hsq hgap).trans_le
    (gain ha hu h ⟨ht'.le, ht.2.le.trans hε.2⟩)
  rw [gainCoefficient, mul_assoc, ← mul_pow, add_comm, ← lt_sub_iff_add_lt]
  exact hstrict

/-- The kinetic energy is strictly larger than its initial value throughout
a nonempty right-neighborhood of the initial time. -/
theorem grows (ha : 1 < α) (hu : α < 2) (h : Solves α initial S θ u) :
    ∃ ε ∈ Ioc 0 S, ∀ t ∈ Ioo 0 ε, speedSqMean (u 0) < speedSqMean (u t) := by
  obtain ⟨ε, hε, hg⟩ := quadratic ha hu h
  refine ⟨ε, hε, fun t ht => ?_⟩
  exact (lt_add_of_pos_right _ (mul_pos (gainCoefficient_pos ha hu) (sq_pos_of_pos ht.1))).trans
    (hg t ht)

theorem exists_gain (ha : 1 < α) (hu : α < 2) (h : Solves α initial S θ u) :
    ∃ t ∈ Ioo 0 S, speedSqMean (u 0) < speedSqMean (u t) := by
  obtain ⟨ε, hε, hg⟩ := grows ha hu h
  obtain ⟨t, ht, ht'⟩ := exists_between hε.1
  exact ⟨t, ⟨ht, ht'.trans_le hε.2⟩, hg t ⟨ht, ht'⟩⟩

/-- The two conjugate modes at squared frequency five each contribute
one copy of the same quadratic term. -/
def leadingCoefficient (α : ℝ) : ℝ := 2 * gap α r * rate α ^ 2

theorem leadingCoefficient_pos (ha : 1 < α) (hu : α < 2) : 0 < leadingCoefficient α :=
  mul_pos (mul_pos two_pos (gap_pos ha hu (by rw [fifth_shell]; norm_num)))
    (sq_pos_of_pos (rate_pos hu))

private theorem off_pair (α : ℝ) (k : Mode) (hr : k ≠ r) (hn : k ≠ -r) :
    gap α k * ‖rhs α (fourier initial) (fourier initial) k‖ ^ 2 = 0 := by
  by_cases hz : rhs α (fourier initial) (fourier initial) k = 0
  · simp [hz]
  have hex : ∃ a, rhsTerm α (fourier initial) (fourier initial) a (k-a) ≠ 0 := by
    by_contra! he
    apply hz
    simp [rhs, he]
  obtain ⟨a, ha⟩ := hex
  let b := k - a
  change rhsTerm α (fourier initial) (fourier initial) a b ≠ 0 at ha
  have hs (j : Mode) (hj : fourier initial j ≠ 0) : j = p ∨ j = -p ∨ j = q ∨ j = -q := by
    by_contra! hj'
    exact hj (coeff_zero hj'.1 hj'.2.1 hj'.2.2.1 hj'.2.2.2)
  have ha' := hs a (by intro he; simp [rhsTerm, he] at ha)
  have hb' := hs b (by intro he; simp [rhsTerm, he] at ha)
  have hw : wedge a b ≠ 0 := by intro he; simp [rhsTerm, he] at ha
  have he : k = a + b := (add_sub_cancel _ _).symm
  have hm : k = (0,-1) ∨ k = (0,1) := by
    rw [he] at hr hn ⊢
    rcases ha' with h | h | h | h <;> rcases hb' with g | g | g | g <;>
      norm_num [h, g, wedge, p, q] at hw <;>
      norm_num [h, g, p, q, r, Prod.ext_iff] at hr <;>
      norm_num [h, g, p, q, r, Prod.ext_iff] at hn <;>
      norm_num [h, g, p, q, Prod.ext_iff]
  have hk : k ≠ 0 := by rcases hm with h | h <;> rw [h] <;> decide
  have hf : freq k ^ 2 = 1 := by rcases hm with h | h <;> rw [h, freq_sq] <;> norm_num
  rw [gap_eq α hk, hf, radial_one, zero_mul]

private theorem leading_sum (hu : α < 2) (h : Solves α initial S θ u) :
    HasSum (fun k => gap α k * ‖rhs α (fourier initial) (fourier initial) k‖ ^ 2)
      (leadingCoefficient α) := by
  have ht := left_mem_Icc.mpr h.positive.le
  have hd := h.rhs_eq_time ht
  rw [h.initial] at hd
  have hn : ‖rhs α (fourier initial) (fourier initial) (-r)‖ =
      ‖rhs α (fourier initial) (fourier initial) r‖ := by
    rw [hd, hd, ← Synthesis.fourier_symmetric, Complex.norm_conj]
  have hg : gap α (-r) = gap α r := by
    rw [gap_eq α (by decide : -r ≠ 0), gap_eq α (by decide : r ≠ 0), freq_neg]
  let A := gap α r * rate α ^ 2
  have he : leadingCoefficient α = A + A := by unfold leadingCoefficient A; ring
  rw [he]
  apply ((hasSum_ite_eq r A).add (hasSum_ite_eq (-r) A)).congr_fun
  intro k
  by_cases hr : k = r
  · subst k
    rw [ite_eq_left rfl, ite_eq_right (by decide : r ≠ -r), add_zero, rhs_initial, Complex.norm_real,
      Real.norm_of_nonneg (rate_pos hu).le]
  by_cases hm : k = -r
  · subst k
    rw [ite_eq_right hr, ite_eq_left rfl, zero_add, hn, hg, rhs_initial, Complex.norm_real,
      Real.norm_of_nonneg (rate_pos hu).le]
  rw [ite_eq_right hr, ite_eq_right hm, zero_add, off_pair α k hr hm]

private theorem gap_upper (ha : 1 < α) (hu : α < 2) (k : Mode) :
    gap α k ≤ Decay.weight k ^ 2 := by
  have hc : 0 < chord α :=
    div_pos (sub_pos.mpr (Real.one_lt_rpow (unit_lt hu)
      (div_pos (zero_lt_one.trans ha) (sub_pos.mpr hu)))) (sub_pos.mpr (unit_lt hu))
  have hsymbol := Synthesis.symbol_bound α hu.le k
  have hs₀ : 0 ≤ symbol α k := by
    unfold symbol
    split
    · exact le_rfl
    · exact Real.rpow_nonneg (by positivity) _
  have hs₁ := (le_abs_self _).trans hsymbol
  have hs₂ : symbol α k ^ 2 ≤ 1 := pow_le_one₀ hs₀ hs₁
  calc
    _ ≤ speedWeight α k := by
      unfold gap
      nlinarith only [hs₀, mul_nonneg hc.le (sub_nonneg.mpr hs₁)]
    _ ≤ freq k ^ 2 := by
      rw [speedWeight, ← freq_sq]
      exact mul_le_of_le_one_right (sq_nonneg _) hs₂
    _ ≤ _ := pow_le_pow_left₀ (freq_nonneg _) (Galerkin.Rate.freq_le _) _

private theorem norm_slope_bound (h : UniformDecay.Regular S θ) (ht : t ∈ Ioc 0 S)
    (k : Mode) {B : ℝ} (hb : ∀ s ∈ Icc 0 S, ‖fourier (UniformDecay.time S θ s) k‖ ≤ B) :
    ‖slope (fun s => fourier (θ s) k) 0 t‖ ≤ B := by
  have hs := (convex_Icc 0 S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ h' => h.coeff_deriv k h') hb (left_mem_Icc.mpr h.positive.le) (Ioc_subset_Icc_self ht)
  rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀
    (norm_pos_iff.mpr (sub_ne_zero.mpr ht.1.ne')), mul_comm]
  exact hs

private theorem gain_quotient (hu : α < 2) (h : Solves α initial S θ u) (ht : t ∈ Ioc 0 S) :
    HasSum (fun k => gap α k * ‖slope (fun s => fourier (θ s) k) 0 t‖ ^ 2)
      ((speedSqMean (u t) - speedSqMean (u 0)) / t ^ 2) := by
  have ht' := Ioc_subset_Icc_self ht
  rw [baseline_law hu h ht', div_eq_mul_inv]
  apply ((gap_series hu.le (Lifetime.slice h ht') (EnergyUnique.velocity_slice h ht').continuous
    (h.law t ht')).mul_right ((t ^ 2)⁻¹)).congr_fun
  intro k
  rw [slope_def_module, h.initial]
  by_cases he : fourier initial k = 0
  · rw [he, sub_zero, sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le, mul_pow,
      inv_pow]
    ring
  have hz := (mul_eq_zero.mp (low_gap hu k)).resolve_right
    (sq_pos_of_pos (norm_pos_iff.mpr he)).ne'
  simp [hz]

/-- The exact one-sided asymptotic. Uniform summability for the time derivative
controls the entire tail after division by t². -/
theorem leading (ha : 1 < α) (hu : α < 2) (h : Solves α initial S θ u) :
    Tendsto (fun t => (speedSqMean (u t) - speedSqMean (u 0)) / t ^ 2)
      (𝓝[>] 0) (𝓝 (leadingCoefficient α)) := by
  have hr : UniformDecay.Regular S θ := ⟨h.positive, h.smooth, h.periodic⟩
  have ht₀ := left_mem_Icc.mpr h.positive.le
  obtain ⟨B, hB, hb⟩ := hr.time_reg.bound 2
  obtain ⟨C, hc⟩ := hr.time_reg.envelope_bound 0
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 S := Ioc_mem_nhdsGT h.positive
  rw [← (leading_sum hu h).tsum_eq]
  have hsl (k : Mode) : Tendsto (slope (fun t => fourier (θ t) k) 0)
      (𝓝[>] 0) (𝓝 (rhs α (fourier initial) (fourier initial) k)) := by
    have hd := h.coeff_ode ht₀ k
    rw [h.initial] at hd
    exact (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi (0 : ℝ))).mp
      ((HasDerivWithinAt.Ioi_iff_Ioo h.positive).mp (hd.mono Ioo_subset_Icc_self))
  refine (tendsto_tsum_of_dominated_convergence
    (f := fun t k => gap α k * ‖slope (fun s => fourier (θ s) k) 0 t‖ ^ 2)
    (hB.mul_right C) (fun k => tendsto_const_nhds.mul ((hsl k).norm.pow 2)) ?_).congr' ?_
  · filter_upwards [ev] with t ht
    intro k
    have h₀ : 0 ≤ B k := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans (hb k 0 ht₀)
    have h₁ := norm_slope_bound hr ht k (B := C)
      (fun t' ht' => (Decay.norm_fourier_le _ _).trans (hc t' ht'))
    have h₂ : Decay.weight k ^ 2 * ‖slope (fun s => fourier (θ s) k) 0 t‖ ≤ B k := by
      rw [mul_comm, ← le_div_iff₀ (pow_pos (Decay.weight_pos k) _)]
      apply norm_slope_bound hr ht
      intro s hs
      rw [le_div_iff₀ (pow_pos (Decay.weight_pos k) _), mul_comm]
      exact hb k s hs
    by_cases hk : k = 0
    · subst k
      simp only [slope_def_module, h.initial, FourierUnique.fourier_zero,
        h.mean_eq (Ioc_subset_Icc_self ht), sub_self, smul_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg h₀ ((norm_nonneg _).trans h₁)
    rw [Real.norm_of_nonneg (mul_nonneg (gap_nonneg ha hu hk) (sq_nonneg _))]
    refine (mul_le_mul_of_nonneg_right (gap_upper ha hu k) (sq_nonneg _)).trans ?_
    rw [sq ‖_‖, ← mul_assoc]
    exact mul_le_mul h₂ h₁ (norm_nonneg _) h₀
  · filter_upwards [ev] with t ht
    exact (gain_quotient hu h ht).tsum_eq

/-- The same explicit datum gives a positive interval of strict kinetic
gain for every singular exponent, with an explicit leading coefficient.
The interval lies in the lifespan of the unique maximal smooth solution. -/
theorem nonconservation (ha : 1 < α) (hu : α < 2) :
    Datum initial ∧ 0 < gainCoefficient α ∧ 0 < leadingCoefficient α ∧
    ∃ (θ : Path) (u : Velocity), Maximal α initial θ u ∧
      Tendsto (fun t => (speedSqMean (u t) - speedSqMean (u 0)) / t ^ 2)
        (𝓝[>] 0) (𝓝 (leadingCoefficient α)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < lifetime α initial ∧
        ∀ t ∈ Ioo 0 ε, speedSqMean (u 0) + gainCoefficient α * t ^ 2 < speedSqMean (u t) := by
  obtain ⟨θ, u, h, _⟩ := localTheory ha hu.le initial datum.regular
  have h₀ : ENNReal.ofReal 0 < lifetime α initial := by simpa using h.positive
  obtain ⟨S, hS, hs⟩ := Lifetime.lt_lifetime_iff.mp h₀
  have hl := h.extendible S hs
  have hsmooth := h.solves S hS hl
  obtain ⟨ε, hε, hg⟩ := quadratic ha hu hsmooth
  exact ⟨datum, gainCoefficient_pos ha hu, leadingCoefficient_pos ha hu, θ, u, h,
    leading ha hu hsmooth, ε, hε.1, (ENNReal.ofReal_le_ofReal hε.2).trans_lt hl, hg⟩

end GsqgSingular.KineticGrowth
