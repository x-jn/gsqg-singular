/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.GalerkinDefs
public import GsqgSingular.Symbol

@[expose] public section

/-!
# Resonant symmetrization of the Fourier energy derivative

The raw sum is absolutely convergent before any cancellation. The six
permutations below act on the entire lattice of ordered pairs.
-/

noncomputable section
namespace GsqgSingular.Galerkin
namespace Rate

/-- The output frequency and the advecting frequency index the raw series. -/
def raw (α : ℝ) (m : ℕ) (a : Coeff) (x : Mode × Mode) : ℂ :=
  ((2 * hsWeight m x.1 : ℝ) : ℂ) * star (a x.1) * rhsTerm α a a x.2 (x.1 - x.2)

theorem weight_le (m : ℕ) (k : Mode) : hsWeight m k ≤ Decay.weight k ^ (2 * m) := by
  rw [hsWeight, freq_sq, ← add_assoc]
  exact Decay.sobolevWeight_le m k

theorem freq_le (k : Mode) : freq k ≤ Decay.weight k := by
  apply le_of_sq_le_sq _ (Decay.weight_pos k).le
  have h := weight_le 1 k
  simp only [hsWeight, pow_one, mul_one] at h
  exact le_trans (le_add_of_nonneg_left zero_le_one) h

theorem summable_raw {α : ℝ} (hu : α ≤ 2) (m : ℕ) {a : Coeff} (ha : Synthesis.Moments a) :
    Summable (raw α m a) := by
  let B := ∑' k, ‖a k‖
  have hb (k) : ‖a k‖ ≤ B := ha.summable.le_tsum k (fun _ _ => norm_nonneg _)
  have hB := (norm_nonneg _).trans (hb 0)
  have hn (m : ℕ) (k : Mode) : 0 ≤ Decay.weight k ^ m * ‖a k‖ :=
    mul_nonneg (pow_nonneg (Decay.weight_pos k).le _) (norm_nonneg _)
  have h := (ha (2 * m + 1)).mul_of_nonneg (ha 1) (hn _) (hn _)
  refine (h.mul_left (2 * B)).of_norm_bounded ?_
  rintro ⟨k,p⟩
  have hdet : wedge p (k - p) = wedge p k := by
    have he := wedge_add_right p (k - p) p
    rwa [sub_add_cancel, wedge_self, add_zero, eq_comm] at he
  have hd := (abs_wedge_le p k).trans
    (mul_le_mul (freq_le p) (freq_le k) (freq_nonneg _) (Decay.weight_pos _).le)
  have hk := Decay.weight_pos k
  have hp := Decay.weight_pos p
  have hw : 0 ≤ hsWeight m k := by unfold hsWeight; positivity
  simp only [raw, rhsTerm, hdet, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hw, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2 * Decay.weight k ^ (2*m) * ‖a k‖ *
        (Decay.weight p * Decay.weight k * 1 * ‖a p‖ * B) := by
      gcongr
      · exact weight_le m k
      · exact Synthesis.symbol_bound α hu p
      · exact hb _
    _ = _ := by rw [pow_succ, pow_one]; ring

theorem hasSum_raw {α : ℝ} (hu : α ≤ 2) (m : ℕ) {a : Coeff} (ha : Synthesis.Moments a) :
    HasSum (fun x => (raw α m a x).re) (energyRate α m a) := by
  have H := summable_raw hu m ha
  suffices (∑' x, raw α m a x).re = energyRate α m a by
    rw [← this]
    exact Complex.hasSum_re H.hasSum
  rw [H.tsum_prod, Complex.re_tsum H.prod]
  apply tsum_congr
  intro k
  simp only [raw, tsum_mul_left, mul_assoc, Complex.re_ofReal_mul, rhs]

end Rate

theorem summable_energyRate {α : ℝ} (hu : α ≤ 2) (m : ℕ) {a : Coeff}
    (ha : Synthesis.Moments a) :
    Summable (fun k => 2 * hsWeight m k * (star (a k) * rhs α a a k).re) := by
  have h := Complex.hasSum_re (Rate.summable_raw hu m ha).prod.hasSum
  simpa only [Rate.raw, tsum_mul_left, mul_assoc, Complex.re_ofReal_mul, rhs] using h.summable

namespace Rate

/-- Resonance determines the third frequency. -/
def third (p q : Mode) := -p - q

theorem resonance (p q : Mode) : p + q + third p q = 0 := by
  rw [third, sub_eq_add_neg, ← neg_add, add_neg_cancel]

/-- Six substitutions for a single absolutely convergent series. -/
theorem permute {F : Mode → Mode → Mode → ℝ} {v : ℝ}
    (h : HasSum (fun x : Mode × Mode => F x.1 x.2 (third x.1 x.2)) v) :
    HasSum (fun x : Mode × Mode =>
      let p := x.1
      let q := x.2
      let r := third p q
      F p q r + F q p r + F q r p + F r q p + F r p q + F p r q) (6 * v) := by
  let s := Equiv.prodComm Mode Mode
  let t := Equiv.prodCongrRight (fun k : Mode => Equiv.subLeft (-k))
  have hs := s.hasSum_iff.mpr h
  have ht := t.hasSum_iff.mpr h
  have hts := s.hasSum_iff.mpr ht
  have hst := t.hasSum_iff.mpr hs
  have hsts := s.hasSum_iff.mpr hst
  rw [show 6 * v = v + v + v + v + v + v by ring]
  refine (((((h.add hs).add hts).add hsts).add hst).add ht).congr_fun ?_
  rintro ⟨p,q⟩
  have he : -q - p = -p - q := by rw [sub_eq_add_neg, add_comm, sub_eq_add_neg]
  change F p q (-p-q) + F q p (-p-q) + F q (-p-q) p + F (-p-q) q p +
    F (-p-q) p q + F p (-p-q) q =
    F p q (-p-q) + F q p (-q-p) + F q (-q-p) (-q-(-q-p)) +
    F (-q-p) q (-(-q-p)-q) + F (-p-q) p (-(-p-q)-p) + F p (-p-q) (-p-(-p-q))
  rw [sub_sub_cancel, sub_sub_cancel, show -(-q-p)-q = p by abel,
    show -(-p-q)-p = q by abel, he]

/-- A single ordering of the input pair and the third, reflected, mode. -/
def single (α : ℝ) (m : ℕ) (a : Coeff) (p q r : Mode) : ℝ :=
  hsWeight m r * wedge p q * symbol α p * (a p * a q * a r).re

theorem hasSum_single {α : ℝ} (hu : α ≤ 2) (m : ℕ) {a : Coeff}
    (ha : Synthesis.Moments a) (hs : Synthesis.Symmetric a) :
    HasSum (fun x : Mode × Mode => single α m a x.1 x.2 (third x.1 x.2))
      (energyRate α m a / 2) := by
  let e := (Equiv.prodCongrRight (fun p : Mode => Equiv.addLeft p)).trans
    (Equiv.prodComm Mode Mode)
  have H := e.hasSum_iff.mpr (hasSum_raw hu m ha)
  refine (H.div_const 2).congr_fun ?_
  rintro ⟨p,q⟩
  change single α m a p q (-p-q) = (raw α m a (p+q,p)).re / 2
  rw [single, raw, sub_eq_add_neg (-p) q, ← neg_add]
  simp only [rhsTerm, add_sub_cancel_left, Complex.star_def, hs (p+q), hsWeight, freq_neg]
  rw [show ((2 * (1 + freq (p+q)^2)^m : ℝ) : ℂ) * a (-(p + q)) *
        ((wedge p q : ℂ) * (symbol α p : ℂ) * a p * a q) =
      ((2 * (1 + freq (p+q)^2)^m * wedge p q * symbol α p : ℝ) : ℂ) *
        (a p * a q * a (-(p + q))) by push_cast; ring, Complex.re_ofReal_mul]
  ring

theorem single_sum (α : ℝ) (m : ℕ) (a : Coeff) {p q r : Mode} (h : p+q+r=0) :
    single α m a p q r + single α m a q p r + single α m a q r p +
    single α m a r q p + single α m a r p q + single α m a p r q =
      cycle α m p q r * (a p * a q * a r).re := by
  have hq : wedge q r = wedge p q := by
    have hh := congrArg (wedge q) h
    rw [wedge_add_right, wedge_add_right, wedge_self, add_zero, wedge_zero_right,
      wedge_swap q p] at hh
    linarith only [hh]
  have hr : wedge r p = wedge p q := by
    have hh := congrArg (wedge · p) h
    rw [wedge_add_left, wedge_add_left, wedge_self, zero_add, wedge_zero_left,
      wedge_swap q p] at hh
    linarith only [hh]
  unfold single cycle
  rw [wedge_swap q p, wedge_swap r q, wedge_swap p r, hq, hr,
    show a q * a p * a r = a p * a q * a r by ring,
    show a q * a r * a p = a p * a q * a r by ring,
    show a r * a q * a p = a p * a q * a r by ring,
    show a r * a p * a q = a p * a q * a r by ring,
    show a p * a r * a q = a p * a q * a r by ring]
  ring

/-- All six orderings have the same sum. Their pointwise sum exposes
the two differences of weights and symbols. -/
theorem hasSum_cycle {α : ℝ} (hu : α ≤ 2) (m : ℕ) {a : Coeff}
    (ha : Synthesis.Moments a) (hs : Synthesis.Symmetric a) :
    HasSum (fun x : Mode × Mode => cycle α m x.1 x.2 (third x.1 x.2) *
      (a x.1 * a x.2 * a (third x.1 x.2)).re) (3 * energyRate α m a) := by
  have H := permute (F := single α m a) (hasSum_single hu m ha hs)
  rw [show 6 * (energyRate α m a / 2) = 3 * energyRate α m a by ring] at H
  exact H.congr_fun fun x => (single_sum α m a (resonance x.1 x.2)).symm

end Rate

/-- The unweighted energy derivative vanishes also for a zero-extended
Galerkin polynomial. -/
theorem energyRate_zero {α : ℝ} (hu : α ≤ 2) {a : Coeff}
    (ha : Synthesis.Moments a) (hs : Synthesis.Symmetric a) :
    energyRate α 0 a = 0 := by
  have H := (Rate.hasSum_cycle hu 0 ha hs).tsum_eq
  simp [cycle, hsWeight] at H
  exact H

end GsqgSingular.Galerkin

