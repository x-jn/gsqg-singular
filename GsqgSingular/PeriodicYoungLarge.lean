/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungSup
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# The full lattice estimate (st:perfield)

The threshold may depend on the fixed polynomial exponent, the lower
frequency bound, the derivative order and the amplitude rate.
It is independent of the choice of an exterior source on the interval.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace GsqgSingular.PeriodicYoung

variable {α a l c p L δ : ℝ} {N : ℕ}

theorem absorb_price (hα : 1 < α) (hu : α < 2) (ha : 0 < a) (hc : 0 < c)
    (p : ℝ) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {δ : ℝ} {N : ℕ}, 0 < δ → a ≤ δ*N → (N:ℝ) ≤ L^p →
      amplitudeCost α a m * δ^(-α-2) * exp (-c*L) ≤ exp (-c*L/2) := by
  have hC := amplitudeCost_pos hα hu ha m
  let K := amplitudeCost α a m / a^(α+2)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p*(α+2))
    (c/2) (half_pos hc)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds zero_lt_one)] with L hL h
  intro δ N hd hN hP
  have h₁ : δ⁻¹ ≤ L^p/a := by
    rw [le_div_iff₀ ha,inv_mul_le_iff₀ hd]
    exact hN.trans (mul_le_mul_of_nonneg_left hP hd.le)
  have h₂ := rpow_le_rpow (inv_pos.mpr hd).le h₁ (by linarith : 0 ≤ α+2)
  rw [div_rpow (by positivity) ha.le,← rpow_mul hL.le] at h₂
  rw [show -α-2 = -(α+2) by ring,Real.rpow_neg_eq_inv_rpow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hC.le)
    (exp_pos _).le).trans ?_
  have h₃ := mul_le_mul_of_nonneg_right (le_of_lt h) (exp_pos (-c*L/2)).le
  rw [one_mul,mul_assoc K,mul_assoc (L^(p*(α+2))),← exp_add,
    show -(c/2)*L + -c*L/2 = -c*L by ring] at h₃
  convert h₃ using 1
  unfold K
  ring

def count (p L : ℝ) := ⌈L^p⌉₊

theorem count_pos (p : ℝ) (hL : 0 < L) : 0 < count p L :=
  Nat.ceil_pos.mpr (rpow_pos_of_pos hL _)

theorem count_le (hp : 0 < p) (hL : 2 ≤ L) : (count p L : ℝ) ≤ L^(p+1) := by
  have hb : 1 ≤ L^p := one_le_rpow (by linarith) hp.le
  rw [rpow_add_one (by linarith : L ≠ 0)]
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ L^p)).le.trans ?_
  nlinarith

theorem count_scale (hp : 0 < p) (hl : 0 < l) :
    ∀ᶠ L : ℝ in atTop, 0 < count p L ∧
      0 < l / count p L ∧ l / count p L ≤ 1 ∧
      (l / count p L) * count p L = l ∧ (count p L:ℝ) ≤ L^(p+1) := by
  filter_upwards [eventually_ge_atTop 2,(tendsto_rpow_atTop hp).eventually_ge_atTop l] with L hL hw
  have hn := count_pos p (by linarith : 0 < L)
  have hN : 0 < (count p L:ℝ) := by exact_mod_cast hn
  exact ⟨hn,div_pos hl hN,(div_le_one hN).mpr (hw.trans (Nat.le_ceil _)),
    div_mul_cancel₀ _ hN.ne',count_le hp hL⟩

/-- A uniform version of (st:perfield) for every polynomially bounded
denominator. Time may be chosen after the large-scale threshold. -/
theorem perfield (hα : 1 < α) (hu : α < 2) (ha : 0 < a) (hc : 0 < c)
    (p : ℝ) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {l δ T : ℝ} {N : ℕ} {f : Path},
      a ≤ l → 0 < N → (N:ℝ) ≤ L^p → δ * N = l → 0 < δ → δ ≤ 1 → 0 ≤ T →
      (∀ t ∈ Icc 0 T, IntegrableOn (f t) (source δ)) →
      (∀ t ∈ Icc 0 T, ∀ᵐ q ∂volume.restrict (source δ), |f t q| ≤ exp (-c*L)) →
      (∀ j, BddAbove (values T (modes α δ f) j)) ∧
      Summable (series m N l T (modes α δ f)) ∧
      (∑' j, series m N l T (modes α δ f) j) ≤ exp (-c*L/2) := by
  filter_upwards [absorb_price hα hu ha hc p m] with L h
  intro l δ T N f hl hn hP he hδ hd hT hi hb
  obtain ⟨h₁,h₂,h₃⟩ := modes_amplitude hα hu ha hl hn he hδ hd hT m (exp_pos _).le hi hb
  exact ⟨h₁,h₂,h₃.trans (h hδ (he.symm ▸ hl) hP)⟩

/-- The exact rounded scale in (st:firstscales) for any fixed power p > 0. -/
theorem first_grid (hα : 1 < α) (hu : α < 2) (hl : 0 < l)
    (hc : 0 < c) (hp : 0 < p) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Path},
      let N := count p L
      let δ := l/N
      (∀ t ∈ Icc 0 (L^40), IntegrableOn (f t) (source δ)) →
      (∀ t ∈ Icc 0 (L^40), ∀ᵐ q ∂volume.restrict (source δ), |f t q| ≤ exp (-c*L)) →
      (∀ j, BddAbove (values (L^40) (modes α δ f) j)) ∧
      Summable (series m N l (L^40) (modes α δ f)) ∧
      (∑' j, series m N l (L^40) (modes α δ f) j) ≤ exp (-c*L/2) := by
  filter_upwards [perfield hα hu hl hc (p+1) m,count_scale hp hl,eventually_gt_atTop 0]
    with L h hs hL
  intro f N δ hi hb
  exact h le_rfl hs.1 hs.2.2.2.2 hs.2.2.2.1 hs.2.1 hs.2.2.1 (by positivity) hi hb

end GsqgSingular.PeriodicYoung
