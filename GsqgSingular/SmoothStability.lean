/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ActualEnergy
public import GsqgSingular.GalerkinBounds
public import GsqgSingular.Stability
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Sobolev stability relative to a fixed smooth solution

The quadratic vector field loses derivatives in an unsymmetrized norm.
Polarization of the cubic energy derivative avoids such a loss on the
error. The constant in the estimate depends on higher derivatives of
the smooth reference solution only.
-/

noncomputable section
open Set
open scoped ComplexConjugate
namespace GsqgSingular.SmoothStability
open Galerkin

variable {α S R : ℝ} {a b d : Coeff} {m : ℕ}
variable {f g : Field} {θ ψ : Path} {u v : Velocity}

private theorem weight_pos (m : ℕ) (k : Mode) : 0 < hsWeight m k := by
  unfold hsWeight
  positivity

theorem energy_mono {i j : ℕ} (hij : i ≤ j) (ha : Synthesis.Moments a) :
    hsEnergy i a ≤ hsEnergy j a := by
  refine (Rate.summable_hs i ha).tsum_le_tsum ?_ (Rate.summable_hs j ha)
  intro k
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg (freq k))) hij) (sq_nonneg _)

private theorem control_le (hα : 1 < α) (hu : α ≤ 2) (hm : 4 ≤ m)
    (ha : Synthesis.Moments a) :
    control α a ≤ Wiener.embedding * Real.sqrt (hsEnergy m a) :=
  (Wiener.le_h4 hα hu (Rate.summable_hs 4 ha)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (energy_mono hm ha)) Wiener.embedding_pos.le)

private theorem control_nonneg (α : ℝ) (a : Coeff) : 0 ≤ control α a :=
  tsum_nonneg fun _ => mul_nonneg (Wiener.power_nonneg _ _) (norm_nonneg _)

private theorem first_le (hα : 1 < α) (k : Mode) : freq k ≤ freq k ^ α := by
  by_cases h : k = 0
  · rw [h, show freq 0 = 0 by simp [freq], Real.zero_rpow (zero_lt_one.trans hα).ne']
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (one_le_freq h) hα.le

private theorem rhs_majorant (hα : 1 < α) (hu : α ≤ 2)
    (ha : Synthesis.Moments a) (k : Mode) :
    HasSum (fun p => rhsTerm α a a p (k - p)) (rhs α a a k) ∧
      ‖rhs α a a k‖ ≤ control α a ^ 2 := by
  have hs := Rate.summable_control hα hu ha
  have hb (q : Mode) : freq q ^ α * ‖a q‖ ≤ control α a :=
    hs.le_tsum q fun _ _ => mul_nonneg (Wiener.power_nonneg _ _) (norm_nonneg _)
  have h (p : Mode) : ‖rhsTerm α a a p (k-p)‖ ≤ freq p ^ α * ‖a p‖ * control α a := by
    have hw := (abs_wedge_le p (k-p)).trans (mul_le_mul (first_le hα p) (first_le hα (k-p))
      (freq_nonneg _) (Wiener.power_nonneg _ _))
    simp only [rhsTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ freq p ^ α * freq (k - p) ^ α * 1 * ‖a p‖ * ‖a (k - p)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hw (Synthesis.symbol_bound α hu p) (abs_nonneg _)
            (mul_nonneg (Wiener.power_nonneg _ _) (Wiener.power_nonneg _ _)))
          (norm_nonneg _)) (norm_nonneg _)
      _ = freq p ^ α * ‖a p‖ * (freq (k - p) ^ α * ‖a (k - p)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb _) (mul_nonneg (Wiener.power_nonneg _ _)
        (norm_nonneg _))
  have hh := ((hs.mul_right (control α a)).of_norm_bounded h).hasSum
  refine ⟨hh, ?_⟩
  rw [pow_two]
  exact hh.norm_le_of_bounded (hs.hasSum.mul_right (control α a)) h

private def plus (a d : Coeff) (l : ℝ) : Coeff :=
  fun k => a k + (l : ℂ) * d k

private theorem plus_moments (ha : Synthesis.Moments a) (hd : Synthesis.Moments d)
    (l : ℝ) : Synthesis.Moments (plus a d l) := by
  intro n
  refine ((ha n).add ((hd n).mul_left ‖(l : ℂ)‖)).of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (Decay.weight_pos k).le _) (norm_nonneg _)) ?_
  intro k
  have h := mul_le_mul_of_nonneg_left (norm_add_le (a k) ((l : ℂ) * d k))
    (pow_nonneg (Decay.weight_pos k).le n)
  rw [norm_mul] at h
  exact h.trans_eq (by ring)

private theorem plus_symm (ha : Synthesis.Symmetric a) (hd : Synthesis.Symmetric d)
    (l : ℝ) : Synthesis.Symmetric (plus a d l) := by
  intro k
  simp only [plus, map_add, map_mul, Complex.conj_ofReal, ha k, hd k]

private theorem plus_energy (m : ℕ) (ha : Synthesis.Moments a) (hd : Synthesis.Moments d)
    (l : ℝ) :
    hsEnergy m (plus a d l) ≤ 2 * (hsEnergy m a + l ^ 2 * hsEnergy m d) := by
  let u := Rate.summable_hs m ha
  let w := Rate.summable_hs m hd
  have h := ((u.hasSum.add (w.hasSum.mul_left (l ^ 2))).mul_left 2)
  refine hasSum_le ?_ (Rate.summable_hs m (plus_moments ha hd l)).hasSum h
  intro k
  have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a k) ((l : ℂ) * d k)) 2
  have ht := sq_nonneg (‖a k‖ - ‖(l : ℂ) * d k‖)
  have hj : ‖plus a d l k‖ ^ 2 ≤ 2 * (‖a k‖ ^ 2 + ‖(l : ℂ) * d k‖ ^ 2) := by
    unfold plus
    linarith only [hs, ht]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hj
  exact (mul_le_mul_of_nonneg_left hj (weight_pos m k).le).trans_eq (by ring)

private theorem rhs_plus (hα : 1 < α) (hu : α ≤ 2)
    (ha : Synthesis.Moments a) (hb : Synthesis.Moments b) (hd : Synthesis.Moments d)
    (he : ∀ k, d k = b k - a k) (l : ℝ) (k : Mode) :
    rhs α (plus a d l) (plus a d l) k =
      rhs α a a k + (l : ℂ) * (rhs α b b k - rhs α a a k - rhs α d d k) +
        (l : ℂ) ^ 2 * rhs α d d k := by
  have ha' := (rhs_majorant hα hu ha k).1
  have hb' := (rhs_majorant hα hu hb k).1
  have hd' := (rhs_majorant hα hu hd k).1
  have hs := (ha'.add (((hb'.sub ha').sub hd').mul_left (l : ℂ))).add
    (hd'.mul_left ((l : ℂ) ^ 2))
  refine ((rhs_majorant hα hu (plus_moments ha hd l) k).1).unique (hs.congr_fun ?_)
  intro p
  simp only [rhsTerm, plus, he]
  ring

private def pairing (α : ℝ) (m : ℕ) (a d : Coeff) (k : Mode) : ℝ :=
  2 * hsWeight m k * (star (a k) * rhs α d d k).re

private theorem pairing_majorant (hα : 1 < α) (hu : α ≤ 2)
    (hd : Synthesis.Moments d) (a : Coeff) (m : ℕ) (k : Mode) :
    ‖pairing α m a d k‖ ≤ 2 * (Decay.weight k ^ (2*m) * ‖a k‖) * control α d ^ 2 := by
  have hw := (weight_pos m k).le
  rw [pairing, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * hsWeight m k)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans ?_
  rw [norm_mul, norm_star, ← mul_assoc, mul_assoc 2 (hsWeight m k)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Rate.weight_le m k) (norm_nonneg _)) (by norm_num))
    (rhs_majorant hα hu hd k).2 (norm_nonneg _) (by have := Decay.weight_pos k; positivity)

private theorem pairing_hasSum (hα : 1 < α) (hu : α ≤ 2)
    (ha : Synthesis.Moments a) (hd : Synthesis.Moments d) (m : ℕ) :
    HasSum (pairing α m a d) (∑' k, pairing α m a d k) :=
  ((((ha (2*m)).mul_left 2).mul_right (control α d ^ 2)).of_norm_bounded
    (pairing_majorant hα hu hd a m)).hasSum

private theorem polar_identity (x y A B D : ℂ) (l : ℝ) :
    (star (x + (l : ℂ) * y) * (A + (l : ℂ) * (B - A - D) + (l : ℂ)^2 * D)).re +
      (star (x + ((-l : ℝ) : ℂ) * y) *
        (A + ((-l : ℝ) : ℂ) * (B - A - D) + ((-l : ℝ) : ℂ)^2 * D)).re =
    2 * (star x * A).re + 2 * l ^ 2 *
      ((star y * B).re - (star y * A).re - (star y * D).re + (star x * D).re) := by
  have h : star (x + (l : ℂ) * y) * (A + (l : ℂ) * (B - A - D) + (l : ℂ)^2 * D) +
      star (x + ((-l : ℝ) : ℂ) * y) *
        (A + ((-l : ℝ) : ℂ) * (B - A - D) + ((-l : ℝ) : ℂ)^2 * D) =
    ((2 : ℝ) : ℂ) * (star x * A) + ((2 * l ^ 2 : ℝ) : ℂ) *
      (star y * B - star y * A - star y * D + star x * D) := by
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  simpa only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re] using congrArg Complex.re h

private def deltaRate (α : ℝ) (m : ℕ) (a b d : Coeff) : ℝ :=
  ∑' k, (pairing α m d b k - pairing α m d a k)

/-- Polarization separates the only pairing in which two errors
act on the higher derivatives of the fixed solution. -/
private theorem polar_rate (hα : 1 < α) (hu : α ≤ 2)
    (ha : Synthesis.Moments a) (hb : Synthesis.Moments b) (hd : Synthesis.Moments d)
    (he : ∀ k, d k = b k - a k) (m : ℕ) (l : ℝ) :
    energyRate α m (plus a d l) + energyRate α m (plus a d (-l)) =
      2 * energyRate α m a + 2 * l ^ 2 *
        (deltaRate α m a b d - energyRate α m d + ∑' k, pairing α m a d k) := by
  have hsum (c : Coeff) (hc : Synthesis.Moments c) :
      HasSum (pairing α m c c) (energyRate α m c) := pairing_hasSum hα hu hc hc m
  have hD : HasSum (fun k => pairing α m d b k - pairing α m d a k)
      (deltaRate α m a b d) := ((pairing_hasSum hα hu hd hb m).summable.sub
        (pairing_hasSum hα hu hd ha m).summable).hasSum
  have hR := ((hsum a ha).mul_left 2).add
    (((hD.sub (hsum d hd)).add (pairing_hasSum hα hu ha hd m)).mul_left (2*l^2))
  refine ((hsum _ (plus_moments ha hd l)).add
    (hsum _ (plus_moments ha hd (-l)))).unique (hR.congr_fun ?_)
  intro k
  simp only [pairing, rhs_plus hα hu ha hb hd he, plus]
  linarith only [congrArg (fun r => 2 * hsWeight m k * r)
    (polar_identity (a k) (d k) (rhs α a a k) (rhs α b b k) (rhs α d d k) l)]

private theorem cubic_majorant (hα : 1 < α) (hu : α ≤ 2) (hm : 4 ≤ m)
    (ha : Synthesis.Moments a) (sa : Synthesis.Symmetric a)
    {M : ℝ} (he : hsEnergy m a ≤ M) :
    |energyRate α m a| ≤ 4 ^ m * (Wiener.embedding * Real.sqrt M) * hsEnergy m a := by
  refine (abs_energyRate_le hα hu m ha sa).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (energy_nonneg _ _)
  exact (control_le hα hu hm ha).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) Wiener.embedding_pos.le)

private theorem cross_majorant (hα : 1 < α) (hu : α ≤ 2) (hm : 4 ≤ m)
    (ha : Synthesis.Moments a) (hd : Synthesis.Moments d)
    {M : ℝ} (hw : (∑' k, Decay.weight k ^ (2*m) * ‖a k‖) ≤ M) :
    |∑' k, pairing α m a d k| ≤ 2 * M * Wiener.embedding ^ 2 * hsEnergy m d := by
  rw [← Real.norm_eq_abs]
  have hp := (pairing_hasSum hα hu ha hd m).norm_le_of_bounded
    (((ha (2*m)).hasSum.mul_left 2).mul_right (control α d ^ 2))
    (pairing_majorant hα hu hd a m)
  have hM : 0 ≤ M := (tsum_nonneg fun k => mul_nonneg
    (pow_nonneg (Decay.weight_pos k).le (2*m)) (norm_nonneg (a k))).trans hw
  have hc := pow_le_pow_left₀ (control_nonneg α d) (control_le hα hu hm hd) 2
  rw [mul_pow, Real.sq_sqrt (energy_nonneg m d)] at hc
  rw [mul_assoc (2*M)]
  exact hp.trans (mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hc
    (sq_nonneg _) (by positivity))

private theorem zero_of_energy_eq_zero (hd : Synthesis.Moments d)
    (he : hsEnergy m d = 0) : d = 0 := by
  funext k
  have hk : hsWeight m k * ‖d k‖ ^ 2 ≤ 0 := he ▸
    ((Rate.summable_hs m hd).le_tsum k fun p _ => mul_nonneg
      (weight_pos m p).le (sq_nonneg _))
  by_contra hz
  exact (mul_pos (weight_pos m k) (pow_pos (norm_pos_iff.mpr hz) 2)).not_ge hk

private theorem polar_bound {E l p q a d y z K F G : ℝ}
    (hE : 0 < E) (hl : l ^ 2 * E = 1)
    (hp : |p| ≤ K) (hq : |q| ≤ K) (ha : |a| ≤ K) (hd : d ≤ F * E)
    (hz : |z| ≤ G * E) (hr : p + q = 2 * a + 2 * l ^ 2 * (y - d + z)) :
    y ≤ (2 * K + F + G) * E := by
  have hub : p + q - 2 * a ≤ 4 * K := by
    linarith only [(abs_le.mp hp).2, (abs_le.mp hq).2, (abs_le.mp ha).1]
  have heq : (p + q - 2 * a) * E = 2 * (y - d + z) := by
    rw [hr, add_sub_cancel_left]
    calc
      _ = (l ^ 2 * E) * (2 * (y - d + z)) := by ring
      _ = _ := by rw [hl, one_mul]
  linarith only [mul_le_mul_of_nonneg_right hub hE.le, heq, hd, (abs_le.mp hz).1]

private def cost (m : ℕ) (M : ℝ) : ℝ :=
  let B := 2 * (M + 1)
  2 * (4 ^ m * (Wiener.embedding * Real.sqrt B) * B) +
    4 ^ m * Wiener.embedding + 2 * M * Wiener.embedding ^ 2

private theorem cost_nonneg (m : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ cost m M := by
  have := Wiener.embedding_pos
  unfold cost
  dsimp only
  positivity

private theorem deltaRate_le (hα : 1 < α) (hu : α ≤ 2) (hm : 4 ≤ m)
    (ha : Synthesis.Moments a) (hb : Synthesis.Moments b) (hd : Synthesis.Moments d)
    (sa : Synthesis.Symmetric a) (sd : Synthesis.Symmetric d)
    (he : ∀ k, d k = b k - a k) {M : ℝ} (hM : 0 ≤ M)
    (he₁ : hsEnergy m a ≤ M) (hw : (∑' k, Decay.weight k ^ (2*m) * ‖a k‖) ≤ M)
    (he₂ : hsEnergy m d ≤ 1) :
    deltaRate α m a b d ≤ cost m M * hsEnergy m d := by
  rcases (energy_nonneg m d).eq_or_lt with hz|hpos
  · have heq := zero_of_energy_eq_zero hd hz.symm
    rw [← hz, heq]
    simp [deltaRate, pairing]
  let B := 2 * (M + 1)
  let K := 4 ^ m * (Wiener.embedding * Real.sqrt B) * B
  have hK {c : Coeff} (hc : Synthesis.Moments c) (sc : Synthesis.Symmetric c)
      (hE : hsEnergy m c ≤ B) : |energyRate α m c| ≤ K :=
    (cubic_majorant hα hu hm hc sc hE).trans (mul_le_mul_of_nonneg_left hE
      (by have := Wiener.embedding_pos; positivity))
  let l := (Real.sqrt (hsEnergy m d))⁻¹
  have hl : l ^ 2 * hsEnergy m d = 1 := by
    unfold l
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hplus {r : ℝ} (hr : r ^ 2 * hsEnergy m d = 1) :
      |energyRate α m (plus a d r)| ≤ K := by
    refine hK (plus_moments ha hd r) (plus_symm sa sd r) ((plus_energy m ha hd r).trans ?_)
    rw [hr]
    exact mul_le_mul_of_nonneg_left (add_le_add_left he₁ _) (by norm_num)
  have hd' := cubic_majorant hα hu hm hd sd he₂
  rw [Real.sqrt_one, mul_one] at hd'
  exact polar_bound hpos hl (hplus hl) (hplus (by rw [neg_sq, hl]))
    (hK ha sa (by unfold B; linarith only [hM, he₁])) ((le_abs_self _).trans hd')
    (cross_majorant hα hu hm ha hd hw) (polar_rate hα hu ha hb hd he m l)

/-- Squared inhomogeneous Sobolev distance. In all results below both
arguments are smooth periodic fields, so this series always converges. -/
def sqDist (m : ℕ) (f g : Field) : ℝ :=
  hsEnergy m (fourier g - fourier f)

theorem sub_moments (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    Synthesis.Moments (fourier g - fourier f) := by
  have he : SmoothPeriodic (fun x => g x - f x) :=
    ⟨hg.1.sub hf.1, fun x k => by dsimp only; rw [hg.2 x k, hf.2 x k]⟩
  have hs := Synthesis.moments he
  rw [show fourier (fun x => g x - f x) = fourier g - fourier f from
    funext (Parseval.fourier_sub hg.1.continuous hf.1.continuous)] at hs
  exact hs

theorem dist_mono {i j : ℕ} (hij : i ≤ j) (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    sqDist i f g ≤ sqDist j f g :=
  energy_mono hij (sub_moments hf hg)

theorem dist_nonneg (m : ℕ) (f g : Field) : 0 ≤ sqDist m f g :=
  energy_nonneg m _

theorem energy_le_add_dist (m : ℕ) (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    hsEnergy m (fourier g) ≤ 2 * (hsEnergy m (fourier f) + sqDist m f g) := by
  have he := plus_energy m (Synthesis.moments hf) (sub_moments hf hg) 1
  have heq : plus (fourier f) (fourier g - fourier f) 1 = fourier g := by
    funext k
    simp [plus]
  rwa [heq, one_pow, one_mul] at he

open UniformDecay

private theorem reg (h : Solves α f S θ u) : Regular S θ :=
  ⟨h.positive, h.smooth, h.periodic⟩

private theorem diff_bound (h : Solves α f S θ u) (j : Solves α g S ψ v) (n : ℕ) :
    ∃ B : Mode → ℝ, Summable B ∧ ∀ k, ∀ t ∈ Icc 0 S,
      Decay.weight k ^ n * ‖(fourier (ψ t) - fourier (θ t)) k‖ ≤ B k := by
  obtain ⟨B, hB, hb⟩ := (reg h).bound n
  obtain ⟨C, hC, hc⟩ := (reg j).bound n
  refine ⟨_, hC.add hB, fun k t ht => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg (Decay.weight_pos k).le n)).trans ?_
  rw [mul_add]
  exact add_le_add (hc k t ht) (hb k t ht)

private theorem control_bound (hα : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 S, control α (fourier (θ t)) ≤ C := by
  obtain ⟨C, hc⟩ := Wiener.bounded hα hu (reg h)
  exact ⟨C, fun t ht => (Wiener.tsum_eq hα hu (Lifetime.slice h ht)).trans_le (hc t ht)⟩

private theorem dist_deriv (hα : 1 < α) (hu : α ≤ 2)
    (h : Solves α f S θ u) (j : Solves α g S ψ v) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => sqDist m (θ r) (ψ r))
      (deltaRate α m (fourier (θ t)) (fourier (ψ t)) (fourier (ψ t) - fourier (θ t)))
      (Icc 0 S) t := by
  let d := fun s => fourier (ψ s) - fourier (θ s)
  obtain ⟨B, hB, hb⟩ := diff_bound h j (2*m)
  obtain ⟨C, hc⟩ := control_bound hα hu h
  obtain ⟨D, hd⟩ := control_bound hα hu j
  have hpair {k : Mode} {s P : ℝ} (hs : s ∈ Icc 0 S) (a : Coeff)
      (ha : Synthesis.Moments a) (hp : control α a ≤ P) :
      ‖pairing α m (d s) a k‖ ≤ 2 * B k * P ^ 2 := by
    refine (pairing_majorant hα hu ha (d s) m k).trans ?_
    have hB' : 0 ≤ B k := (mul_nonneg (pow_nonneg (Decay.weight_pos k).le _)
      (norm_nonneg _)).trans (hb k s hs)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb k s hs) (by norm_num))
      (pow_le_pow_left₀ (control_nonneg _ _) hp 2) (sq_nonneg _) (by positivity)
  refine deriv_tsum_closed (F := fun s k => hsWeight m k * ‖d s k‖ ^ 2)
    (D := fun s k => pairing α m (d s) (fourier (ψ s)) k -
      pairing α m (d s) (fourier (θ s)) k)
    (fun _ hs => Rate.summable_hs m (sub_moments (Lifetime.slice h hs) (Lifetime.slice j hs)))
    ?_ (((hB.mul_left 2).mul_right (D ^ 2)).add ((hB.mul_left 2).mul_right (C ^ 2))) ?_ ht
  · intro k s hs
    have H := (j.coeff_ode hs k).sub (h.coeff_ode hs k)
    refine (H.norm_sq.const_mul (hsWeight m k)).congr_deriv ?_
    simp only [pairing, d, Pi.sub_apply, Complex.inner, Complex.star_def, sub_mul, Complex.sub_re]
    rw [mul_comm (rhs α (fourier (ψ s)) _ k), mul_comm (rhs α (fourier (θ s)) _ k)]
    ring
  · intro k s hs
    exact (norm_sub_le _ _).trans (add_le_add
      (hpair hs _ (Synthesis.moments (Lifetime.slice j hs)) (hd s hs))
      (hpair hs _ (Synthesis.moments (Lifetime.slice h hs)) (hc s hs)))

theorem dist_continuous (hα : 1 < α) (hu : α ≤ 2)
    (h : Solves α f S θ u) (j : Solves α g S ψ v) (m : ℕ) :
    ContinuousOn (fun r => sqDist m (θ r) (ψ r)) (Icc 0 S) :=
  fun _ ht => (dist_deriv hα hu h j m ht).continuousWithinAt

private theorem reference_bound (h : Solves α f S θ u) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 S, hsEnergy m (fourier (θ t)) ≤ M ∧
      (∑' k, Decay.weight k ^ (2*m) * ‖fourier (θ t) k‖) ≤ M := by
  obtain ⟨x, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.positive.le)
    (h.hs_continuous m)
  obtain ⟨B, hB, hb⟩ := (reg h).bound (2*m)
  refine ⟨max (hsEnergy m (fourier (θ x))) (∑' k, B k),
    le_max_of_le_left (energy_nonneg _ _), fun t ht => ⟨le_max_of_le_left (hm ht), ?_⟩⟩
  exact le_max_of_le_right ((Synthesis.moments (Lifetime.slice h ht) (2*m)).tsum_le_tsum
    (fun k => hb k t ht) hB)

private theorem short_gronwall {E : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hR : R ≤ S) (hE : 0 ≤ E 0) (hc : ContinuousOn E (Icc 0 R))
    (hd : ∀ t ∈ Ioo 0 R, E t < 1 → ∃ d, HasDerivAt E d t ∧ d ≤ C * E t)
    (hi : E 0 * Real.exp (S * C) < 1) :
    ∀ t ∈ Icc 0 R, E t ≤ E 0 * Real.exp (S * C) := by
  have hstep (t : ℝ) (ht : t ∈ Icc 0 R) (hu : ∀ s ∈ Ioo 0 t, E s < 1) :
      E t ≤ E 0 * Real.exp (S * C) := by
    have H := Lifetime.gronwall ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
      (continuousOn_const (c := C)) (fun s hs =>
        hd s ⟨hs.1, hs.2.trans_le ht.2⟩ (hu s hs))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (ht.2.trans hR) hC)) hE)
  have hsmall (x : ℝ) (hx : x ∈ Icc 0 R) : E x < 1 := by
    by_contra! h
    have hk : IsCompact {z ∈ Icc 0 R | 1 ≤ E z} :=
      isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.isClosed_le continuousOn_const hc) fun _ hz => hz.1
    obtain ⟨r, hr, hleast⟩ := hk.exists_isLeast ⟨x, hx, h⟩
    refine hr.2.not_gt ((hstep r hr.1 ?_).trans_lt hi)
    intro s hs
    exact lt_of_not_ge fun hu => hs.2.not_ge (hleast
      ⟨⟨hs.1.le, hs.2.le.trans hr.1.2⟩, hu⟩)
  exact fun t ht => hstep t ht fun s hs =>
    hsmall s ⟨hs.1.le, hs.2.le.trans ht.2⟩

/-- Conditional on existence to a common time, the error in each Hᵐ
obeys a same-order estimate relative to a fixed smooth solution.
The factor is independent of the second solution and its lifetime.
It may depend on higher derivatives of the reference solution. -/
theorem relative (hα : 1 < α) (hu : α ≤ 2) (hm : 4 ≤ m)
    (h : Solves α f S θ u) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {g : Field} {R : ℝ} {ψ : Path} {v : Velocity},
      R ≤ S → Solves α g R ψ v → sqDist m f g * A < 1 →
        ∀ t ∈ Icc 0 R, sqDist m (θ t) (ψ t) ≤ sqDist m f g * A := by
  obtain ⟨M, hM, hb⟩ := reference_bound h m
  let C := cost m M
  have hC : 0 ≤ C := cost_nonneg m hM
  refine ⟨Real.exp (S * C), Real.one_le_exp_iff.mpr (mul_nonneg h.positive.le hC), ?_⟩
  intro g R ψ v hR j hi
  have hr := Lifetime.restrict h j.positive hR
  let E := fun t => sqDist m (θ t) (ψ t)
  have heq : E 0 = sqDist m f g := by simp only [E, h.initial, j.initial]
  rw [← heq] at hi ⊢
  refine short_gronwall hC hR (dist_nonneg m _ _) (dist_continuous hα hu hr j m) ?_ hi
  intro t ht he
  have ht' := Ioo_subset_Icc_self ht
  have hf := Lifetime.slice hr ht'
  have hg := Lifetime.slice j ht'
  have hbt := hb t (Icc_subset_Icc_right hR ht')
  have sd : Synthesis.Symmetric (fourier (ψ t) - fourier (θ t)) := by
    intro k
    simp only [Pi.sub_apply, map_sub, Synthesis.fourier_symmetric (ψ t) k,
      Synthesis.fourier_symmetric (θ t) k]
  exact ⟨_, (dist_deriv hα hu hr j m ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2),
    deltaRate_le hα hu hm (Synthesis.moments hf) (Synthesis.moments hg)
      (sub_moments hf hg) (Synthesis.fourier_symmetric _) sd (fun _ => rfl)
      hM hbt.1 hbt.2 he.le⟩

end GsqgSingular.SmoothStability
