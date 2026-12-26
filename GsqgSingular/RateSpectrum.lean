/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RateSum
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A closed computation on six Fourier modes

Take a low input pair ±p of unit amplitude and two high pairs ±q and ±r
of common amplitude b, with p+q+r=0. The derivative of the squared Sobolev
norm is exactly four copies of the cyclic coefficient times b².
All sums are evaluated on the full Fourier lattice.
-/

noncomputable section
namespace GsqgSingular.RateExample
open Galerkin

/-- Indicator of a frequency and its negative. -/
def spike (p k : Mode) : ℝ := if k = p ∨ k = -p then 1 else 0

def amplitude (p q r : Mode) (b : ℝ) (k : Mode) : ℝ :=
  spike p k + b * spike q k + b * spike r k

def coefficients (p q r : Mode) (b : ℝ) (k : Mode) : ℂ := amplitude p q r b k

variable {α b : ℝ} {m : ℕ} {p q r : Mode}

theorem spike_neg (p k : Mode) : spike p (-k) = spike p k := by
  simp only [spike, neg_eq_iff_eq_neg, neg_neg, or_comm]

theorem spike_nonneg (p k : Mode) : 0 ≤ spike p k := by
  unfold spike; split <;> norm_num

theorem spike_sq (p k : Mode) : spike p k ^ 2 = spike p k := by
  unfold spike; split <;> norm_num

theorem wedge_zero {l x y : Mode} (hx : x = l ∨ x = -l) (hy : y = l ∨ y = -l) :
    wedge x y = 0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp only [wedge, Prod.fst_neg, Prod.snd_neg, Int.cast_neg] <;> ring

theorem spike_disjoint (hpq : wedge p q ≠ 0) (k : Mode) :
    spike p k * spike q k = 0 := by
  unfold spike
  split
  next hx =>
    split
    next hy =>
      exfalso
      apply hpq
      apply wedge_zero (l := k)
      · exact hx.imp Eq.symm (fun e => by rw [e, neg_neg])
      · exact hy.imp Eq.symm (fun e => by rw [e, neg_neg])
    next => simp
  next => simp

theorem moments (p q r : Mode) (b : ℝ) :
    Synthesis.Moments (coefficients p q r b) := by
  intro n
  refine summable_of_ne_finset_zero (s := {p,-p,q,-q,r,-r}) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [coefficients, amplitude, spike, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1,
    hk.2.2.2.2.1, hk.2.2.2.2.2]

theorem symmetric (p q r : Mode) (b : ℝ) :
    Synthesis.Symmetric (coefficients p q r b) := by
  intro k
  simp only [coefficients, Complex.conj_ofReal, amplitude, spike_neg]

theorem norm_coefficients (p q r : Mode) (hb : 0 ≤ b) (k : Mode) :
    ‖coefficients p q r b k‖ = amplitude p q r b k := by
  have h : 0 ≤ amplitude p q r b k :=
    add_nonneg (add_nonneg (spike_nonneg p k) (mul_nonneg hb (spike_nonneg q k)))
      (mul_nonneg hb (spike_nonneg r k))
  rw [coefficients, Complex.norm_real, Real.norm_of_nonneg h]

/-- Squaring the amplitudes produces no cross terms. -/
theorem amplitude_sq (h : p+q+r=0) (hw : wedge p q ≠ 0) (b : ℝ) (k : Mode) :
    amplitude p q r b k ^ 2 = amplitude p q r (b^2) k := by
  have h' : q + r + p = 0 := by rwa [add_comm _ p, ← add_assoc]
  have hqr : wedge q r ≠ 0 := by rwa [Triad.wedge_rot h]
  have hrp : wedge r p ≠ 0 := by rwa [Triad.wedge_rot h']
  unfold amplitude
  linear_combination spike_sq p k + b^2 * spike_sq q k + b^2 * spike_sq r k +
    2*b * spike_disjoint hw k + 2*b * spike_disjoint hrp k +
    2*b^2 * spike_disjoint hqr k

private theorem spike_sum (w : Mode → ℝ) (he : ∀ k, w (-k) = w k) (hp : p ≠ 0) :
    HasSum (fun k => w k * spike p k) (2 * w p) := by
  rw [two_mul]
  have hp' : -p ≠ p := fun e => hp (neg_eq_self.mp e)
  refine ((hasSum_ite_eq p (w p)).add (hasSum_ite_eq (-p) (w p))).congr_fun ?_
  intro k
  by_cases hk : k = p
  · subst k; simp [spike, hp'.symm]
  by_cases hk' : k = -p
  · subst k; simp [spike, hp', he]
  simp [spike, hk, hk']

private theorem amplitude_sum (w : Mode → ℝ) (he : ∀ k, w (-k) = w k)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (b : ℝ) :
    HasSum (fun k => w k * amplitude p q r b k) (2 * (w p + b * (w q + w r))) := by
  rw [show 2 * (w p + b * (w q + w r)) = 2 * w p + b * (2 * w q) + b * (2 * w r) by ring]
  refine (((spike_sum w he hp).add ((spike_sum w he hq).mul_left b)).add
    ((spike_sum w he hr).mul_left b)).congr_fun ?_
  intro k
  unfold amplitude
  ring

theorem control_eq (α : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hb : 0 ≤ b) :
    control α (coefficients p q r b) =
      2 * (freq p ^ α + b * (freq q ^ α + freq r ^ α)) := by
  simp only [Galerkin.control, norm_coefficients _ _ _ hb]
  exact (amplitude_sum (fun k => freq k ^ α) (by intro k; rw [freq_neg]) hp hq hr b).tsum_eq

theorem energy_eq (m : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hb : 0 ≤ b)
    (h : p+q+r=0) (hw : wedge p q ≠ 0) :
    hsEnergy m (coefficients p q r b) =
      2 * (hsWeight m p + b^2 * (hsWeight m q + hsWeight m r)) := by
  simp only [hsEnergy, norm_coefficients _ _ _ hb, amplitude_sq h hw]
  exact (amplitude_sum (hsWeight m) (by intro k; simp only [hsWeight, freq_neg])
    hp hq hr (b^2)).tsum_eq

private theorem repeat_left (α : ℝ) (m : ℕ) (l x y z : Mode) :
    cycle α m x y z * spike l x * spike l y = 0 := by
  unfold spike
  split
  next hx =>
    split
    next hy => simp only [cycle, wedge_zero hx hy, zero_mul]
    next => simp
  next => simp

private theorem repeat_right (α : ℝ) (m : ℕ) (l : Mode) {x y z : Mode} (h : x+y+z=0) :
    cycle α m x y z * spike l y * spike l z = 0 := by
  rw [Triad.cycle_rot α m h]
  exact repeat_left α m l y z x

private theorem repeat_outer (α : ℝ) (m : ℕ) (l : Mode) {x y z : Mode} (h : x+y+z=0) :
    cycle α m x y z * spike l x * spike l z = 0 := by
  rw [Triad.cycle_swap]
  exact repeat_right α m l (by rwa [add_comm y x])

private def slot (α : ℝ) (m : ℕ) (p q r : Mode) (b : ℝ) (x y z : Mode) :=
  cycle α m x y z * (spike p x * spike q y * spike r z) * b^2

private theorem neg_cycle (α : ℝ) (m : ℕ) (x y z : Mode) :
    cycle α m (-x) (-y) (-z) = cycle α m x y z := by
  simp only [cycle, hsWeight, freq_neg, Constant.symbol_neg]
  simp only [wedge, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_mul_neg]

private theorem mixed_zero (h : p+q+r=0) (hp : p ≠ 0) (hq : q ≠ 0) :
    spike r (Rate.third p (-q)) = 0 := by
  rw [spike, eq_neg_of_add_eq_zero_right h, Rate.third, sub_neg_eq_add, neg_neg, neg_add]
  apply ite_eq_right
  rintro (he | he)
  · exact hq (neg_eq_self.mp (add_left_cancel he.symm))
  · exact hp (neg_eq_self.mp (add_right_cancel he))

private theorem slot_sum (α : ℝ) (m : ℕ) (b : ℝ) (h : p+q+r=0)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    HasSum (fun x : Mode × Mode => slot α m p q r b x.1 x.2 (Rate.third x.1 x.2))
      (2 * (cycle α m p q r * b^2)) := by
  let c := cycle α m p q r * b^2
  have hr : Rate.third p q = r := by rw [Rate.third, eq_neg_of_add_eq_zero_right h]; abel
  have hn : Rate.third (-p) (-q) = -r := by rw [Rate.third, eq_neg_of_add_eq_zero_right h]; abel
  have hm := mixed_zero h hp hq
  have hm' : spike r (Rate.third (-p) q) = 0 := by
    rw [show Rate.third (-p) q = -Rate.third p (-q) by unfold Rate.third; abel, spike_neg]
    exact hm
  have hp' : -p ≠ p := fun e => hp (neg_eq_self.mp e)
  have hq' : -q ≠ q := fun e => hq (neg_eq_self.mp e)
  rw [two_mul]
  refine ((hasSum_ite_eq (p,q) c).add (hasSum_ite_eq (-p,-q) c)).congr_fun ?_
  rintro ⟨x,y⟩
  simp only [slot, Prod.mk.injEq]
  by_cases hx : x = p ∨ x = -p
  · by_cases hy : y = q ∨ y = -q
    · rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst x <;> subst y
      · simp [hr, spike, hp'.symm, c]
      · simp [hm, hp'.symm, hq']
      · simp [hm', hp', hq'.symm]
      · simp [hn, spike, hp', neg_cycle, c]
    · push Not at hy
      simp [spike, hy.1, hy.2]
  · push Not at hx
    simp [spike, hx.1, hx.2]

set_option maxHeartbeats 1000000 in
private theorem polynomial (c b X Y Z U V W A B D : ℝ)
    (hXU : c*X*U=0) (hYV : c*Y*V=0) (hZW : c*Z*W=0)
    (hXA : c*X*A=0) (hYB : c*Y*B=0) (hZD : c*Z*D=0)
    (hUA : c*U*A=0) (hVB : c*V*B=0) (hWD : c*W*D=0) :
    c * ((X+b*Y+b*Z) * (U+b*V+b*W) * (A+b*B+b*D)) =
      c * (X*V*D) * b^2 + c * (U*Y*D) * b^2 + c * (U*B*Z) * b^2 +
      c * (A*V*Z) * b^2 + c * (A*Y*W) * b^2 + c * (X*B*W) * b^2 := by
  linear_combination
    (A+b*B+b*D) * hXU + b^2 * (A+b*B+b*D) * hYV + b^2 * (A+b*B+b*D) * hZW +
    b*(V+W) * hXA + b^2*(U+b*W) * hYB + b^2*(U+b*V) * hZD +
    b*(Y+Z) * hUA + b^2*(X+b*Z) * hVB + b^2*(X+b*Y) * hWD

private theorem expand (α : ℝ) (m : ℕ) (p q r : Mode) (b : ℝ)
    {x y z : Mode} (h : x+y+z=0) :
    let a := coefficients p q r b
    let F := slot α m p q r b
    cycle α m x y z * (a x * a y * a z).re =
      F x y z + F y x z + F y z x + F z y x + F z x y + F x z y := by
  have h' : y+z+x=0 := by rwa [add_comm _ x, ← add_assoc]
  have hr := Triad.cycle_rot α m h
  have hr' := Triad.cycle_rot α m h'
  simp only [coefficients, ← Complex.ofReal_mul, Complex.ofReal_re, amplitude, slot]
  rw [Triad.cycle_swap α m y x z, Triad.cycle_swap α m z y x,
    Triad.cycle_swap α m x z y, ← hr', ← hr]
  exact polynomial _ _ _ _ _ _ _ _ _ _ _
    (repeat_left α m p x y z) (repeat_left α m q x y z) (repeat_left α m r x y z)
    (repeat_outer α m p h) (repeat_outer α m q h) (repeat_outer α m r h)
    (repeat_right α m p h) (repeat_right α m q h) (repeat_right α m r h)

/-- Exact initial Fourier energy rate, with no restriction on the
amplitudes or the relative lengths of the waves. -/
theorem rate_eq (hu : α ≤ 2) (m : ℕ) (b : ℝ) (h : p+q+r=0) (hp : p ≠ 0) (hq : q ≠ 0) :
    energyRate α m (coefficients p q r b) = 4 * cycle α m p q r * b^2 := by
  have hx := Rate.hasSum_cycle hu m (moments p q r b) (symmetric p q r b)
  have hy := Rate.permute (F := slot α m p q r b) (slot_sum α m b h hp hq)
  have he := hx.unique (hy.congr_fun (fun x => expand α m p q r b (Rate.resonance x.1 x.2)))
  linarith only [he]

end GsqgSingular.RateExample
