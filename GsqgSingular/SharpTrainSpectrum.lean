/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RateExample
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Exact energy rate for a finite sequence of adjacent Fourier modes

The length is the number of high pairs. With J+1 high pairs the only
resonances are the J adjacent triples, their negatives and permutations.
The computation below splits off the last triple at each step. All sums
refer to the entire lattice, including the zero mode.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace GsqgSingular.SharpTrain
open Galerkin RateExample

def p : Mode := (1, 0)

def q (N j : ℕ) : Mode := ((N : ℤ) + j + 1, N)

def band (N L : ℕ) (k : Mode) : ℝ :=
  ∑ j ∈ Finset.range L, spike (q N j) k

def amp (N L : ℕ) (b : ℝ) (k : Mode) : ℝ :=
  spike p k + b * band N L k

def coeff (N L : ℕ) (b : ℝ) (k : Mode) : ℂ := amp N L b k

variable {N J L : ℕ} {b α : ℝ}

theorem p_ne : p ≠ 0 := by simp [p]

theorem q_ne (N j : ℕ) : q N j ≠ 0 := by
  intro he
  have hh := congrArg Prod.fst he
  simp only [q, Prod.fst_zero] at hh
  omega

theorem adjacent (N j : ℕ) : p + q N j = q N (j+1) := by
  ext <;> simp [p, q]
  omega

theorem band_succ (N L : ℕ) (k : Mode) :
    band N (L+1) k = band N L k + spike (q N L) k :=
  Finset.sum_range_succ _ _

theorem amp_succ (N L : ℕ) (b : ℝ) (k : Mode) :
    amp N (L+1) b k = amp N L b k + b * spike (q N L) k := by
  rw [amp, amp, band_succ, mul_add, add_assoc]

theorem symmetric (N L : ℕ) (b : ℝ) : Synthesis.Symmetric (coeff N L b) := by
  intro k
  simp only [coeff, Complex.conj_ofReal, amp, band, spike_neg]

theorem moments (N L : ℕ) (b : ℝ) : Synthesis.Moments (coeff N L b) := by
  intro n
  let s := (Finset.range L).image (q N)
  refine summable_of_ne_finset_zero (s := {p,-p} ∪ s ∪ s.image Neg.neg) ?_
  intro k hk
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have he (j : ℕ) (hj : j ∈ Finset.range L) : spike (q N j) k = 0 := by
    have hm : q N j ∈ s := Finset.mem_image_of_mem _ hj
    apply ite_eq_right
    rintro (rfl | rfl)
    · exact hk.1.2 hm
    · exact hk.2 (Finset.mem_image_of_mem _ hm)
  have hz : band N L k = 0 := Finset.sum_eq_zero he
  simp [coeff, amp, hz, spike, hk.1.1.1, hk.1.1.2]

theorem coeff_zero (N L : ℕ) (b : ℝ) : coeff N L b 0 = 0 := by
  have hz (x : Mode) (hx : x ≠ 0) : spike x 0 = 0 := by
    simp [spike, hx.symm, (neg_ne_zero.mpr hx).symm]
  simp [coeff, amp, band, hz _ p_ne, hz _ (q_ne _ _)]

theorem norm_coeff (N L : ℕ) (hb : 0 ≤ b) (k : Mode) : ‖coeff N L b k‖ = amp N L b k := by
  have hh : 0 ≤ band N L k := Finset.sum_nonneg (fun _ _ => spike_nonneg _ _)
  rw [coeff, Complex.norm_real, amp, Real.norm_of_nonneg
    (add_nonneg (spike_nonneg _ _) (mul_nonneg hb hh))]

private theorem amp_disjoint (hN : 0 < N) (L : ℕ) (b : ℝ) (k : Mode) :
    amp N L b k * spike (q N L) k = 0 := by
  have hp : wedge p (q N L) ≠ 0 := by simp [wedge, p, q, hN.ne']
  have he (j : ℕ) (hj : j ∈ Finset.range L) :
      spike (q N j) k * spike (q N L) k = 0 := by
    apply spike_disjoint
    have hw : wedge (q N j) (q N L) = ((j : ℝ) - L) * N := by
      simp only [q, wedge, Int.cast_add, Int.cast_natCast, Int.cast_one]
      ring
    rw [hw]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_range.mp hj).ne))
      (by positivity)
  rw [amp, add_mul, spike_disjoint hp, zero_add, mul_assoc, band, Finset.sum_mul,
    Finset.sum_eq_zero he, mul_zero]

theorem amp_sq (hN : 0 < N) (L : ℕ) (b : ℝ) (k : Mode) :
    amp N L b k ^ 2 = amp N L (b^2) k := by
  induction L with
  | zero => simp [amp, band, spike_sq]
  | succ L ih =>
    rw [amp_succ, amp_succ, add_sq, ih, mul_pow, spike_sq,
      show 2 * amp N L b k * (b * spike (q N L) k) =
        2 * b * (amp N L b k * spike (q N L) k) by ring, amp_disjoint hN]
    ring

private theorem spike_sum (w : Mode → ℝ) (he : ∀ k, w (-k) = w k) {x : Mode} (hx : x ≠ 0) :
    HasSum (fun k => w k * spike x k) (2 * w x) := by
  rw [two_mul]
  have hn : -x ≠ x := fun e => hx (neg_eq_self.mp e)
  refine ((hasSum_ite_eq x (w x)).add (hasSum_ite_eq (-x) (w x))).congr_fun ?_
  intro k
  by_cases hk : k = x
  · subst k; simp [spike, hn.symm]
  by_cases hk' : k = -x
  · subst k; simp [spike, hn, he]
  simp [spike, hk, hk']

private theorem amp_sum (w : Mode → ℝ) (he : ∀ k, w (-k) = w k) (N L : ℕ) (b : ℝ) :
    HasSum (fun k => w k * amp N L b k)
      (2 * (w p + ∑ j ∈ Finset.range L, b * w (q N j))) := by
  induction L with
  | zero => simpa [amp, band] using spike_sum w he p_ne
  | succ L ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add,
      show 2 * (b * w (q N L)) = b * (2 * w (q N L)) by ring]
    refine (ih.add ((spike_sum w he (q_ne N L)).mul_left b)).congr_fun ?_
    intro k
    rw [amp_succ]
    ring

theorem control_eq (α : ℝ) (N L : ℕ) (hb : 0 ≤ b) :
    control α (coeff N L b) =
      2 * (1 + ∑ j ∈ Finset.range L, b * freq (q N j) ^ α) := by
  have hp : freq p = 1 := by simp [p, freq]
  have h := (amp_sum (fun k => freq k ^ α) (by intro k; rw [freq_neg]) N L b).tsum_eq
  simpa only [Galerkin.control, norm_coeff N L hb, hp, Real.one_rpow] using h

theorem energy_eq (m : ℕ) (hN : 0 < N) (L : ℕ) (hb : 0 ≤ b) :
    hsEnergy m (coeff N L b) =
      2 * (2^m + ∑ j ∈ Finset.range L, b^2 * hsWeight m (q N j)) := by
  have hp : hsWeight m p = 2^m := by simp [hsWeight, p, freq, one_add_one_eq_two]
  have h := (amp_sum (hsWeight m) (by intro k; simp only [hsWeight, freq_neg]) N L (b^2)).tsum_eq
  simpa only [hsEnergy, norm_coeff N L hb, amp_sq hN, hp] using h

/- A coarse necessary support condition. -/
private def fits (N : ℕ) (k : Mode) : Prop :=
  (k.2 = 0 ∧ (k.1 = 1 ∨ k.1 = -1)) ∨ k.2 = (N:ℤ) ∨ k.2 = -(N:ℤ)

private theorem outside {k : Mode} (h : ¬ fits N k) :
    spike p k = 0 ∧ ∀ j, spike (q N j) k = 0 := by
  constructor
  · apply ite_eq_right
    rintro (rfl | rfl) <;> apply h <;> simp [p, fits]
  · intro j
    apply ite_eq_right
    rintro (rfl | rfl) <;> apply h <;> simp [q, fits]

private theorem outside_zero {k : Mode} (h : ¬ fits N k) (L : ℕ) (b : ℝ) :
    amp N L b k = 0 := by simp [amp, band, (outside h).1, (outside h).2]

private def pair (N j : ℕ) (b : ℝ) (k : Mode) : ℝ :=
  spike p k + b * spike (q N j) k

private theorem pair_zero (hN : 0 < N) (j : ℕ) (b : ℝ) {x y z : Mode} (h : x+y+z=0) :
    pair N j b x * pair N j b y * pair N j b z = 0 := by
  have hmem (k : Mode) (hk : pair N j b k ≠ 0) :
      k = p ∨ k = -p ∨ k = q N j ∨ k = -q N j := by
    by_contra! hh
    exact hk (by simp [pair, spike, hh.1, hh.2.1, hh.2.2.1, hh.2.2.2])
  by_contra hh
  obtain ⟨hxy,hz⟩ := mul_ne_zero_iff.mp hh
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hxy
  have ha := hmem x hx
  have hb := hmem y hy
  have hc := hmem z hz
  simp only [p, q, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    Prod.fst_zero, Prod.snd_zero] at h ha hb hc
  omega

private theorem far_zero (hN : 0 < N) {x y z : Mode} (h : x+y+z=0)
    (hx : spike (q N (J+1)) x ≠ 0) (hz : fits N z) : band N J y = 0 := by
  have ha : x = q N (J+1) ∨ x = -q N (J+1) := by
    by_contra hh
    exact hx (ite_eq_right hh)
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  apply ite_eq_right
  intro hb
  simp only [q, fits, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    Prod.fst_zero, Prod.snd_zero, Nat.cast_add, Nat.cast_one] at h ha hb hz
  omega

private theorem self_zero (hN : 0 < N) {x : Mode}
    (hx : spike (q N (J+1)) x ≠ 0) : band N J x = 0 := by
  have ha : x = q N (J+1) ∨ x = -q N (J+1) := by
    by_contra hh
    exact hx (ite_eq_right hh)
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  apply ite_eq_right
  intro hb
  simp only [q, Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, Nat.cast_add, Nat.cast_one] at ha hb
  omega

private theorem edge_split (hN : 0 < N) (J : ℕ) (b : ℝ) {x y z : Mode} (h : x+y+z=0) :
    let a := amp N (J+2) b
    let a' := amp N (J+1) b
    let e := amplitude p (q N J) (-(q N (J+1))) b
    a x * a y * a z = a' x * a' y * a' z + e x * e y * e z := by
  have he (k : Mode) : amplitude p (q N J) (-(q N (J+1))) b k =
      pair N J b k + b * spike (q N (J+1)) k := by
    simp only [amplitude, pair, spike, neg_neg, or_comm]
  dsimp only
  simp only [he]
  by_cases hx : fits N x
  swap
  · simp [outside_zero hx, pair, (outside hx).1, (outside hx).2]
  by_cases hy : fits N y
  swap
  · simp [outside_zero hy, pair, (outside hy).1, (outside hy).2]
  by_cases hz : fits N z
  swap
  · simp [outside_zero hz, pair, (outside hz).1, (outside hz).2]
  have hsep :
      (spike (q N (J+1)) x = 0 ∧ spike (q N (J+1)) y = 0 ∧ spike (q N (J+1)) z = 0) ∨
      (band N J x = 0 ∧ band N J y = 0 ∧ band N J z = 0) := by
    by_cases ax : spike (q N (J+1)) x = 0
    · by_cases ay : spike (q N (J+1)) y = 0
      · by_cases az : spike (q N (J+1)) z = 0
        · exact .inl ⟨ax,ay,az⟩
        · exact .inr ⟨far_zero hN (by rwa [add_assoc,add_comm z]) az hy,
            far_zero hN (by rwa [add_comm z y,add_comm _ x,←add_assoc]) az hx, self_zero hN az⟩
      · exact .inr ⟨far_zero hN (by rwa [add_comm y x]) ay hz, self_zero hN ay,
          far_zero hN (by rwa [add_comm _ x,←add_assoc]) ay hx⟩
    · exact .inr ⟨self_zero hN ax, far_zero hN h ax hz, far_zero hN (by rwa [add_right_comm]) ax hy⟩
  have hzero := pair_zero hN J b h
  rcases hsep with ⟨ax,ay,az⟩ | ⟨ax,ay,az⟩
  · simp only [amp_succ N (J+1), ax, ay, az, mul_zero, add_zero, hzero]
  · have hsmall (k) (hk : band N J k = 0) : amp N (J+1) b k = pair N J b k := by
      rw [amp, band_succ, hk, zero_add, pair]
    simp only [amp_succ N (J+1), hsmall x ax, hsmall y ay, hsmall z az, hzero, zero_add]

def edge (α : ℝ) (m N j : ℕ) : ℝ := cycle α m p (q N j) (-(q N (j+1)))

/-- Signed rate. Every adjacent pair gives one full six-mode contribution. -/
theorem rate_eq (hu : α ≤ 2) (m : ℕ) (hN : 0 < N) (J : ℕ) (b : ℝ) :
    energyRate α m (coeff N (J+1) b) =
      ∑ j ∈ Finset.range J, 4 * edge α m N j * b^2 := by
  have hs (L : ℕ) := Rate.hasSum_cycle hu m (moments N L b) (symmetric N L b)
  induction J with
  | zero =>
    have hz := (hs 1).unique (hasSum_zero.congr_fun (fun t => by
      have hh := pair_zero hN 0 b (Rate.resonance t.1 t.2)
      simp only [coeff, ← Complex.ofReal_mul, Complex.ofReal_re]
      have he (k) : amp N 1 b k = pair N 0 b k := by simp [amp, band, pair]
      rw [he, he, he, hh, mul_zero]))
    simp
    linarith only [hz]
  | succ J ih =>
    have hh : p + q N J + -(q N (J+1)) = 0 := by rw [adjacent, add_neg_cancel]
    have he := Rate.hasSum_cycle hu m (RateExample.moments p (q N J) (-(q N (J+1))) b)
      (RateExample.symmetric _ _ _ _)
    have hz := (hs (J+2)).unique (((hs (J+1)).add he).congr_fun (fun t => by
      simp only [coeff, coefficients, ← Complex.ofReal_mul, Complex.ofReal_re,
        edge_split hN J b (Rate.resonance t.1 t.2), mul_add]))
    rw [RateExample.rate_eq hu m b hh p_ne (q_ne N J), ih] at hz
    rw [Finset.sum_range_succ]
    unfold edge at *
    linarith only [hz]

/-!
## The high-frequency limit at fixed length

All limits take N to infinity first. The symbol tends to zero along
each high ray for fixed α < 2. No uniformity in α near two is used.
-/

def scale (N : ℕ) : ℝ := (N:ℝ) ^ (-(5/2 : ℝ))

theorem scale_nonneg (N : ℕ) : 0 ≤ scale N := Real.rpow_nonneg (Nat.cast_nonneg _) _

private theorem scale_sq (N : ℕ) : scale N ^ 2 = ((N:ℝ)^5)⁻¹ := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  rw [show -(5/2:ℝ) * ↑(2:ℕ) = -↑(5:ℕ) by norm_num, Real.rpow_neg (Nat.cast_nonneg N),
    Real.rpow_natCast]

private theorem scale_mul (hN : 0 < N) : scale N * (N:ℝ)^2 = (N:ℝ)^(-(1/2:ℝ)) := by
  have hn : (0:ℝ) < N := by positivity
  rw [scale, ← Real.rpow_natCast, ← Real.rpow_add hn]
  norm_num

private theorem freq_square (N j : ℕ) :
    freq (q N j)^2 = ((N:ℝ) + j + 1)^2 + (N:ℝ)^2 := by
  simp only [q, freq_sq, Int.cast_natCast, Int.cast_add, Int.cast_one]

private theorem freq_ge (N j : ℕ) : (N:ℝ) ≤ freq (q N j) := by
  apply le_of_sq_le_sq _ (freq_nonneg _)
  rw [freq_square]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem freq_shift (N j : ℕ) : freq (q N j) ≤ freq (q N (j+1)) := by
  apply le_of_sq_le_sq _ (freq_nonneg _)
  rw [freq_square, freq_square, Nat.cast_add, Nat.cast_one]
  gcongr
  linarith

private theorem symbol_lim (hu : α < 2) (j : ℕ) :
    Tendsto (fun N => symbol α (q N j)) atTop (𝓝 0) := by
  have hf : Tendsto (fun N => freq (q N j)) atTop atTop :=
    tendsto_atTop_mono (fun N => freq_ge N j) tendsto_natCast_atTop_atTop
  simp only [symbol_eq_freq α (q_ne _ _), show α-2 = -(2-α) by ring]
  exact (tendsto_rpow_neg_atTop (sub_pos.mpr hu)).comp hf

private theorem difference_bound (ha : 1 < α) (hu : α < 2) (N j : ℕ) :
    0 ≤ (N:ℝ) * (symbol α (q N j) - symbol α (q N (j+1))) ∧
    (N:ℝ) * (symbol α (q N j) - symbol α (q N (j+1))) ≤ symbol α (q N (j+1)) := by
  have hq := freq_pos (q_ne N j)
  have hr := freq_pos (q_ne N (j+1))
  have hqr := freq_shift N j
  have hδ := sub_nonneg.mpr hu.le
  have hδ' : 2 - α ≤ 1 := by linarith
  have hg : freq (q N (j+1)) - freq (q N j) ≤ 1 := by
    have h := freq_add_le p (q N j)
    rw [adjacent, show freq p = 1 by simp [p, freq]] at h
    linarith only [h]
  rw [symbol_eq_freq _ (q_ne _ _), symbol_eq_freq _ (q_ne _ _), show α-2 = -(2-α) by ring]
  have hd := sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hq hqr (neg_nonpos.mpr hδ))
  refine ⟨mul_nonneg (by positivity) hd,
    (mul_le_mul_of_nonneg_right (freq_ge N j) hd).trans ?_⟩
  refine (radial_difference_le hδ hδ' hq hr).trans ?_
  rw [Real.rpow_neg hr.le, ← one_div]
  exact div_le_div_of_nonneg_right
    (by nlinarith only [mul_le_mul_of_nonneg_right hδ' (sub_nonneg.mpr hqr), hg])
    (Real.rpow_nonneg hr.le _)

private theorem difference_lim (ha : 1 < α) (hu : α < 2) (j : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ) * (symbol α (q N j) - symbol α (q N (j+1)))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (symbol_lim hu (j+1))
    (fun N => (difference_bound ha hu N j).1) (fun N => (difference_bound ha hu N j).2)

private theorem inverse_lim : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private def base (N j : ℕ) := 1 + freq (q N j)^2

private theorem base_lim (j : ℕ) :
    Tendsto (fun N => base N j / (N:ℝ)^2) atTop (𝓝 2) := by
  have h := ((inverse_lim.pow 2).add
    (((inverse_lim.const_mul ((j:ℝ)+1)).const_add 1).pow 2)).add_const 1
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [base, freq_square]
  have hn : (0:ℝ) < N := by positivity
  field_simp
  ring

private theorem weight_lim (j : ℕ) :
    Tendsto (fun N => hsWeight 3 (q N j) / (N:ℝ)^6) atTop (𝓝 8) := by
  have h := (base_lim j).pow 3
  norm_num at h
  refine h.congr' (Eventually.of_forall ?_)
  intro N
  rw [div_pow, ← pow_mul, show 2*3 = (6:ℕ) by rfl]
  rfl

private theorem gap_lim (j : ℕ) :
    Tendsto (fun N => (base N (j+1) - base N j) / (N:ℝ)) atTop (𝓝 2) := by
  have h := (inverse_lim.const_mul (2*(j:ℝ)+3)).const_add 2
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [base, base, freq_square, freq_square, Nat.cast_add, Nat.cast_one]
  have hn : (0:ℝ) < N := by positivity
  field_simp
  ring

private theorem weight_gap_lim (j : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ) *
      (hsWeight 3 (q N (j+1)) - hsWeight 3 (q N j)) / (N:ℝ)^6) atTop (𝓝 24) := by
  have h₁ := base_lim (j+1)
  have h₂ := base_lim j
  have h := (gap_lim j).mul (((h₁.pow 2).add (h₁.mul h₂)).add (h₂.pow 2))
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  change _ = (N:ℝ) * ((base N (j+1))^3 - (base N j)^3) / (N:ℝ)^6
  have hn : (0:ℝ) < N := by positivity
  field_simp
  ring

theorem edge_lim (ha : 1 < α) (hu : α < 2) (j : ℕ) :
    Tendsto (fun N => edge α 3 N j / (N:ℝ)^6) atTop (𝓝 24) := by
  have hp : Tendsto (fun N : ℕ => hsWeight 3 p / (N:ℝ)^6) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (show 6 ≠ (0:ℕ) by decide), mul_zero] using
      (inverse_lim.pow 6).const_mul (hsWeight 3 p)
  have h := ((weight_gap_lim j).mul ((symbol_lim hu j).const_sub 1)).sub
    (((weight_lim j).sub hp).mul (difference_lim ha hu j))
  norm_num at h
  refine h.congr' (Eventually.of_forall ?_)
  intro N
  change _ = cycle α 3 p (q N j) (-(q N (j+1))) / (N:ℝ)^6
  rw [cycle, show wedge p (q N j) = N by simp [wedge, p, q],
    show symbol α p = 1 by simp [symbol, p], Constant.symbol_neg,
    show hsWeight 3 (-(q N (j+1))) = hsWeight 3 (q N (j+1)) by simp [hsWeight, freq_neg]]
  ring

private theorem high_control_lim (hu : α ≤ 2) (j : ℕ) :
    Tendsto (fun N => scale N * freq (q N j) ^ α) atTop (𝓝 0) := by
  have hi : Tendsto (fun N : ℕ => (N:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2:ℝ))).comp tendsto_natCast_atTop_atTop
  have hh := hi.mul (base_lim j)
  rw [zero_mul] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall (fun N => mul_nonneg (scale_nonneg N)
      (Real.rpow_nonneg (freq_nonneg _) _))) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : (0:ℝ) < N := by positivity
  have hq : 1 ≤ freq (q N j) :=
    (show (1:ℝ) ≤ N by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN.ne').trans (freq_ge _ _)
  have hq' : freq (q N j) ^ α ≤ base N j := by
    refine (Real.rpow_le_rpow_of_exponent_le hq hu).trans ?_
    rw [Real.rpow_two, base]
    exact le_add_of_nonneg_left zero_le_one
  refine (mul_le_mul_of_nonneg_left hq' (scale_nonneg _)).trans_eq ?_
  rw [← scale_mul hN]
  field_simp

theorem control_lim (hu : α ≤ 2) (L : ℕ) :
    Tendsto (fun N => control α (coeff N L (scale N))) atTop (𝓝 2) := by
  have h := ((tendsto_finsetSum (Finset.range L)
    (fun j _ => high_control_lim hu j)).const_add 1).const_mul 2
  simpa only [control_eq _ _ _ (scale_nonneg _), Finset.sum_const_zero,
    add_zero, mul_one] using h

theorem energy_lim (L : ℕ) :
    Tendsto (fun N => hsEnergy 3 (coeff N L (scale N)) / (N:ℝ)) atTop (𝓝 (16 * L)) := by
  have h := (((inverse_lim.const_mul 8).add
    (tendsto_finsetSum (Finset.range L) (fun j _ => weight_lim j))).const_mul 2)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_zero, zero_add] at h
  rw [show 2*((L:ℝ)*8)=16*L by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [energy_eq _ hN _ (scale_nonneg _), scale_sq, mul_div_assoc, add_div, Finset.sum_div]
  have hn : (0:ℝ) < N := by positivity
  congr 2
  · norm_num [div_eq_mul_inv]
  · apply Finset.sum_congr rfl
    intro j _
    field_simp

theorem rate_lim (ha : 1 < α) (hu : α < 2) (J : ℕ) :
    Tendsto (fun N => energyRate α 3 (coeff N (J+1) (scale N)) / (N:ℝ))
      atTop (𝓝 (96 * J)) := by
  have h := (tendsto_finsetSum (Finset.range J)
    (fun j _ => (edge_lim ha hu j).const_mul 4))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [show (J:ℝ)*(4*24)=96*J by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [rate_eq hu.le _ hN, scale_sq, Finset.sum_div]
  have hn : (0:ℝ) < N := by positivity
  apply Finset.sum_congr rfl
  intro j _
  field_simp

/-- Fixed-length asymptotic ratio, with J adjacent edges and J+1 high pairs. -/
theorem ratio_lim (ha : 1 < α) (hu : α < 2) (J : ℕ) :
    Tendsto (fun N => let a := coeff N (J+1) (scale N);
      energyRate α 3 a / (control α a * hsEnergy 3 a))
      atTop (𝓝 (3 * J / ((J:ℝ) + 1))) := by
  have h := (rate_lim ha hu J).div ((control_lim hu.le (J+1)).mul (energy_lim (J+1)))
    (by positivity)
  rw [show 96 * (J:ℝ) / (2 * (16 * ↑(J+1))) = 3 * J / ((J:ℝ) + 1) by
    push_cast
    field_simp
    ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : (0:ℝ) < N := by positivity
  dsimp only [Pi.div_apply]
  rw [← mul_div_assoc, div_div_div_cancel_right₀ hn.ne']

/-- The threshold is passed by all sufficiently high members of a fixed length.
The length and starting frequency may depend on the exponent and threshold. -/
theorem sharp (ha : 1 < α) (hu : α < 2) {C : ℝ} (hC : C < 3) :
    ∃ J : ℕ, ∀ᶠ N in atTop, let a := coeff N (J+1) (scale N);
      0 < N ∧ 0 < control α a ∧ 0 < hsEnergy 3 a ∧
        C * control α a * hsEnergy 3 a < energyRate α 3 a := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (C/(3-C))
  have hgap : C < 3 * J / ((J:ℝ) + 1) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (sub_pos.mpr hC)).mp hJ]
  refine ⟨J, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (control_lim hu.le (J+1)).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 2)),
    (energy_lim (J+1)).eventually (lt_mem_nhds (by positivity : 0 < (16:ℝ)*↑(J+1))),
    (ratio_lim ha hu J).eventually (lt_mem_nhds hgap)] with N hN h₁ h₂ h₃
  have hn : (0:ℝ) < N := by positivity
  have he := (div_pos_iff_of_pos_right hn).mp h₂
  refine ⟨hN,h₁,he,?_⟩
  rw [mul_assoc]
  exact (lt_div_iff₀ (mul_pos h₁ he)).mp h₃

/-!
## Lower sharpness on real smooth periodic solutions

At each fixed exponent in the singular interval every coefficient strictly
less than three fails, even for the upper signed derivative at positive
times. The length is fixed before choosing the high frequency. This gives
no conclusion about sharpness of a blow-up rate.
-/

variable {S C : ℝ} {f : Field} {θ : Path} {u : Velocity}

def initial (N L : ℕ) := Synthesis.realSeries (coeff N L (scale N))

theorem initial_coeff (N L : ℕ) :
    fourier (initial N L) = coeff N L (scale N) :=
  funext (Synthesis.coefficient (symmetric _ _ _) (moments _ _ _).summable)

theorem datum (N L : ℕ) : Datum (initial N L) := by
  refine ⟨⟨Synthesis.realSeries_smooth (moments _ _ _), Synthesis.realSeries_periodic _⟩, ?_⟩
  apply Complex.ofReal_injective
  rw [← FourierUnique.fourier_zero, initial_coeff, coeff_zero, Complex.ofReal_zero]

/-- The signed energy rate is continuous, including the two endpoints. -/
theorem rate_continuous (h : Solves α f S θ u) (m : ℕ) :
    ContinuousOn (fun t => energyRate α m (fourier (θ t))) (Icc 0 S) := by
  have hr : UniformDecay.Regular S θ := ⟨h.positive, h.smooth, h.periodic⟩
  obtain ⟨B, hB, hb⟩ := hr.bound (2*m)
  obtain ⟨D, hD⟩ := hr.time_reg.envelope_bound 0
  refine (continuousOn_tsum (s := Icc 0 S) (f := fun k t =>
      2 * hsWeight m k * (star (fourier (θ t) k) *
        fourier (UniformDecay.time S θ t) k).re)
    (fun k => continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((hr.coeff_smooth k).continuousOn.star.mul (hr.time_reg.coeff_smooth k).continuousOn)))
    ((hB.mul_right D).mul_left 2) ?_).congr (fun s hs => by
      unfold energyRate
      exact tsum_congr (fun k => by rw [h.rhs_eq_time hs]))
  · intro k s hs
    have hn := Triad.weight_nonneg m k
    have h₁ := (mul_le_mul_of_nonneg_right (Rate.weight_le m k)
      (norm_nonneg _)).trans (hb k s hs)
    have h₂ := (Decay.norm_fourier_le (UniformDecay.time S θ s) k).trans (hD s hs)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * hsWeight m k)]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans ?_
    rw [norm_mul, norm_star, mul_assoc, ← mul_assoc (hsWeight m k)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (norm_nonneg _)
      ((mul_nonneg hn (norm_nonneg _)).trans h₁)) (by norm_num)

/-- The strict gap persists on a positive interval inside the solution. -/
theorem interior (ha : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (hA : 0 < (wiener α f).toReal) (hE : 0 < hsEnergy 3 (fourier f))
    (hd : C * (wiener α f).toReal * hsEnergy 3 (fourier f) < energyRate α 3 (fourier f)) :
    ∃ δ ∈ Ioc 0 S, ∀ t ∈ Ioo 0 δ, wiener α (θ t) ≠ ⊤ ∧
      0 < (wiener α (θ t)).toReal ∧ 0 < hsEnergy 3 (fourier (θ t)) ∧
      C * (wiener α (θ t)).toReal * hsEnergy 3 (fourier (θ t)) <
        deriv (fun s => hsEnergy 3 (fourier (θ s))) t := by
  have hz : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr h.positive.le
  have hright : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 S] 0 :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT h.positive) Ioc_subset_Icc_self)
  have hw := Wiener.continuousOn ha hu
    (show UniformDecay.Regular S θ from ⟨h.positive, h.smooth, h.periodic⟩)
  have he := (h.hs_continuous 3 0 hz).tendsto.mono_left hright
  have hw' := (hw 0 hz).tendsto.mono_left hright
  have hr := (rate_continuous h 3 0 hz).tendsto.mono_left hright
  rw [← h.initial] at hd hA hE
  have h₁ := hw'.eventually (lt_mem_nhds hA)
  have h₂ := he.eventually (lt_mem_nhds hE)
  have h₃ := ((hw'.const_mul C).mul he).eventually_lt hr hd
  obtain ⟨δ,hδ,hall⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset h.positive).mp
    (h₁.and (h₂.and h₃))
  refine ⟨δ,hδ,fun t ht => ?_⟩
  have hmem := Icc_mem_nhds ht.1 (ht.2.trans_le hδ.2)
  have htS : t ∈ Icc 0 S := mem_of_mem_nhds hmem
  refine ⟨Wiener.finite ha hu (Lifetime.slice h htS), (hall ht).1, (hall ht).2.1, ?_⟩
  rw [((h.hs_derivative 3 htS).hasDerivAt hmem).deriv]
  exact (hall ht).2.2

/-- Every smaller coefficient fails on a single smooth maximal solution,
at the initial time and on a short positive interval. The
starting frequency N can exceed any prescribed natural number M. -/
theorem solution (ha : 1 < α) (hu : α < 2) (hC : C < 3) (M : ℕ) :
    ∃ f θ u S, Datum f ∧ Maximal α f θ u ∧ Solves α f S θ u ∧
      (∃ N J : ℕ, M < N ∧ f = initial N (J+1)) ∧
      wiener α f ≠ ⊤ ∧ 0 < (wiener α f).toReal ∧ 0 < hsEnergy 3 (fourier f) ∧
      C * (wiener α f).toReal * hsEnergy 3 (fourier f) <
        derivWithin (fun s => hsEnergy 3 (fourier (θ s))) (Icc 0 S) 0 ∧
      ∃ δ ∈ Ioc 0 S, ∀ t ∈ Ioo 0 δ, wiener α (θ t) ≠ ⊤ ∧
        0 < (wiener α (θ t)).toReal ∧ 0 < hsEnergy 3 (fourier (θ t)) ∧
        C * (wiener α (θ t)).toReal * hsEnergy 3 (fourier (θ t)) <
          deriv (fun s => hsEnergy 3 (fourier (θ s))) t := by
  obtain ⟨J,hJ⟩ := sharp ha hu hC
  obtain ⟨N,hM,_,ha₀,he₀,hd₀⟩ := ((eventually_gt_atTop M).and hJ).exists
  let f := initial N (J+1)
  have hf : Datum f := datum _ _
  have heq : fourier f = coeff N (J+1) (scale N) := initial_coeff _ _
  have hw : (wiener α f).toReal = control α (coeff N (J+1) (scale N)) := by
    rw [← Wiener.tsum_eq ha hu.le hf.regular, heq, Galerkin.control]
  have hA : 0 < (wiener α f).toReal := by rwa [hw]
  have hE : 0 < hsEnergy 3 (fourier f) := by rwa [heq]
  have hd : C * (wiener α f).toReal * hsEnergy 3 (fourier f) < energyRate α 3 (fourier f) := by
    rwa [hw, heq]
  obtain ⟨θ,u,hmax,_⟩ := localTheory ha hu.le f hf.regular
  have h₀ : ENNReal.ofReal 0 < lifetime α f := by simpa using hmax.positive
  obtain ⟨S,hS,hthrough⟩ := Lifetime.lt_lifetime_iff.mp h₀
  have h := hmax.solves S hS (hmax.extendible S hthrough)
  refine ⟨f,θ,u,S,hf,hmax,h,⟨N,J,hM,rfl⟩, Wiener.finite ha hu.le hf.regular,
    hA,hE,?_, interior ha hu.le h hA hE hd⟩
  rwa [RateExample.right_derivative h]

/-- An upper estimate valid on every smooth solution at all interior times
must have coefficient at least three. -/
theorem necessary (ha : 1 < α) (hu : α < 2)
    (h : ∀ f S θ u, Datum f → Solves α f S θ u → ∀ t ∈ Ioo 0 S,
      deriv (fun s => hsEnergy 3 (fourier (θ s))) t ≤
        C * (wiener α (θ t)).toReal * hsEnergy 3 (fourier (θ t))) : 3 ≤ C := by
  by_contra! hC
  obtain ⟨f,θ,u,S,hf,_,hs,_,_,_,_,_,δ,hδ,ht⟩ := solution ha hu hC 0
  obtain ⟨t,ht₁,ht₂⟩ := exists_between hδ.1
  have hd := (ht t ⟨ht₁,ht₂⟩).2.2.2
  exact (not_le.mpr hd) (h f S θ u hf hs t ⟨ht₁,ht₂.trans_le hδ.2⟩)

end GsqgSingular.SharpTrain
