/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GalerkinEnergy
public import GsqgSingular.RateSum
public import GsqgSingular.Wiener
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A common smooth time for the Galerkin system

Measure the datum in the inhomogeneous angular H⁴ norm. A shifted
reciprocal of its squared norm controls that norm on a time scale
inversely proportional to the initial norm. The same interval works
for every higher moment, with no restriction on the initial higher
moments apart from finiteness.
-/

noncomputable section
open Set
namespace GsqgSingular.Galerkin

/-- The shift by P² avoids dividing by a possibly vanishing energy.
The derivative may be one-sided at either time face. -/
theorem cubic_bound {P C S : ℝ} (hp : 0 < P) (hc : 0 < C)
    {E : ℝ → ℝ} (hE : ContinuousOn E (Icc 0 S)) (hn : ∀ t ∈ Icc 0 S, 0 ≤ E t)
    (hi : E 0 ≤ P ^ 2)
    (hd : ∀ t ∈ Ioo 0 S, ∃ d : ℝ, HasDerivAt E d t ∧ d ≤ C * Real.sqrt (E t) * E t)
    {t : ℝ} (ht : t ∈ Icc 0 S) (ht' : t ≤ 1 / (4 * C * P)) :
    E t ≤ 3 * P ^ 2 := by
  let F (x : ℝ) := -P / (P ^ 2 + E x) - C * x
  have hpos (x : ℝ) (hx : x ∈ Icc 0 S) : 0 < P ^ 2 + E x :=
    add_pos_of_pos_of_nonneg (pow_pos hp _) (hn x hx)
  have hF : ContinuousOn F (Icc 0 S) :=
    (continuousOn_const.div (continuousOn_const.add hE)
      (fun x hx => (hpos x hx).ne')).sub (continuousOn_const.mul continuousOn_id)
  have hder (x : ℝ) (hx : x ∈ interior (Icc 0 S)) :
      ∃ d : ℝ, HasDerivAt F d x ∧ d ≤ 0 := by
    rw [interior_Icc] at hx
    obtain ⟨d, hd', hb⟩ := hd x hx
    have hh := Ioo_subset_Icc_self hx
    have he := hn x hh
    have hs : P * Real.sqrt (E x) ≤ P ^ 2 + E x := by
      nlinarith only [sq_nonneg (P - Real.sqrt (E x)), Real.sq_sqrt he, sq_nonneg P, he]
    have hsq : P * d ≤ C * (P ^ 2 + E x) ^ 2 := by
      calc
        _ ≤ P * (C * Real.sqrt (E x) * E x) := mul_le_mul_of_nonneg_left hb hp.le
        _ = C * (P * Real.sqrt (E x) * E x) := by ring
        _ ≤ C * ((P ^ 2 + E x) * (P ^ 2 + E x)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hs (le_add_of_nonneg_left (sq_nonneg _)) he (hpos x hh).le) hc.le
        _ = _ := by ring
    refine ⟨_, ((hasDerivAt_const x (-P)).div (hd'.const_add (P ^ 2))
      (hpos x hh).ne').sub ((hasDerivAt_id' x).const_mul C), ?_⟩
    simp only [zero_mul, zero_sub, neg_mul, neg_neg, mul_one]
    exact sub_nonpos.mpr ((div_le_iff₀ (pow_pos (hpos x hh) _)).mpr hsq)
  have hanti : AntitoneOn F (Icc 0 S) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) hF
    · intro x hx
      obtain ⟨_, h, _⟩ := hder x hx
      exact h.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_, h, hle⟩ := hder x hx
      exact h.deriv.trans_le hle
  have h0 : 0 ∈ Icc (0 : ℝ) S := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hrec := hanti h0 ht ht.1
  simp only [F, mul_zero, sub_zero, neg_div] at hrec
  have hfirst : 1 / (2 * P) ≤ P / (P ^ 2 + E 0) := by
    rw [div_le_div_iff₀ (by positivity) (hpos 0 h0)]
    linarith
  have htime : C * t ≤ 1 / (4 * P) := by
    rw [le_div_iff₀ (by positivity)] at ht' ⊢
    linarith only [ht']
  have hlast : 1 / (4 * P) ≤ P / (P ^ 2 + E t) := by
    have hsplit : 1 / (2 * P) = 1 / (4 * P) + 1 / (4 * P) := by
      field_simp
      ring
    linarith only [hfirst, htime, hrec, hsplit]
  rw [div_le_div_iff₀ (by positivity) (hpos t ht)] at hlast
  linarith only [hlast]

/-- The constants are independent of both the resolution and the exponent. -/
def energyFactor (m : ℕ) : ℝ := (2 * 4 ^ m) * Wiener.embedding

theorem energyFactor_pos (m : ℕ) : 0 < energyFactor m :=
  mul_pos (by positivity) Wiener.embedding_pos

/-- A common time for every projected datum of H⁴ norm at most P, P positive. -/
def commonTime (P : ℝ) : ℝ := 1 / (4 * energyFactor 4 * P)

theorem commonTime_pos {P : ℝ} (hp : 0 < P) : 0 < commonTime P :=
  one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (energyFactor_pos _)) hp)

variable {N : ℕ} {α S P : ℝ} {f : Field} {a : Orbit}


theorem Truncated.energy_differential (hα : 1 < α) (hu : α ≤ 2)
    {c : Coeff} (h : Truncated α S N c a) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    energyRate α m (a t) ≤
      energyFactor m * Real.sqrt (hsEnergy 4 (a t)) * hsEnergy m (a t) := by
  have hs := h.supported t ht
  refine (energyRate_le hα hu m hs.moments (h.symm t ht)).trans ?_
  unfold energyFactor
  rw [mul_assoc (2 * 4 ^ m) Wiener.embedding]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Wiener.le_h4 hα hu (hs.hs_summable 4)) (by positivity))
    (energy_nonneg m (a t))

theorem Truncated.low (hα : 1 < α) (hu : α ≤ 2) (hp : 0 < P)
    (hf : SmoothPeriodic f) (hi : hsEnergy 4 (fourier f) ≤ P ^ 2)
    (h : Truncated α S N (fourier f) a) {t : ℝ}
    (ht : t ∈ Icc 0 S) (ht' : t ≤ commonTime P) :
    hsEnergy 4 (a t) ≤ 3 * P ^ 2 := by
  apply cubic_bound hp (energyFactor_pos 4) (h.energy_continuous 4)
    (fun _ _ => energy_nonneg _ _) _ _ ht ht'
  · rw [h.initial]
    exact (project_energy_le N 4 (Wiener.summable_hs hf 4)).trans hi
  · intro r hr
    have hr' := Ioo_subset_Icc_self hr
    exact ⟨_, (h.energy_deriv 4 hr').hasDerivAt (Icc_mem_nhds hr.1 hr.2),
      h.energy_differential hα hu 4 hr'⟩

/-- Higher energies obey a linear comparison on the common low-energy interval. -/
theorem Truncated.high (hα : 1 < α) (hu : α ≤ 2) (hp : 0 < P)
    (hf : SmoothPeriodic f) (hi : hsEnergy 4 (fourier f) ≤ P ^ 2)
    (h : Truncated α S N (fourier f) a) (m : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 S) (ht' : t ≤ commonTime P) :
    hsEnergy m (a t) ≤ hsEnergy m (fourier f) * Real.exp (t * (energyFactor m * (2 * P))) := by
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) :
      ∃ d, HasDerivAt (fun s => hsEnergy m (a s)) d r ∧
        d ≤ energyFactor m * (2 * P) * hsEnergy m (a r) := by
    have hr' : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans_le ht.2⟩
    have hr'' := Ioo_subset_Icc_self hr'
    have hl := h.low hα hu hp hf hi hr'' (hr.2.le.trans ht')
    have hs : Real.sqrt (hsEnergy 4 (a r)) ≤ 2 * P :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hl.trans (by nlinarith only [sq_nonneg P])⟩
    refine ⟨_, (h.energy_deriv m hr'').hasDerivAt (Icc_mem_nhds hr'.1 hr'.2),
      (h.energy_differential hα hu m hr'').trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (energyFactor_pos _).le)
      (energy_nonneg m (a r))
  have hb := Lifetime.gronwall ht.1 ((h.energy_continuous m).mono (Icc_subset_Icc_right ht.2))
    (continuousOn_const (c := energyFactor m * (2 * P))) hd
  rw [h.initial, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (project_energy_le N m (Wiener.summable_hs hf m))
    (Real.exp_pos _).le)

theorem common_bounds (hα : 1 < α) (hu : α ≤ 2) (hp : 0 < P)
    (hf : SmoothPeriodic f) (hi : hsEnergy 4 (fourier f) ≤ P ^ 2)
    (b : ℕ → Orbit)
    (hb : ∀ N, Truncated α (commonTime P) N (fourier f) (b N)) :
    Bounds (commonTime P) b := by
  intro m
  refine ⟨hsEnergy m (fourier f) * Real.exp (commonTime P * (energyFactor m * (2 * P))),
    fun N t ht => ((hb N).high hα hu hp hf hi m ht ht.2).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2
    (mul_nonneg (energyFactor_pos _).le (by positivity)))) (energy_nonneg m _)

theorem uniform_bounds (hα : 1 < α) (hu : α ≤ 2) (K : ℝ) :
    ∃ S : ℝ, 0 < S ∧ ∀ f : Field, SmoothPeriodic f → hsEnergy 4 (fourier f) ≤ K →
      ∀ b : ℕ → Orbit, (∀ N, Truncated α S N (fourier f) (b N)) → Bounds S b := by
  let P := 1 + Real.sqrt K
  have hp : 0 < P := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)
  refine ⟨commonTime P, commonTime_pos hp, ?_⟩
  intro f hf hi b hb
  have hp' : K ≤ P ^ 2 := (Real.sqrt_le_iff.mp (show Real.sqrt K ≤ P from
    le_add_of_nonneg_left zero_le_one)).2
  exact common_bounds hα hu hp hf (hi.trans hp') b hb

end GsqgSingular.Galerkin
