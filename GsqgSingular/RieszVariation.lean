/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszPencil
public import GsqgSingular.RieszVariational
public import GsqgSingular.BandRates

@[expose] public section

/-!
# Variation of the two perturbed forms on a compact frequency window

All estimates here are diagonal. The inverse estimate needed for
the spectral pencil follows from Riesz.inverse_abs.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace
namespace GsqgSingular.Riesz
open Band (Space Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {V W : ℝ → ℝ} {E H : ℝ × ℝ → ℝ} {b b' r q R ε a k l : ℝ}

theorem Small.subtract (h : Small ν V E b) (h' : Small ν W H b') (hr : 0 ≤ r)
    (hv : ∀ᵐ z ∂ν, ‖V z - W z‖ ≤ r)
    (he : ∀ᵐ w ∂ν.prod ν, ‖E w - H w‖ ≤ r) (x : Space ν) :
    |extra V E x x - extra W H x x| ≤ 2*r*‖x‖^2 := by
  have hh : Small ν (V-W) (E-H) r :=
    ⟨hr,h.diagonal.sub h'.diagonal,h.kernel.sub h'.kernel,
      fun w => by simp only [Pi.sub_apply,h.symmetric,h'.symmetric],hv,he⟩
  refine le_trans (le_of_eq (congrArg abs ?_)) (hh.extra_diag x)
  rw [extra,extra,extra,sub_sub_sub_comm,← integral_sub (h.v_integrable x x) (h'.v_integrable x x),
    ← integral_sub (h.e_integrable x x) (h'.e_integrable x x)]
  simp only [vPair,ePair,Pi.sub_apply,sub_mul]

def evenVariation (q a : ℝ) := 2*Band.L q 1 0 * (q * a^(q-1))
def oddVariation (q R : ℝ) := Band.oddHigh q * (2*R)

theorem evenVariation_pos (s : Scales q R ε) (ha : 0 < a) :
    0 < evenVariation q a :=
  mul_pos (mul_pos (by norm_num) (Band.L_pos s.exponent zero_lt_one 0))
    (mul_pos s.exponent.1 (rpow_pos_of_pos ha _))

theorem oddVariation_pos (s : Scales q R ε) : 0 < oddVariation q R :=
  mul_pos (Band.oddHigh_pos s) (mul_pos (by norm_num) s.Rpos)

private theorem abs_bound {u v x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hv : v ≤ u) (hu : 0 ≤ u)
    (hl : x*u-y*v ≤ z) (hh : z ≤ y*u) : |z| ≤ y*u := by
  exact abs_le.mpr ⟨by linarith only [hl,mul_nonneg hx hu,mul_le_mul_of_nonneg_left hv hy],hh⟩

theorem even_variation (s : Scales q R ε) (p : Profile ε ν) (ha : 0 < a)
    (hk : a ≤ k) (hkl : k ≤ l) (hl : l ≤ R) (x : Space ν) :
    |Band.D ν q l 0 x - Band.D ν q k 0 x| ≤ evenVariation q a * (l-k) * ‖x‖^2 := by
  have hd := Band.D_diff s p (Lp.memLp x) 0 (ha.trans_le hk).le hkl hl
  have hq := Band.frequency_power s ha hk hkl hl
  have h₀ : 0 ≤ l^q-k^q := sub_nonneg.mpr
    (rpow_le_rpow (ha.trans_le hk).le hkl s.exponent.1.le)
  have hs := Band.slope_pos s.exponent R
  have hL := Band.L_pos s.exponent zero_lt_one 0
  have hv : Band.variance ν x ≤ Band.mass ν x := sub_le_self _ (sq_nonneg _)
  refine (abs_bound (by positivity) (by positivity) hv (Band.mass_nonneg _ _) hd.1 hd.2).trans ?_
  rw [Band.mass_space]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold evenVariation
  linarith only [mul_le_mul_of_nonneg_right hq.2 hL.le]

theorem odd_variation (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 ≤ k) (hkl : k ≤ l) (hl : l ≤ R) (x : Space ν) :
    |Band.K ν q l 0 x - Band.K ν q k 0 x| ≤ oddVariation q R * (l-k) * ‖x‖^2 := by
  have hd := Band.K_diff s p (Lp.memLp x) 0 hk hkl hl
  have h₀ := sub_nonneg.mpr (pow_le_pow_left₀ hk hkl 2)
  have hs := Band.oddLow_pos s.exponent s.Rpos
  have hL := Band.oddHigh_pos s
  have hv : Band.variance ν x ≤ Band.mass ν x := sub_le_self _ (sq_nonneg _)
  refine (abs_bound (by positivity) (by positivity) hv (Band.mass_nonneg _ _) hd.1 hd.2).trans ?_
  rw [Band.mass_space,oddVariation,mul_assoc (Band.oddHigh q) (2*R)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hL.le) (sq_nonneg _)
  rw [sq_sub_sq]
  exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hkl)

end GsqgSingular.Riesz
