/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitInterpolation
public import GsqgSingular.LayerBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Interpolating the fourth-order caps on the actual physical scale

For a bounded transported profile only the fourth-order recovery
estimate is needed to get the lower derivative bounds used for traces.
The mean value theorem on the periodic lift works for arbitrary widths.
-/

noncomputable section
open Set
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit Scales LayerScale

private theorem line_interpolation {ε A B : ℝ} (he : 0 < ε)
    (f g h : ℝ → ℝ) (hd : ∀ t, HasDerivAt f (g t) t) (hd' : ∀ t, HasDerivAt g (h t) t)
    (ha : ∀ t, |f t| ≤ A) (hb : ∀ t, |h t| ≤ B) :
    |g 0| ≤ 2*A/ε + ε*B := by
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope f g he
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope g h ht.1
    (fun u _ => (hd' u).continuousAt.continuousWithinAt) (fun u _ => hd' u)
  rw [sub_zero] at hs ht'
  have h₁ : |g t| ≤ 2*A/ε := by
    rw [ht', abs_div, abs_of_pos he, two_mul]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (ha _) (ha _))) he.le
  have h₂ : |g t - g 0| ≤ ε * B := by
    rw [← (eq_div_iff ht.1.ne').mp hs, abs_mul, abs_of_pos ht.1, mul_comm ε]
    exact mul_le_mul (hb s) ht.2.le ht.1.le ((abs_nonneg _).trans (hb s))
  exact (show |g 0| ≤ |g t| + |g t - g 0| from by
    simpa only [sub_sub_cancel] using abs_sub (g t) (g t - g 0)).trans (add_le_add h₁ h₂)

private def values (δ : ℝ) (f : Field) (j : ℕ) : Set ℝ :=
  {z | ∃ w : List Bool, w.length = j ∧ ∃ x, z = δ ^ j * |differential w f x|}

private theorem values_nonempty (δ : ℝ) (f : Field) (j : ℕ) : (values δ f j).Nonempty :=
  ⟨_, List.replicate j false, by simp, 0, rfl⟩

private theorem line_derivative {δ : ℝ} {f : Field} (hf : SmoothPeriodic f)
    (x : Point) (b : Bool) (w : List Bool) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => δ ^ j * differential w f (x + s • (δ • Spatial.dir b)))
      (δ ^ (j+1) * differential (w ++ [b]) f (x + t • (δ • Spatial.dir b))) t := by
  have hh (w : List Bool) (p : Field) : differential (w ++ [b]) p =
      (fun y => fderiv ℝ (differential w p) y (Spatial.dir b)) := by
    induction w generalizing p with
    | nil => rfl
    | cons d w ih => exact ih _
  have hd : HasDerivAt (fun s : ℝ => x + s • (δ • Spatial.dir b)) (δ • Spatial.dir b) t := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' t).smul_const (δ • Spatial.dir b)).const_add x)
  refine ((((differential_smooth w hf).1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    hd).const_mul (δ ^ j)).congr_deriv ?_
  rw [hh, map_smul, smul_eq_mul, pow_succ, mul_assoc]

private theorem recurrence {δ ε : ℝ} {f : Field} (hd : 0 < δ) (he : 0 < ε)
    (hf : SmoothPeriodic f) (j : ℕ)
    (hl : BddAbove (values δ f j)) (hh : BddAbove (values δ f (j+2))) :
    sSup (values δ f (j+1)) ≤
      2 * sSup (values δ f j) / ε + ε * sSup (values δ f (j+2)) := by
  refine csSup_le (values_nonempty _ _ _) ?_
  rintro _ ⟨w,hw,x,rfl⟩
  obtain ⟨u,b,hu,rfl⟩ : ∃ (u : List Bool) (b : Bool), u.length = j ∧ w = u ++ [b] := by
    induction w using List.reverseRecOn with
    | nil => simp at hw
    | append_singleton u b _ => exact ⟨u, b, by simpa using hw, rfl⟩
  let p := fun t : ℝ => x + t • (δ • Spatial.dir b)
  have h := line_interpolation he
    (fun t => δ^j * differential u f (p t))
    (fun t => δ^(j+1) * differential (u ++ [b]) f (p t))
    (fun t => δ^(j+2) * differential ((u ++ [b]) ++ [b]) f (p t))
    (line_derivative hf x b u j) (line_derivative hf x b (u ++ [b]) (j+1))
    (A := sSup (values δ f j)) (B := sSup (values δ f (j+2)))
    (fun t => by
      rw [abs_mul, abs_of_pos (pow_pos hd _)]
      exact le_csSup hl ⟨u,hu,p t,rfl⟩)
    (fun t => by
      rw [abs_mul, abs_of_pos (pow_pos hd _)]
      exact le_csSup hh ⟨(u ++ [b]) ++ [b],by simp [hu],p t,rfl⟩)
  rw [abs_mul, abs_of_pos (pow_pos hd _), show p 0 = x by simp [p]] at h
  exact h

/-- A uniform height bound and a fourth-order cap control all lower
spatial words in width units. No lower bound on the width enters. -/
theorem scaled_of_four {δ A B : ℝ} {f : Field} (hd : 0 < δ) (hf : SmoothPeriodic f)
    (h₀ : ∀ x, |f x| ≤ A)
    (h₄ : ∀ w : List Bool, w.length ≤ 4 → ∀ x, δ^4 * |differential w f x| ≤ B)
    {m : ℕ} (hm : m ≤ 2) (w : List Bool) (hw : w.length ≤ m) (x : Point) :
    δ^m * |differential w f x| ≤ 8192 * (A+B) := by
  have ha := (abs_nonneg _).trans (h₀ 0)
  have hb := (mul_nonneg (pow_pos hd _).le (abs_nonneg _)).trans (h₄ [] (by simp) 0)
  rcases le_total 1 δ with h|h
  · refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h (by omega : m ≤ 4)) (abs_nonneg _)).trans ?_
    exact (h₄ w (by omega) x).trans (by linarith)
  have hbd (j : ℕ) (hj : j ≤ 4) : BddAbove (values δ f j) := by
    refine ⟨δ^j * (B / δ^4),?_⟩
    rintro _ ⟨v,hv,y,rfl⟩
    exact mul_le_mul_of_nonneg_left
      ((le_div_iff₀' (pow_pos hd 4)).mpr (h₄ v (hv.trans_le hj) y)) (pow_pos hd j).le
  let M := fun j => sSup (values δ f j)
  have hzero : M 0 ≤ A := by
    refine csSup_le (values_nonempty _ _ _) ?_
    rintro _ ⟨v,hv,y,rfl⟩
    rw [List.length_eq_zero_iff.mp hv, differential, pow_zero, one_mul]
    exact h₀ y
  have hfour : M 4 ≤ B := by
    refine csSup_le (values_nonempty _ _ _) ?_
    rintro _ ⟨v,hv,y,rfl⟩
    exact h₄ v hv.le y
  have h₁ : M 1 ≤ 2*M 0 / (1/128) + 1/128*M 2 :=
    recurrence hd (by norm_num) hf 0 (hbd _ (by decide)) (hbd _ (by decide))
  have h₂ : M 2 ≤ 2*M 1 / (1/8) + 1/8*M 3 :=
    recurrence hd (by norm_num) hf 1 (hbd _ (by decide)) (hbd _ (by decide))
  have h₃ : M 3 ≤ 2*M 2 / 1 + 1*M 4 :=
    recurrence hd one_pos hf 2 (hbd _ (by decide)) (hbd _ (by decide))
  have hm' : M w.length ≤ 8192 * (A+B) := by
    rcases (show w.length = 0 ∨ w.length = 1 ∨ w.length = 2 by omega) with h'|h'|h' <;>
      rw [h'] <;> linarith only [ha,hb,hzero,hfour,h₁,h₂,h₃]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.le h hw) (abs_nonneg _)).trans
    ((le_csSup (hbd _ (by omega)) ⟨w,rfl,x,rfl⟩).trans hm')


/-- The scalar height and the single fourth-order recovery estimate
suffice for every lower estimate used in the trace proof. -/
theorem scaledJets_of_four {α b first c C : ℝ} {g : Rows} {q : Profile} {θ : ℕ → Path}
    (hf : 0 < first) (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (h₀ : ∀ n i, i ≤ n → ∀ t ∈ Icc 0 (T b), ∀ x, |q n i t x| ≤ 1)
    (h₄ : ScaledJets b first g q (Icc 0 (T b)) 4) :
    ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m := by
  obtain ⟨D,hD,hcap⟩ := h₄
  let E := 8192 * (1+D)
  have hE : 0 < E := by unfold E; positivity
  have hDE : D ≤ E := by unfold E; linarith
  refine fun m hm => ⟨E,hE,fun n i hi t ht w hw x _ => ?_⟩
  have hd := (hg n).width hf hi ht
  have hq := he.1 n i hi t ht
  have hs (v : List Bool) (hv : v.length ≤ 4) (y : Point) :
      width b first (g n) i t ^ 4 * |differential v (q n i t) y| ≤ D * Q b i ^ D := by
    obtain ⟨z,hz,k,rfl⟩ := Quotient.exists_cell y
    rw [(differential_smooth v hq).2 z k]
    exact hcap n i hi t ht v hv z hz
  refine (scaled_of_four hd hq (h₀ n i hi t ht) hs hm w hw x).trans ?_
  have hq' := Real.one_le_rpow (one_le_Q b i) hD.le
  have hpow := Real.rpow_le_rpow_of_exponent_le (one_le_Q b i) hDE
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow hE.le)
  unfold E
  linarith only [hq']

end GsqgSingular.StripLimit
