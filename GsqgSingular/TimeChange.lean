/- Jianuo Xu, 2026. CC BY 4.0. Adapted from x-jn/gsqg-blowup,
   Gsqg/TimeChange.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.ShearRegularity
public import GsqgSingular.StripTimes
public import GsqgSingular.FirstScale
public import GsqgSingular.Box
public import GsqgSingular.FrameExistence
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

@[expose] public section

/-!
# The strip clock and the joining time

In Lemma 5.2 (`st:t`), `f` denotes λ_f and `P` denotes H_p. Functions on
closed intervals are represented by unrestricted functions, with derivatives
taken within their stated intervals. In particular no differentiability outside
the physical time interval is required for the inverse clock.
-/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology NNReal

namespace GsqgSingular.TimeChange

def freq (f T : ℝ) (g : ℝ → ℝ) (t : ℝ) := f * g T ^ 2 / g t ^ 2

def speed (α H T : ℝ) (g : ℝ → ℝ) (t : ℝ) := H * (g t / g T) ^ α

def clock (T : ℝ) (v : ℝ → ℝ) (t : ℝ) := -(∫ x in t..T, v x)

def physical (a T : ℝ) (v : ℝ → ℝ) := Function.invFunOn (clock T v) (Icc a T)

/-- The first column of the frame and the longitudinal strain. -/
def norm₂ (x y : ℝ) := √(x^2 + y^2)

def strain (x y m₁₁ m₁₂ m₂₁ m₂₂ : ℝ) :=
  let e₁ := x / norm₂ x y
  let e₂ := y / norm₂ x y
  e₁ * (m₁₁ * e₁ + m₁₂ * e₂) + e₂ * (m₂₁ * e₁ + m₂₂ * e₂)

/-- From F'=MF obtain g'=χg directly for F e₁=(x,y). Trace freeness
is unnecessary for this identity. -/
theorem frame_derivative {x y : ℝ → ℝ} {t m₁₁ m₁₂ m₂₁ m₂₂ : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (m₁₁ * x t + m₁₂ * y t) I t)
    (hy : HasDerivWithinAt y (m₂₁ * x t + m₂₂ * y t) I t)
    (hp : 0 < norm₂ (x t) (y t)) :
    HasDerivWithinAt (fun s => norm₂ (x s) (y s))
      (strain (x t) (y t) m₁₁ m₁₂ m₂₁ m₂₂ * norm₂ (x t) (y t)) I t := by
  unfold norm₂ at hp
  have hne := (Real.sqrt_pos.mp hp).ne'
  refine (((hx.fun_pow 2).add (hy.fun_pow 2)).sqrt hne).congr_deriv ?_
  simp only [Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, strain, norm₂]
  field_simp

variable {α H f T l a t u Q A : ℝ} {g χ v b : ℝ → ℝ} {I : Set ℝ}

theorem freq_pos (hf : 0 < f) (hT : 0 < g T) (ht : 0 < g t) : 0 < freq f T g t := by
  unfold freq
  positivity

theorem speed_pos (α : ℝ) (hH : 0 < H) (hT : 0 < g T) (ht : 0 < g t) :
    0 < speed α H T g t := by
  unfold speed
  positivity

theorem freq_final (f : ℝ) (hT : 0 < g T) : freq f T g T = f :=
  mul_div_cancel_right₀ _ (pow_ne_zero _ hT.ne')

theorem speed_final (α H : ℝ) (hT : 0 < g T) : speed α H T g T = H := by
  simp [speed,hT.ne']

/-- The two definitions of ν in st:lam agree. -/
theorem speed_eq (α H : ℝ) (hf : 0 < f) (hT : 0 < g T) (ht : 0 < g t) :
    speed α H T g t = H * (f / freq f T g t) ^ (α/2) := by
  have h : f / freq f T g t = (g t / g T) ^ 2 := by unfold freq; field_simp
  rw [h, ← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ two_ne_zero]
  rfl

theorem freq_derivative (f T : ℝ) (hp : 0 < g t)
    (hg : HasDerivWithinAt g (χ t * g t) I t) :
    HasDerivWithinAt (freq f T g) (-2 * χ t * freq f T g t) I t := by
  refine ((hasDerivWithinAt_const t I (f*g T^2)).fun_div (hg.fun_pow 2)
    (pow_ne_zero 2 hp.ne')).congr_deriv ?_
  simp only [freq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem speed_derivative (α H : ℝ) (hT : 0 < g T) (hp : 0 < g t)
    (hg : HasDerivWithinAt g (χ t * g t) I t) :
    HasDerivWithinAt (speed α H T g) (α * χ t * speed α H T g t) I t := by
  have h := div_pos hp hT
  refine (((hg.div_const (g T)).rpow_const (p := α) (.inl h.ne')).const_mul H).congr_deriv ?_
  rw [Real.rpow_sub_one h.ne']
  unfold speed
  field_simp

/-- Growth bound of (i), including times before the last stretching window. -/
theorem freq_compare (hf : 0 < f) (hT : 0 < g T) (hu : 0 < g u) (ht : 0 < g t)
    (hgt : g u ≤ l * g t) :
    freq f T g t ≤ l^2 * freq f T g u := by
  unfold freq
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hgt 2)
    (show 0 ≤ f * g T ^ 2 by positivity)
  linarith only [h]

/-- A uniform choice of C for e^{-Cl} ≤ λ ≤ e^{Cl} in (i).
The constants lo and hi bound λ_f on the given range of scales. -/
theorem freq_range {lo hi C : ℝ} (hlo : 0 < lo) (hf : lo ≤ f) (hf' : f ≤ hi)
    (hC : 1 ≤ C) (hl : 1 ≤ l) (hT : 0 < g T) (hR : g T ≤ exp (C*l))
    (ht : 0 < g t) (h₁ : 1 ≤ l * g t) (h₂ : g t ≤ l * g T) :
    let K := 2 + 2*C + hi + lo⁻¹
    exp (-K*l) ≤ freq f T g t ∧ freq f T g t ≤ exp (K*l) := by
  have hfp := hlo.trans_le hf
  have hp := hfp.trans_le hf'
  have hle : l^2 ≤ exp (2*l) := by
    rw [show (2:ℝ) * l = l + l by ring, exp_add, ← sq]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp l]) _
  constructor
  · have hk : lo⁻¹ ≤ exp ((2*C + hi + lo⁻¹)*l) :=
      le_trans (by nlinarith [inv_pos.mpr hlo]) (add_one_le_exp _)
    have hlow : exp (-((2*C + hi + lo⁻¹)*l)) ≤ f := by
      rw [exp_neg]
      exact (inv_le_comm₀ (exp_pos _) hfp).mpr ((inv_anti₀ hlo hf).trans hk)

    calc
      _ = exp (-((2*C + hi + lo⁻¹)*l)) / exp (2*l) := by rw [← exp_sub]; congr 1; ring
      _ ≤ f / l^2 := div_le_div₀ hfp.le hlow (by positivity) hle
      _ ≤ _ := by
        apply (div_le_iff₀' (by positivity : 0 < l^2)).mpr
        simpa only [freq_final f hT] using (freq_compare hfp hT ht hT h₂)
  · have hfe : f ≤ exp (hi*l) := le_trans (by nlinarith) (add_one_le_exp _)
    calc
      _ ≤ f * g T ^ 2 * l^2 := by
        rw [freq, div_le_iff₀ (by positivity)]
        have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h₁ 2)
          (show 0 ≤ f*g T^2 by positivity)
        linarith only [h]
      _ ≤ exp (hi*l) * exp (C*l)^2 * exp (2*l) := by gcongr
      _ ≤ _ := by
        rw [pow_two, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        nlinarith [inv_pos.mpr hlo]

/-- Comparing derivatives on a closed interval without imposing any condition on extensions. -/
theorem line_bound {F F' : ℝ → ℝ} {k : ℝ}
    (hd : ∀ x ∈ Icc a T, HasDerivWithinAt F (F' x) (Icc a T) x)
    (hk : ∀ x ∈ Icc a T, k ≤ F' x) {x y : ℝ} (hx : x ∈ Icc a T)
    (hy : y ∈ Icc a T) (hxy : x ≤ y) :
    k * (y-x) ≤ F y - F x := by
  have hanti : MonotoneOn (fun z => F z - k*z) (Icc a T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => F' z - k) (convex_Icc a T)
      (fun z hz => (hd z hz).continuousWithinAt.sub (continuousAt_const.mul continuousAt_id).continuousWithinAt)
      ?_ (fun z hz => sub_nonneg.mpr (hk z (interior_subset hz)))
    intro z hz
    refine ((hd z (interior_subset hz)).sub
      ((hasDerivWithinAt_id z (Icc a T)).const_mul k)).mono interior_subset |>.congr_deriv ?_
    ring
  linarith only [hanti hx hy hxy]

/-- A lower bound on χ controls the time to the prescribed frequency. -/
theorem log_comparison {k : ℝ} (hf : 0 < f) (ha : a ≤ T)
    (hg : ∀ t ∈ Icc a T, 0 < g t)
    (hg' : ∀ t ∈ Icc a T, HasDerivWithinAt g (χ t * g t) (Icc a T) t)
    (hχ : ∀ t ∈ Icc a T, k ≤ χ t) (ht : t ∈ Icc a T) :
    2*k*(T-t) ≤ log (freq f T g t / f) := by
  have hT := hg T ⟨ha,le_rfl⟩
  have hd (s) (hs : s ∈ Icc a T) :
      HasDerivWithinAt (fun x => -log (freq f T g x)) (2*χ s) (Icc a T) s := by
    have hp := freq_pos hf hT (hg s hs)
    refine (((freq_derivative f T (hg s hs) (hg' s hs)).log hp.ne').neg).congr_deriv ?_
    field_simp
  have h := line_bound hd (k := 2*k) (fun s hs => by linarith [hχ s hs]) ht ⟨ha,le_rfl⟩ ht.2
  rw [freq_final f hT] at h
  rw [Real.log_div (freq_pos hf hT (hg t ht)).ne' hf.ne']
  linarith

/-- The joining time t₀ exists uniquely on the late stretching window.
The second inequality is the quantitative upper bound in st:t0. -/
theorem joining_time {k target : ℝ} (hf : 0 < f) (ha : a ≤ T)
    (hg : ∀ t ∈ Icc a T, 0 < g t)
    (hg' : ∀ t ∈ Icc a T, HasDerivWithinAt g (χ t * g t) (Icc a T) t)
    (hk : 0 < k) (hχ : ∀ t ∈ Icc a T, k ≤ χ t)
    (hft : f < target) (htarget : log (target / f) < 2*k*(T-a)) :
    ∃ t₀ ∈ Ioo a T, freq f T g t₀ = target ∧
      (∀ u ∈ Icc a T, freq f T g u = target → u = t₀) ∧
      2*k*(T-t₀) ≤ log (target / f) ∧ StrictAntiOn (freq f T g) (Icc a T) := by
  have hT := hg T ⟨ha,le_rfl⟩
  have hcont : ContinuousOn (freq f T g) (Icc a T) :=
    fun t ht => (freq_derivative f T (hg t ht) (hg' t ht)).continuousWithinAt
  have hdec : StrictAntiOn (freq f T g) (Icc a T) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun x => -2 * χ x * freq f T g x) (convex_Icc a T) hcont
      (fun s hs => (freq_derivative f T (hg s (interior_subset hs))
        (hg' s (interior_subset hs))).mono interior_subset) ?_
    intro s hs
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
      (hk.trans_le (hχ s (interior_subset hs)))) (freq_pos hf hT (hg s (interior_subset hs)))
  have hright : freq f T g T < target := by rwa [freq_final f hT]
  have hleft : target < freq f T g a := by
    have h := htarget.trans_le (log_comparison hf ha hg hg' hχ ⟨le_rfl,ha⟩)
    exact (div_lt_div_iff_of_pos_right hf).mp ((Real.log_lt_log_iff
      (div_pos (hf.trans hft) hf) (div_pos (freq_pos hf hT (hg a ⟨le_rfl,ha⟩)) hf)).mp h)
  obtain ⟨t₀,ht₀,he⟩ := intermediate_value_Icc' ha hcont ⟨hright.le,hleft.le⟩
  refine ⟨t₀, ⟨lt_of_le_of_ne ht₀.1 ?_, lt_of_le_of_ne ht₀.2 ?_⟩, he,
    fun u hu h => hdec.injOn hu ht₀ (h.trans he.symm), ?_, hdec⟩
  · intro h; subst a; exact hleft.ne he.symm
  · intro h; subst t₀; exact hright.ne he
  · rw [← he]; exact log_comparison hf ha hg hg' hχ ht₀

/-- The exponent 1005 leaves one full power of Q after paying for time,
H, the fixed upper frequency and the H1 length loss. -/
theorem early_speed_of_le (hα : 0 < α) (hα' : α < 2) (hQ : 1 ≤ Q) (hA : 1005 ≤ A*(α/2))
    (hf : 0 < f) (hH : H ≤ Q^3) (hcost : f*l^2 ≤ Q)
    (hT : 0 < g T) (ht : 0 < g t) (ha : 0 < g a)
    (hgt : g t ≤ l * g a) (hfa : freq f T g a = Q^A) :
    speed α H T g t ≤ Q ^ (-1001 : ℝ) := by
  have hq := zero_lt_one.trans_le hQ
  have h := freq_compare hf hT ht ha hgt
  rw [hfa] at h
  have hp := freq_pos hf hT ht
  have hb : f / freq f T g t ≤ Q / Q^A := by
    rw [div_le_div_iff₀ hp (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h hf.le, mul_le_mul_of_nonneg_right hcost hp.le]
  rw [speed_eq α H hf hT ht]
  calc
    _ ≤ Q^3 * (Q / Q^A)^(α/2) :=
      mul_le_mul hH (Real.rpow_le_rpow (by positivity) hb (by positivity))
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Real.div_rpow hq.le (by positivity), ← Real.rpow_mul hq.le,
        ← Real.rpow_natCast, ← mul_div_assoc, ← Real.rpow_add hq, ← Real.rpow_sub hq]
      apply Real.rpow_le_rpow_of_exponent_le hQ
      norm_num
      linarith

theorem early_integral_of_le (hα : 0 < α) (hα' : α < 2) (hQ : 1 ≤ Q) (hA : 1005 ≤ A*(α/2))
    (hf : 0 < f) (hH : H ≤ Q^3) (hcost : f*l^2 ≤ Q) (hTQ : T ≤ Q)
    (ha : a ∈ Icc 0 T) (hg : ∀ t ∈ Icc 0 T, 0 < g t)
    (hc : ContinuousOn g (Icc 0 T))
    (hgt : ∀ t ∈ Icc 0 a, g t ≤ l * g a) (hfa : freq f T g a = Q^A) :
    (∫ x in (0:ℝ)..a, speed α H T g x) ≤ Q ^ (-1000:ℝ) := by
  have hsub : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc le_rfl ha.2
  have hT := hg T ⟨ha.1.trans ha.2,le_rfl⟩
  have hv : ContinuousOn (speed α H T g) (Icc 0 a) :=
    continuousOn_const.mul (((hc.mono hsub).div_const _).rpow_const fun _ _ => Or.inr hα.le)
  calc
    _ ≤ ∫ _ in (0:ℝ)..a, Q ^ (-1001:ℝ) :=
      intervalIntegral.integral_mono_on ha.1 (hv.intervalIntegrable_of_Icc ha.1)
        intervalIntegrable_const fun x hx =>
          early_speed_of_le hα hα' hQ hA hf hH hcost hT (hg x (hsub hx)) (hg a ha) (hgt x hx) hfa
    _ ≤ Q * Q ^ (-1001:ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      exact mul_le_mul_of_nonneg_right (ha.2.trans hTQ) (by positivity)
    _ = _ := by rw [mul_comm, ← Real.rpow_add_one (by linarith : Q ≠ 0)]; norm_num

theorem early_speed (hα : 0 < α) (hα' : α < 2) (hQ : 1 ≤ Q) (hA : A*(α/2) = 1005)
    (hf : 0 < f) (hH : H ≤ Q^3) (hcost : f*l^2 ≤ Q)
    (hT : 0 < g T) (ht : 0 < g t) (ha : 0 < g a)
    (hgt : g t ≤ l * g a) (hfa : freq f T g a = Q^A) :
    speed α H T g t ≤ Q ^ (-1001 : ℝ) :=
  early_speed_of_le hα hα' hQ hA.ge hf hH hcost hT ht ha hgt hfa

theorem early_integral (hα : 0 < α) (hα' : α < 2) (hQ : 1 ≤ Q) (hA : A*(α/2) = 1005)
    (hf : 0 < f) (hH : H ≤ Q^3) (hcost : f*l^2 ≤ Q) (hTQ : T ≤ Q)
    (ha : a ∈ Icc 0 T) (hg : ∀ t ∈ Icc 0 T, 0 < g t)
    (hc : ContinuousOn g (Icc 0 T))
    (hgt : ∀ t ∈ Icc 0 a, g t ≤ l * g a) (hfa : freq f T g a = Q^A) :
    (∫ x in (0:ℝ)..a, speed α H T g x) ≤ Q ^ (-1000:ℝ) :=
  early_integral_of_le hα hα' hQ hA.ge hf hH hcost hTQ ha hg hc hgt hfa

/-- The exact closed time range, with the right endpoint fixed at zero. -/
def span (a T : ℝ) (v : ℝ → ℝ) := Icc (clock T v a) 0

theorem clock_final (T : ℝ) (v : ℝ → ℝ) : clock T v T = 0 := by simp [clock]

/-- A two-sided change of variables, including endpoint derivatives. -/
structure Change (a T : ℝ) (v : ℝ → ℝ) : Prop where
  start : a ≤ T
  pos : ∀ t ∈ Icc a T, 0 < v t
  derivative : ∀ t ∈ Icc a T, HasDerivWithinAt (clock T v) (v t) (Icc a T) t
  strict : StrictMonoOn (clock T v) (Icc a T)
  onto : clock T v '' Icc a T = span a T v
  back : MapsTo (physical a T v) (span a T v) (Icc a T)
  left : LeftInvOn (physical a T v) (clock T v) (Icc a T)
  right : RightInvOn (physical a T v) (clock T v) (span a T v)
  lipschitz : ∃ K : ℝ≥0, LipschitzOnWith K (physical a T v) (span a T v)
  inverse_derivative : ∀ s ∈ span a T v, HasDerivWithinAt (physical a T v)
    (v (physical a T v s))⁻¹ (span a T v) s

theorem change (ha : a ∈ Icc 0 T) (hc : ContinuousOn v (Icc 0 T))
    (hv : ∀ t ∈ Icc a T, 0 < v t) : Change a T v := by
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc ha.1 le_rfl
  have hd (t) (ht : t ∈ Icc a T) : HasDerivWithinAt (clock T v) (v t) (Icc a T) t := by
    exact ((Box.deriv_left hc (hsub ht)).neg.mono hsub).congr_deriv (neg_neg _)
  have hcont : ContinuousOn (clock T v) (Icc a T) := fun t ht => (hd t ht).continuousWithinAt
  have hs : StrictMonoOn (clock T v) (Icc a T) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := v) (convex_Icc a T) hcont
      (fun s h => (hd s (interior_subset h)).mono interior_subset)
      (fun s h => hv s (interior_subset h))
  have he : clock T v '' Icc a T = span a T v := by
    rw [hcont.image_Icc_of_monotoneOn ha.2 hs.monotoneOn,clock_final,span]
  have ho : SurjOn (clock T v) (Icc a T) (span a T v) := he.ge
  have hm : MapsTo (physical a T v) (span a T v) (Icc a T) := ho.mapsTo_invFunOn
  have hr : RightInvOn (physical a T v) (clock T v) (span a T v) := ho.rightInvOn_invFunOn
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha.2) (hc.mono hsub)
  have hp := hv x hx
  have hdist (u w : ℝ) (hu : u ∈ Icc a T) (hw : w ∈ Icc a T) (h : u ≤ w) :
      dist u w ≤ (v x)⁻¹ * dist (clock T v u) (clock T v w) := by
    rw [dist_comm, dist_comm (clock T v u), Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (hs.monotoneOn hu hw h)),
      le_inv_mul_iff₀ hp]
    exact line_bound hd (fun _ hi => hmin hi) hu hw h
  have hl : LipschitzOnWith (⟨(v x)⁻¹, by positivity⟩ : ℝ≥0) (physical a T v) (span a T v) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    change dist _ _ ≤ (v x)⁻¹ * dist y z
    rcases le_total (physical a T v y) (physical a T v z) with h|h
    · simpa only [hr hy,hr hz] using hdist _ _ (hm hy) (hm hz) h
    · rw [dist_comm,dist_comm y z]
      simpa only [hr hy,hr hz] using hdist _ _ (hm hz) (hm hy) h
  refine ⟨ha.2,hv,hd,hs,he,hm,hs.injOn.leftInvOn_invFunOn,hr,⟨_,hl⟩,?_⟩
  intro s h
  have hne := (hv _ (hm h)).ne'
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne)
  have he' : HasFDerivWithinAt (clock T v) (e : ℝ →L[ℝ] ℝ)
      (Icc a T) (physical a T v s) := hd _ (hm h)
  exact he'.of_local_left_inverse ((hl.continuousOn s h).tendsto_nhdsWithin hm) h
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hr hy)

namespace Change

variable (h : Change a T v)
include h

theorem final : physical a T v 0 = T := by
  simpa only [clock_final] using h.left (show T ∈ Icc a T from ⟨h.start,le_rfl⟩)

theorem pull {F : ℝ → ℝ} {F' s : ℝ} (hs : s ∈ span a T v)
    (hd : HasDerivWithinAt F F' (Icc a T) (physical a T v s)) :
    HasDerivWithinAt (F ∘ physical a T v) (F' / v (physical a T v s)) (span a T v) s := by
  rw [div_eq_mul_inv]
  exact hd.comp s (h.inverse_derivative s hs) h.back

/-- Exceptional sets of *physical* times stay null after changing the clock. -/
theorem transfer_ae {P : ℝ → Prop}
    (hp : ∀ᵐ t ∂volume, t ∈ Icc a T → P t) :
    ∀ᵐ s ∂volume, s ∈ span a T v → P (physical a T v s) := by
  let Z := {t | ¬ (t ∈ Icc a T → P t)}
  have hz : volume Z = 0 := ae_iff.mp hp
  have hdiff : DifferentiableOn ℝ (clock T v) Z := by
    have hsub : Z ⊆ Icc a T := fun x hx => of_not_not (fun hn => hx (fun h' => (hn h').elim))
    exact fun t ht => ((h.derivative t (hsub ht)).mono hsub).differentiableWithinAt
  apply ae_iff.mpr
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hz)
  intro s hs
  change ¬ (s ∈ span a T v → P (physical a T v s)) at hs
  have hmem : s ∈ span a T v := by by_contra hn; exact hs (fun h' => (hn h').elim)
  exact ⟨physical a T v s,fun hz' => hs (fun _ => hz' (h.back hmem)),h.right hmem⟩


theorem zero_mem : 0 ∈ span a T v := by
  rw [← h.onto]
  exact ⟨T,⟨h.start,le_rfl⟩,clock_final T v⟩

theorem start_mem : clock T v a ∈ span a T v := by
  rw [← h.onto]
  exact ⟨a,⟨le_rfl,h.start⟩,rfl⟩

/-- The ratio b₀/ν differentiated in the s variable. -/
theorem ratio_derivative {s d : ℝ} (hs : s ∈ span a T v)
    (hd : HasDerivWithinAt b d (Icc a T) (physical a T v s))
    (hb : 0 < b (physical a T v s))
    (hv : ∀ t ∈ Icc a T, HasDerivWithinAt v (α * χ t * v t) (Icc a T) t) :
    let t := physical a T v s
    HasDerivWithinAt ((fun u => b u / v u) ∘ physical a T v)
      (b t / v t * (d / (b t * v t) - α / 2 * (2 * χ t / v t))) (span a T v) s := by
  have hp := h.pos _ (h.back hs)
  refine (h.pull hs (hd.fun_div (hv _ (h.back hs)) hp.ne')).congr_deriv ?_
  field_simp

/-- The chain rule for the frequency in rescaled time. -/
theorem freq_derivative_s {s : ℝ} (hs : s ∈ span a T v) (f : ℝ)
    (hg : ∀ t ∈ Icc a T, 0 < g t)
    (hg' : ∀ t ∈ Icc a T, HasDerivWithinAt g (χ t * g t) (Icc a T) t) :
    let t := physical a T v s
    HasDerivWithinAt (freq f T g ∘ physical a T v)
      (-(2 * χ t / v t) * freq f T g t) (span a T v) s := by
  exact (h.pull hs (freq_derivative f T (hg _ (h.back hs))
    (hg' _ (h.back hs)))).congr_deriv (by ring)

/-- The speed only varies by the longitudinal strain in s-time. -/
theorem speed_derivative_s {s : ℝ} (hs : s ∈ span a T v)
    (hv : ∀ t ∈ Icc a T, HasDerivWithinAt v (α * χ t * v t) (Icc a T) t) :
    HasDerivWithinAt (v ∘ physical a T v) (α * χ (physical a T v s)) (span a T v) s :=
  (h.pull hs (hv _ (h.back hs))).congr_deriv (mul_div_cancel_right₀ _ (h.pos _ (h.back hs)).ne')

/-- The derivative bound for b₀ is only almost everywhere. Its exceptional
set is carried to a null set by the forward, differentiable clock. -/
theorem ratio_derivative_ae {D : ℝ}
    (hd : ∀ᵐ t ∂volume, t ∈ Icc a T →
      ∃ d : ℝ, |d| ≤ D ∧ HasDerivWithinAt b d (Icc a T) t)
    (hb : ∀ t ∈ Icc a T, 0 < b t)
    (hv : ∀ t ∈ Icc a T, HasDerivWithinAt v (α * χ t * v t) (Icc a T) t) :
    ∀ᵐ s ∂volume, s ∈ span a T v →
      let t := physical a T v s
      ∃ d : ℝ, |d| ≤ D ∧ HasDerivWithinAt ((fun u => b u / v u) ∘ physical a T v)
        (b t / v t * (d / (b t * v t) - α / 2 * (2 * χ t / v t))) (span a T v) s := by
  filter_upwards [h.transfer_ae hd] with s hs
  intro hmem
  obtain ⟨d,hd',hD⟩ := hs hmem
  exact ⟨d,hd',h.ratio_derivative hmem hD (hb _ (h.back hmem)) hv⟩

end Change

/-- In the terminal window 0 < g/R ≤ 1. Since α < 2, the growth of
λ_f / λ is bounded without any inverse-speed singularity. -/
theorem speed_lower {α : ℝ} (hα : 0 < α) (ha : α < 2) (hf : 0 < f)
    (hH : 0 < H) (hT : 0 < g T) (ht : 0 < g t) (hle : g t ≤ g T) :
    H * (f / freq f T g t) ≤ speed α H T g t ∧ speed α H T g t ≤ H := by
  have hq := div_pos ht hT
  have hq' := (div_le_one hT).mpr hle
  have he : f / freq f T g t = (g t / g T)^2 := by unfold freq; field_simp
  rw [he, speed, ← Real.rpow_two]
  exact ⟨mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hq hq' (by linarith)) hH.le,
    mul_le_of_le_one_right hH.le (Real.rpow_le_one hq.le hq' hα.le)⟩

/-- A uniform interval estimate for λ_f / λ, used to avoid assuming a
first doubling time in (Λ2). -/
theorem ratio_terminal {P C : ℝ} (hc : Change a T v) (hf : 0 < f)
    (hC : 0 < C) (hQ : 0 < Q)
    (hg : ∀ t ∈ Icc a T, 0 < g t)
    (hg' : ∀ t ∈ Icc a T, HasDerivWithinAt g (χ t * g t) (Icc a T) t)
    (hχ : ∀ t ∈ Icc a T, χ t ≤ C*P)
    (hν : ∀ t ∈ Icc a T, Q * P * (f / freq f T g t) ≤ v t) :
    ∀ s ∈ span a T v, 1 - f / freq f T g (physical a T v s) ≤ (2*C/Q) * (-s) := by
  let σ := physical a T v
  let F := fun s => -(f / freq f T g (σ s))
  let D := fun s => -(2 * χ (σ s) / v (σ s) * (f / freq f T g (σ s)))
  have hT := hg T ⟨hc.start, le_rfl⟩
  have hd (s) (hs : s ∈ span a T v) : HasDerivWithinAt F (D s) (span a T v) s := by
    have hp := freq_pos hf hT (hg _ (hc.back hs))
    have hv := hc.pos _ (hc.back hs)
    refine (((hasDerivWithinAt_const s (span a T v) f).fun_div
      (hc.freq_derivative_s hs f hg hg') hp.ne').neg).congr_deriv ?_
    simp only [D, σ, Function.comp_apply]
    field_simp
    ring
  have hD (s) (hs : s ∈ span a T v) : -(2*C/Q) ≤ D s := by
    have ht := hc.back hs
    have hp := freq_pos hf hT (hg _ ht)
    have hv := hc.pos _ ht
    unfold D σ
    rw [neg_le_neg_iff, div_mul_eq_mul_div, div_le_div_iff₀ hv hQ]
    have h₁ := mul_le_mul_of_nonneg_right (hχ _ ht)
      (show 0 ≤ (f / freq f T g (physical a T v s)) * Q by positivity)
    linarith only [h₁, mul_le_mul_of_nonneg_left (hν _ ht) hC.le]
  intro s hs
  have h := line_bound hd hD hs hc.zero_mem hs.2
  simp only [F, σ, hc.final, freq_final f hT, div_self hf.ne', zero_sub] at h
  linarith


/-- Verifies (Λ2) without a bootstrap on an interval of unknown length.
Apply with B = b₀/ν and with B̂ = b_*/ν. The constant 2C covers both
numerators by (H2). -/
theorem last_window {P C S K : ℝ} (hc : Change a T v) (hf : 0 < f)
    (hP : 0 < P) (hC : 0 < C) (hQ : 1 ≤ Q) (hS : 0 ≤ S)
    (hK : 8*C ≤ K) (hK' : 8*f*C + 4*C ≤ K) (hcost : K * (S+1) ≤ √Q)
    (hg : ∀ t ∈ Icc a T, 0 < g t)
    (hg' : ∀ t ∈ Icc a T, HasDerivWithinAt g (χ t * g t) (Icc a T) t)
    (hχ : ∀ t ∈ Icc a T, χ t ≤ C*P)
    (hν : ∀ t ∈ Icc a T, Q * P * (f / freq f T g t) ≤ v t)
    (hfa : 2 * f < freq f T g a) (hflow : ∀ t ∈ Icc a T, f ≤ freq f T g t) :
    clock T v a < -2 * S ∧
    ∀ s ∈ Icc (-2*S) 0, s ∈ span a T v ∧
      let t := physical a T v s
      freq f T g t ≤ 2*f ∧ Q*P/2 ≤ v t ∧
      ∀ z : ℝ, z ≤ 2*C*P →
        z / v t ≤ 4*C/Q ∧ |freq f T g t - f| + z / v t ≤ Q ^ (-(1/2) : ℝ) := by
  have hq := zero_lt_one.trans_le hQ
  have hs : √Q ≤ Q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_self_of_one_le hQ (by norm_num)
  have hsize : 8*C*S ≤ Q := by
    linarith only [mul_le_mul_of_nonneg_right hK hS,hcost,hs,hK,hC]
  have hratio := ratio_terminal hc hf hC hq hg hg' hχ hν
  have hclose (s : ℝ) (h : s ∈ span a T v) (hs' : -2*S ≤ s) :
      let x := freq f T g (physical a T v s)
      x ≤ 2*f ∧ x - f ≤ 8*f*C*S / Q := by
    let x := freq f T g (physical a T v s)
    have hx := hf.trans_le (hflow _ (hc.back h))
    have hle : 1 - f / x ≤ 4*C*S / Q := by
      apply (hratio s h).trans
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq]
      linarith only [mul_le_mul_of_nonneg_left hs' hC.le]
    have hl : 4*C*S / Q ≤ 1/2 := by rw [div_le_iff₀ hq]; linarith
    have h2 : x ≤ 2*f := by
      have h' : 1/2 ≤ f / x := by linarith
      linarith only [(le_div_iff₀ hx).mp h']
    refine ⟨h2,?_⟩
    have h' := mul_le_mul_of_nonneg_right hle hx.le
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hx.ne',div_mul_eq_mul_div] at h'
    apply h'.trans
    rw [div_le_div_iff_of_pos_right hq]
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ C*S by positivity)]
  have hstart : clock T v a < -2*S := by
    by_contra! he
    have h := (hclose _ hc.start_mem he).1
    rw [hc.left (show a ∈ Icc a T from ⟨le_rfl,hc.start⟩)] at h
    exact hfa.not_ge h
  refine ⟨hstart,?_⟩
  intro s h
  have hm : s ∈ span a T v := ⟨hstart.le.trans h.1,h.2⟩
  let t := physical a T v s
  have ht : t ∈ Icc a T := hc.back hm
  have hx := hf.trans_le (hflow _ ht)
  obtain ⟨hx',hx''⟩ := hclose _ hm h.1
  have hv : Q*P/2 ≤ v t := by
    apply le_trans _ (hν t ht)
    have hdiv : 1/2 ≤ f / freq f T g t := by
      rw [le_div_iff₀ hx]; change freq f T g t ≤ 2 * f at hx'; linarith
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  refine ⟨hm,hx',hv,?_⟩
  intro z hz
  have hz' : z / v t ≤ 4*C/Q := by
    rw [div_le_div_iff₀ (hc.pos t ht) hq]
    linarith only [mul_le_mul_of_nonneg_right hz hq.le,mul_le_mul_of_nonneg_left hv hC.le]
  refine ⟨hz',?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (hflow _ ht))]
  apply (add_le_add hx'' hz').trans
  rw [← add_div, Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow, div_le_iff₀ hq,
    show (√Q)⁻¹ * Q = √Q by rw [inv_mul_eq_div, div_eq_iff (by positivity), ← sq, sq_sqrt hq.le]]
  have hC' : 4 * C ≤ K := by linarith
  have hf' : 8*f*C ≤ K := by linarith
  linarith only [mul_le_mul_of_nonneg_right hf' hS,hC',hcost]


open GsqgSingular.StripTimes GsqgSingular.MovingFrame

variable {P C c τ lo hi K S L c₀ : ℝ} {M : ℝ → Mat} {bstar : ℝ → ℝ}

/-- (H2) on a closed physical interval, before the change of time. -/
structure H2 (a T c C P l : ℝ) (χ b bstar : ℝ → ℝ) : Prop where
  strain : ∀ t ∈ Icc a T, χ t ∈ Icc (c*P/l^39) (C*P/l^39)
  shear : ∀ t ∈ Icc a T, bstar t ∈ Icc (c*P) (C*P)
  error : ∀ t ∈ Icc a T, |bstar t - b t| ≤ 2 * exp (-(l ^ (1/10:ℝ)))
  lip : ∃ K : ℝ≥0, LipschitzOnWith K b (Icc a T)
  derivative : ∀ᵐ t ∂volume, t ∈ Icc a T →
    ∃ d : ℝ, |d| ≤ C * P ^ 2 / l ^ 78 ∧ HasDerivWithinAt b d (Icc a T) t

theorem H2.restrict {a' : ℝ} (h : H2 a T c C P l χ b bstar) (ha : a ≤ a') :
    H2 a' T c C P l χ b bstar := by
  have hsub : Icc a' T ⊆ Icc a T := Icc_subset_Icc ha le_rfl
  obtain ⟨K,hK⟩ := h.lip
  refine ⟨fun t ht => h.strain t (hsub ht), fun t ht => h.shear t (hsub ht),
    fun t ht => h.error t (hsub ht), ⟨K,hK.mono hsub⟩, ?_⟩
  filter_upwards [h.derivative] with t ht
  intro hmem
  obtain ⟨d,hd,hd'⟩ := ht (hsub hmem)
  exact ⟨d,hd,hd'.mono hsub⟩

/-- The actual coefficient functions of §4. The derivative estimates are
a.e. and the monotonicity and endpoint estimates hold everywhere. -/
structure Evolution (s₀ Q S f E : ℝ) (lam B : ℝ → ℝ) : Prop where
  exponent_ge : 3 ≤ E
  start : s₀ < -2*S
  length : |s₀| ≤ Q^2
  final : lam 0 = f
  pos : ∀ s ∈ Icc s₀ 0, 0 < lam s ∧ 0 < B s
  lip : ∃ K J : ℝ≥0, LipschitzOnWith K lam (Icc s₀ 0) ∧ LipschitzOnWith J B (Icc s₀ 0)
  monotone : AntitoneOn lam (Icc s₀ 0) ∧ AntitoneOn B (Icc s₀ 0)
  bounds : ∀ᵐ s ∂volume, s ∈ Icc s₀ 0 → ∃ x y : ℝ,
    HasDerivWithinAt lam x (Icc s₀ 0) s ∧ HasDerivWithinAt B y (Icc s₀ 0) s ∧
    x ≤ 0 ∧ Q^(-3:ℝ) ≤ -y ∧ lam s + B s + |x| + |y| ≤ Q^E
  terminal : ∀ s ∈ Icc (-2*S) 0, |lam s - f| + B s ≤ Q ^ (-(1/2):ℝ)

/-- Part (iii). The inverse clock is the one fixed by the data,
and B and B̂ have the two different numerators specified in (H2). -/
structure Late (a T α C l Q S f : ℝ) (g b bstar v : ℝ → ℝ)
    (A : ℝ := exponent α) : Prop where
  rescale : Change a T v
  coefficients : Evolution (clock T v a) Q S f (2*A + 3)
    (freq f T g ∘ physical a T v) ((fun t => b t / v t) ∘ physical a T v)
  control : ∀ s ∈ span a T v,
    let t := physical a T v s
    |bstar t / v t - b t / v t| ≤ epsilon l ^ 2 ∧ (v t)⁻¹ ≤ Q ^ A
  near : ∀ s ∈ Icc (-2*S) 0,
    let t := physical a T v s
    bstar t / v t ≤ 4*C/Q

/-- Exact price of the Lipschitz approximation after changing time,
before charging it to the strip error allowance. -/
theorem Late.sharp_error (h : Late a T α C l Q S f g b bstar v A)
    (h2 : H2 a T c C P l χ b bstar) {s : ℝ} (hs : s ∈ span a T v) :
    let t := physical a T v s
    |bstar t / v t - b t / v t| ≤ 2 * Q ^ A * exp (-(l ^ (1/10:ℝ))) := by
  dsimp only
  have ht := h.rescale.back hs
  have hv := h.rescale.pos _ ht
  rw [← sub_div, div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hv)]
  refine (mul_le_mul (h2.error _ ht) (h.control s hs).2 (inv_pos.mpr hv).le
    (by positivity)).trans_eq ?_
  ring

/-- The frequency never rises on the late window. This implies a lower
estimate for the speed adapted to the terminal interval. -/
theorem terminal_lower (hα : α < 2) (hf : 0 < f) (hH : 0 < H)
    (hT : 0 < g T) (ht : 0 < g t) (hl : f ≤ freq f T g t) :
    H * (f / freq f T g t) ≤ speed α H T g t := by
  have hx := div_pos hf (hf.trans_le hl)
  have hx' := (div_le_one (hf.trans_le hl)).mpr hl
  rw [speed_eq _ _ hf hT ht]
  exact mul_le_mul_of_nonneg_left
    (Real.self_le_rpow_of_le_one hx.le hx' (by linarith)) hH.le

theorem H2.strain_range (h : H2 a T c C P l χ b bstar)
    (hl : 1 ≤ l) (hc : 0 < c) (hC : 1 ≤ C) (hP : 1 ≤ P)
    (ht : t ∈ Icc a T) : 0 < χ t ∧ χ t ≤ C*P := by
  have hCp := zero_lt_one.trans_le hC
  have hp := zero_lt_one.trans_le hP
  have hlp := zero_lt_one.trans_le hl
  exact ⟨lt_of_lt_of_le (by positivity) (h.strain _ ht).1,
    (h.strain _ ht).2.trans (div_le_self (by positivity) (one_le_pow₀ hl))⟩

/-- (Λ1), first in derivative form. The two null sets do not need to
be postulated equal under the change of variables. -/
theorem coefficient_derivatives (r : Requirements α c C lo hi τ K l L Q A)
    (ha : 0 < α) (ha' : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hlo : 0 < lo) (hf : lo ≤ f) (hP : 1 ≤ P)
    (h : H2 a T c C P l χ b bstar)
    (hg : ∀ t ∈ Icc a T, 0 < g t)
    (hg' : ∀ t ∈ Icc a T, HasDerivWithinAt g (χ t * g t) (Icc a T) t)
    (hv : ∀ t ∈ Icc a T, v t = Q*P*(f/freq f T g t)^(α/2))
    (hv' : ∀ t ∈ Icc a T, HasDerivWithinAt v (α * χ t * v t) (Icc a T) t)
    (hlam : ∀ t ∈ Icc a T, freq f T g t ∈ Icc f (Q^A)) (hs : Change a T v) :
    ∀ᵐ s ∂volume, s ∈ span a T v → ∃ x y : ℝ,
      HasDerivWithinAt (freq f T g ∘ physical a T v) x (span a T v) s ∧
      HasDerivWithinAt ((fun t => b t / v t) ∘ physical a T v) y (span a T v) s ∧
      x ≤ 0 ∧ Q^(-3:ℝ) ≤ -y ∧
      freq f T g (physical a T v s) + b (physical a T v s) / v (physical a T v s) +
        |x| + |y| ≤ Q^(2*A + 3) := by
  have hp := zero_lt_one.trans_le hP
  have hb (t) (ht : t ∈ Icc a T) := r.shear_bounds hP (h.shear t ht) (h.error t ht)
  have hbp (t) (ht : t ∈ Icc a T) : 0 < b t := lt_of_lt_of_le (by positivity) (hb t ht).1
  filter_upwards [hs.ratio_derivative_ae h.derivative hbp hv'] with s hd
  intro hmem
  obtain ⟨d,hd',hB⟩ := hd hmem
  have ht := hs.back hmem
  obtain ⟨hvp,hvu,hpv,_⟩ := r.late_speed_at ha ha' hlo hf hP (hlam _ ht) (hv _ ht)
  exact ⟨_,_,hs.freq_derivative_s hmem f hg hg',hB,
    r.derivative_bounds_at ha ha' hc hC hP hvp hvu hpv (hb _ ht) (h.strain _ ht)
      ⟨(hlo.trans_le hf).trans_le (hlam _ ht).1, (hlam _ ht).2⟩ hd' rfl rfl⟩

/-- Lipschitz regularity on the entire rescaled interval. -/
theorem coefficient_lipschitz (r : Requirements α c C lo hi τ K l L Q A)
    (ha : 0 < α) (hc : 0 < c) (hC : 1 ≤ C) (hf : 0 < f) (hP : 1 ≤ P)
    (h : H2 a T c C P l χ b bstar)
    (hg : ∀ t ∈ Icc a T, 0 < g t)
    (hg' : ∀ t ∈ Icc a T, HasDerivWithinAt g (χ t * g t) (Icc a T) t)
    (hv : ∀ t ∈ Icc a T, v t ≤ Q*P)
    (hv' : ∀ t ∈ Icc a T, HasDerivWithinAt v (α * χ t * v t) (Icc a T) t)
    (hlam : ∀ t ∈ Icc a T, freq f T g t ∈ Icc f (Q^A)) (hs : Change a T v) :
    ∃ K J : ℝ≥0, LipschitzOnWith K (freq f T g ∘ physical a T v) (span a T v) ∧
      LipschitzOnWith J ((fun t => b t / v t) ∘ physical a T v) (span a T v) := by
  have hCp := zero_lt_one.trans_le hC
  have hp := zero_lt_one.trans_le hP
  have hχ (t) (ht : t ∈ Icc a T) := h.strain_range r.l_ge hc hC hP ht
  have hdl (t) (ht : t ∈ Icc a T) :
      |-2 * χ t * freq f T g t| ≤ 2 * (C*P) * Q^A := by
    obtain ⟨hpos,hub⟩ := hχ t ht
    have hpos' := hf.trans_le (hlam _ ht).1
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos hpos,abs_of_pos hpos']
    exact mul_le_mul (mul_le_mul_of_nonneg_left hub (by norm_num)) (hlam _ ht).2
      hpos'.le (by positivity)
  have hdv (t) (ht : t ∈ Icc a T) :
      |α * χ t * v t| ≤ α * (C*P) * (Q*P) := by
    obtain ⟨hpos,hub⟩ := hχ t ht
    have hpos' := hs.pos t ht
    rw [abs_of_pos (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hub ha.le) (hv t ht) hpos'.le (by positivity)
  obtain ⟨_,hl⟩ := ShearRegularity.lipschitz_of_deriv_bound
    (fun t ht => freq_derivative f T (hg t ht) (hg' t ht)) hdl
  obtain ⟨_,hvl⟩ := ShearRegularity.lipschitz_of_deriv_bound hv' hdv
  obtain ⟨_,hbl⟩ := h.lip
  obtain ⟨_,hql⟩ := ShearRegularity.quotient_lipschitz hs.start hbl hvl hs.pos
  obtain ⟨_,hpl⟩ := hs.lipschitz
  exact ⟨_,_,hl.comp hpl hs.back,hql.comp hpl hs.back⟩

/-- The §4 hypotheses obtained from the physical estimates on [a,T].
Here a is the unique crossing of Q^A₁. -/
theorem late (r : Requirements α c C lo hi τ K l L Q A)
    (ha : 0 < α) (ha' : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hlo : 0 < lo) (hf : f ∈ Icc lo hi) (hP : 1 ≤ P)
    (hK : 8*C ≤ K) (hK' : 8*f*C+4*C ≤ K) (hS : 0 ≤ S) (hS' : S ≤ K*L^41)
    (h : H2 a T c C P l χ b bstar)
    (hmem : a ∈ Icc 0 T) (hwidth : T-a ≤ √Q / P)
    (hg : ∀ t ∈ Icc a T, 0 < g t)
    (hg' : ∀ t ∈ Icc a T, HasDerivWithinAt g (χ t * g t) (Icc a T) t)
    (hcont : ContinuousOn g (Icc 0 T))
    (hjoin : freq f T g a = Q^A)
    (hanti : AntitoneOn (freq f T g) (Icc a T)) :
    Late a T α C l Q S f g b bstar (speed α (Q*P) T g) A := by
  let v := speed α (Q*P) T g
  have hq : 1 ≤ Q := by linarith [r.Q_ge]
  have hqp := zero_lt_one.trans_le hq
  have hp := zero_lt_one.trans_le hP
  have hfp := hlo.trans_le hf.1
  have hCp := zero_lt_one.trans_le hC
  have hT := hg T ⟨hmem.2,le_rfl⟩
  have hlam (t) (ht : t ∈ Icc a T) : freq f T g t ∈ Icc f (Q^A) :=
    ⟨(freq_final f hT).symm.trans_le (hanti ht ⟨hmem.2,le_rfl⟩ ht.2),
      (hanti ⟨le_rfl,hmem.2⟩ ht ht.1).trans_eq hjoin⟩
  have hv (t) (ht : t ∈ Icc a T) : v t = Q*P*(f/freq f T g t)^(α/2) :=
    speed_eq _ _ hfp hT (hg t ht)
  have hv' (t) (ht : t ∈ Icc a T) :
      HasDerivWithinAt v (α * χ t * v t) (Icc a T) t :=
    speed_derivative _ _ hT (hg t ht) (hg' t ht)
  have hvc : ContinuousOn v (Icc 0 T) :=
    continuousOn_const.mul ((hcont.div_const _).rpow_const fun _ _ => Or.inr ha.le)
  have hvals (t) (ht : t ∈ Icc a T) :=
    r.late_speed_at ha ha' hlo hf.1 hP (hlam _ ht) (hv _ ht)
  have hs := change hmem hvc (fun t ht => (hvals t ht).1)
  have hlen : |clock T v a| ≤ Q ^ 2 :=
    r.clock_bound hp hmem.2 hwidth
      ((hvc.mono (Icc_subset_Icc hmem.1 le_rfl)).intervalIntegrable_of_Icc hmem.2)
      (fun t ht => ⟨(hs.pos t ht).le,(hvals _ ht).2.1⟩)
  have hb (t) (ht : t ∈ Icc a T) := r.shear_bounds hP (h.shear t ht) (h.error t ht)
  obtain ⟨hstart,hend⟩ := last_window hs hfp hp hCp hq hS hK hK' (r.late S hS') hg hg'
    (fun _ ht => (h.strain_range r.l_ge hc hC hP ht).2)
    (fun _ ht => terminal_lower ha' hfp (by positivity) hT (hg _ ht) (hlam _ ht).1)
    (by rw [hjoin]; exact r.above f hf) (fun t ht => (hlam t ht).1)
  have hd := coefficient_derivatives r ha ha' hc hC hlo hf.1 hP h hg hg' hv hv' hlam hs
  obtain ⟨Kl,Kb,hllip,hblip⟩ := coefficient_lipschitz r ha hc hC hfp hP h hg hg'
    (fun t ht => (hvals t ht).2.1) hv' hlam hs
  refine ⟨hs,⟨by linarith [exponent_large ha ha',r.threshold], hstart,hlen,
    by change freq f T g (physical a T v 0) = f; rw [hs.final,freq_final f hT],
    ?_,⟨Kl,Kb,hllip,hblip⟩,⟨?_,?_⟩,hd,?_⟩,?_,?_⟩
  · intro s hmem'
    have ht := hs.back hmem'
    exact ⟨hfp.trans_le (hlam _ ht).1,
      div_pos (lt_of_lt_of_le (by positivity) (hb _ ht).1) (hs.pos _ ht)⟩
  · apply ShearRegularity.antitone_of_ae hllip
    filter_upwards [hd] with s hsd
    intro hmem'
    obtain ⟨x,_,hx,_,hx',_⟩ := hsd hmem'
    exact ⟨x,hx,hx'⟩
  · apply ShearRegularity.antitone_of_ae hblip
    filter_upwards [hd] with s hsd
    intro hmem'
    obtain ⟨_,y,_,hy,_,hy',_⟩ := hsd hmem'
    exact ⟨y,hy,neg_nonneg.mp ((Real.rpow_nonneg hqp.le _).trans hy')⟩
  · intro s hmem'
    obtain ⟨hm,_,_,h'⟩ := hend s hmem'
    exact (h' _ (hb _ (hs.back hm)).2).2
  · intro s hmem'
    have ht := hs.back hmem'
    have hi := (hvals _ ht).2.2.2
    exact ⟨r.shear_error (hs.pos _ ht) hi (h.error _ ht),hi⟩
  · intro s hmem'
    obtain ⟨hm,_,_,h'⟩ := hend s hmem'
    have hu := (h.shear _ (hs.back hm)).2
    exact (h' _ (hu.trans (by linarith [mul_pos hCp hp]))).1

/-- Longitudinal strain along the normalized column of the physical frame. -/
def longitudinal (F : Frame T M) (t : ℝ) := chi (M t) (F.e t)

/-- The actual shear b_* along the same column. -/
def transverse (F : Frame T M) (t : ℝ) := shear (M t) (F.e t)

/-- The part of the scale and exterior assumptions used in Lemma 5.2.
The lower bound on R and the global upper bound on M in (H1) are not needed. -/
structure Data (T P c C τ l L Q : ℝ) {M : ℝ → Mat} (F : Frame T M)
    (b : ℝ → ℝ) : Prop where
  scale : 1 ≤ P
  height : Q*P ≤ Q^3
  time : T ≤ L^40
  window : τ*l^40/P ≤ T
  size : F.g T ≤ exp (C*l)
  growth : ∀ u ∈ Icc 0 T, ∀ t ∈ Icc u T, F.g u ≤ l * F.g t
  h2 : H2 (T-τ*l^40/P) T c C P l (longitudinal F) b (transverse F)

/-- Parts (i)–(iii) for one strip. All coefficients are computed from
the same fundamental matrix and physical time, also in the integral. -/
structure Estimates (T P α c C τ l Q S lo hi f : ℝ) {M : ℝ → Mat}
    (F : Frame T M) (b : ℝ → ℝ) : Prop where
  derivative : ∀ t ∈ Icc 0 T, HasDerivWithinAt (freq f T F.g)
    (-2 * longitudinal F t * freq f T F.g t) (Icc 0 T) t
  terminal : freq f T F.g T = f
  compare : ∀ u ∈ Icc 0 T, ∀ t ∈ Icc u T, freq f T F.g t ≤ l^2 * freq f T F.g u
  range : ∀ t ∈ Icc 0 T,
    let D := 2 + 2*C + hi + lo⁻¹
    exp (-D*l) ≤ freq f T F.g t ∧ freq f T F.g t ≤ exp (D*l)
  speed_formula : ∀ t ∈ Icc 0 T,
    speed α (Q*P) T F.g t = Q*P * (f / freq f T F.g t) ^ (α/2)
  joining : ∃ a ∈ Ioo (T-τ*l^40/P) T,
    freq f T F.g a = Q ^ exponent α ∧
    (∀ u ∈ Icc (T-τ*l^40/P) T, freq f T F.g u = Q ^ exponent α → u = a) ∧
    2 * (c*P/l^39) * (T-a) ≤ log (Q ^ exponent α / f) ∧
    T-a ≤ √Q/P ∧
    (∫ t in (0:ℝ)..a, speed α (Q*P) T F.g t) ≤ Q ^ (-1000:ℝ) ∧
    Late a T α C l Q S f F.g b (transverse F) (speed α (Q*P) T F.g)

/-- The joining argument of the stretching-frame clock for any positive
scalar stretch. The logarithmic size bound and the normalization at time zero
are used separately for the global range of the frequency. -/
theorem scalar_join_at (r : Requirements α c C lo hi τ K l L Q A)
    (ha : 0 < α) (ha' : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hlo : 0 < lo) (hf : f ∈ Icc lo hi) (hτ : 0 < τ)
    (hK : 8*C ≤ K) (hK' : 8*f*C+4*C ≤ K) (hS : 0 ≤ S) (hS' : S ≤ K*L^41)
    (hP : 1 ≤ P) (hheight : Q*P ≤ Q^3) (htime : T ≤ L^40) (hwindow : τ*l^40/P ≤ T)
    (hg : ∀ t ∈ Icc 0 T, 0 < g t) (hc' : ContinuousOn g (Icc 0 T))
    (hder : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (χ t * g t) (Icc 0 T) t)
    (hgrowth : ∀ u ∈ Icc 0 T, ∀ t ∈ Icc u T, g u ≤ l * g t)
    (h2 : H2 (T-τ*l^40/P) T c C P l χ b bstar) :
    ∃ a ∈ Ioo (T-τ*l^40/P) T,
    freq f T g a = Q ^ A ∧
    (∀ u ∈ Icc (T-τ*l^40/P) T, freq f T g u = Q ^ A → u = a) ∧
    2 * (c*P/l^39) * (T-a) ≤ log (Q ^ A / f) ∧
    T-a ≤ √Q/P ∧
    (∫ t in (0:ℝ)..a, speed α (Q*P) T g t) ≤ Q ^ (-1000:ℝ) ∧
    Late a T α C l Q S f g b bstar (speed α (Q*P) T g) A := by
  let a₁ := T - τ*l^40/P
  have hfp := hlo.trans_le hf.1
  have hp := zero_lt_one.trans_le hP
  have hl := zero_lt_one.trans_le r.l_ge
  have hq : 1 ≤ Q := by linarith [r.Q_ge]
  have hleft : 0 ≤ a₁ := sub_nonneg.mpr hwindow
  have hright : a₁ ≤ T := sub_le_self _ (by positivity)
  have hsub : Icc a₁ T ⊆ Icc 0 T := Icc_subset_Icc hleft le_rfl
  have hcross : log (Q ^ A / f) < 2*(c*P/l^39)*(T-a₁) := by
    apply (r.crosses f hf).trans_eq
    rw [show T-a₁ = τ*l^40/P by unfold a₁; ring]
    field_simp
  obtain ⟨a,ha₁,hjoin,hunique,hlog,hanti⟩ :=
    joining_time hfp hright (fun t ht => hg t (hsub ht))
      (fun t ht => (hder t (hsub ht)).mono hsub)
      (by positivity : 0 < c*P/l^39) (fun t ht => (h2.strain t ht).1)
      (lt_trans (by linarith : f < 2*f) (r.above f hf)) hcross
  have hwidth := r.duration_bound hc hp hf hlog
  have hamem : a ∈ Icc 0 T := hsub (Ioo_subset_Icc_self ha₁)
  have hsub' : Icc a T ⊆ Icc 0 T := Icc_subset_Icc hamem.1 le_rfl
  have hsmall := early_integral_of_le ha ha' hq (exponent_threshold ha r.threshold) hfp hheight
    (r.small_freq f hf) (htime.trans r.T_le) hamem hg hc'
    (fun t ht => hgrowth _ ⟨ht.1,ht.2.trans hamem.2⟩ _ ⟨ht.2,hamem.2⟩) hjoin
  exact ⟨a,ha₁,hjoin,hunique,hlog,hwidth,hsmall,
    late r ha ha' hc hC hlo hf hP hK hK' hS hS' (h2.restrict ha₁.1.le) hamem hwidth
      (fun t ht => hg t (hsub' ht)) (fun t ht => (hder t (hsub' ht)).mono hsub')
      hc' hjoin (hanti.antitoneOn.mono (Icc_subset_Icc ha₁.1.le le_rfl))⟩

/-- Finite-scale version with the thresholds of StripTimes.Requirements. -/
theorem st_t_at (r : Requirements α c C lo hi τ K l L Q)
    (ha : 0 < α) (ha' : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hlo : 0 < lo) (hf : f ∈ Icc lo hi) (hτ : 0 < τ)
    (hK : 8*C ≤ K) (hK' : 8*f*C+4*C ≤ K) (hS : 0 ≤ S) (hS' : S ≤ K*L^41)
    {F : Frame T M} (h : Data T P c C τ l L Q F b) :
    Estimates T P α c C τ l Q S lo hi f F b := by
  let a₁ := T - τ*l^40/P
  have hfp := hlo.trans_le hf.1
  have hp := zero_lt_one.trans_le h.scale
  have hl := zero_lt_one.trans_le r.l_ge
  have hleft : 0 ≤ a₁ := sub_nonneg.mpr h.window
  have hright : a₁ ≤ T := sub_le_self _ (by positivity)
  have hT := hleft.trans hright
  have hR := F.positive T ⟨hT,le_rfl⟩
  have hc' : ContinuousOn F.g (Icc 0 T) := fun t ht => (F.dg t ht).continuousWithinAt
  have hder (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt F.g (longitudinal F t * F.g t) (Icc 0 T) t := F.dg _ ht
  refine ⟨fun t ht => freq_derivative f T (F.positive _ ht) (hder _ ht), freq_final f hR,
    fun u hu t ht => freq_compare hfp hR (F.positive _ hu) (F.positive _ ⟨hu.1.trans ht.1,ht.2⟩)
      (h.growth u hu t ht), ?_, fun t ht => speed_eq α _ hfp hR (F.positive t ht), ?_⟩
  · intro t ht
    have h₁ := h.growth 0 ⟨le_rfl,hT⟩ t ht
    rw [F.g_zero] at h₁
    exact freq_range hlo hf.1 hf.2 hC r.l_ge hR h.size (F.positive _ ht) h₁
      (h.growth t ht T ⟨ht.2,le_rfl⟩)
  exact scalar_join_at r ha ha' hc hC hlo hf hτ hK hK' hS hS' h.scale h.height h.time h.window
    F.positive hc' hder h.growth h.h2

/-- Lemma 5.2 with a uniform lower cutoff in l, valid for every choice of
λ_f in its compact positive range. In particular the frame and b₀ may
vary with the strip and no cutoff depends on them or on T or H_p. -/
theorem st_t (ha : 0 < α) (ha' : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hτ : 0 < τ) (hc₀ : 0 < c₀) :
    ∀ᶠ l : ℝ in atTop, ∀ f ∈ Icc lo hi, ∀ (T P : ℝ) {M : ℝ → Mat} (F : Frame T M) (b : ℝ → ℝ),
      Data T P c C τ l (nextScale l) (q l) F b →
      Estimates T P α c C τ l (q l) (FirstScale.duration c₀ f (nextScale l)) lo hi f F b := by
  have hhi := hlo.trans_le hlh
  have hCp := zero_lt_one.trans_le hC
  let K := c₀ / lo + 8*C + (8*hi*C+4*C)
  have hk : 0 < K := by unfold K; positivity
  have h₁ : c₀ / lo ≤ K := by unfold K; nlinarith
  have h₂ : 8*C ≤ K := by unfold K; nlinarith [div_pos hc₀ hlo]
  have h₃ : 8*hi*C+4*C ≤ K := by unfold K; linarith [div_pos hc₀ hlo]
  filter_upwards [eventual_requirements (C := C) (hi := hi) ha ha' hc hlo hτ hk] with l r
  intro f hf T P M F b h
  have hL := zero_lt_one.trans_le r.L_ge
  have hK : 8*f*C+4*C ≤ K := by linarith only [h₃,mul_le_mul_of_nonneg_right hf.2 hCp.le]
  obtain ⟨hS,hS'⟩ := FirstScale.duration_bounds hL hc₀ hlo hf.1 hf.2
  have hub : FirstScale.duration c₀ f (nextScale l) ≤ K * nextScale l ^ 41 := by
    apply hS'.trans
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  exact st_t_at r ha ha' hc hC hlo hf hτ h₂ hK (le_trans (by positivity) hS) hub h

/-- Start with the physical matrix M itself. The frame in all the
coefficient formulae is obtained by solving F'=MF with F(0)=Id,
normalizing its first column, and evaluating χ and b_* in that frame. -/
theorem st_t_matrix (ha : 0 < α) (ha' : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hτ : 0 < τ) (hc₀ : 0 < c₀) :
    ∀ᶠ l : ℝ in atTop, ∀ f ∈ Icc lo hi, ∀ (T P : ℝ) (M : ℝ → Mat), 0 ≤ T →
      ContinuousOn M (Icc 0 T) → ∀ hm : ∀ t ∈ Icc 0 T, traceless (M t),
      ∃ Y, ∃ hY : FrameExistence.Fundamental T M Y,
        (∀ Z, FrameExistence.Fundamental T M Z → EqOn Z Y (Icc 0 T)) ∧
        (∀ t ∈ Icc 0 T, (Y t).det = 1) ∧
        (∀ b : ℝ → ℝ, Data T P c C τ l (nextScale l) (q l) (hY.frame hm) b →
          Estimates T P α c C τ l (q l) (FirstScale.duration c₀ f (nextScale l))
            lo hi f (hY.frame hm) b) := by
  filter_upwards [st_t ha ha' hc hC hlo hlh hτ hc₀] with l h
  intro f hf T P M hT hM hm
  obtain ⟨Y,hY,hu⟩ := FrameExistence.exists_unique hT hM
  exact ⟨Y,hY,hu,fun _ ht => hY.det hm ht,h f hf T P (hY.frame hm)⟩

end GsqgSingular.TimeChange
