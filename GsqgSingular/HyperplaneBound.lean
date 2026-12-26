/- The transverse correction, integrated forcing bound and scalar absorption
   adapt Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Forced.lean, commit
   5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   Here the normal and the prescribed value are real, the terminal value can
   be nonzero, and the bound uses the exact constants of ev:hyper. -/
module

public import GsqgSingular.HyperplaneEnergy

@[expose] public section

/-!
# Forward and forced estimates for the real hyperplane problem

The normal component is explicit. The modified energy controls the norm
on the transported hyperplanes and has an integrable upper bound for
its increments away from them. No time-length factor enters the estimate.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a t b N s u M p : ℝ} {X Y F : ℝ → E}

/-- The normal component with prescribed scalar bracket in `ev:init`. -/
def normal (J : Rotation E) (y : E) (z : ℝ) : E := (z / ‖y‖ ^ 2) • J.op y

section Normal

variable (J : Rotation E) {y x : E} {z : ℝ}

theorem normal_bracket (hy : y ≠ 0) (z : ℝ) : bracket J y (normal J y z) = z := by
  unfold normal bracket
  rw [real_inner_smul_right, J.inner, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))]

theorem normal_norm (hy : y ≠ 0) (z : ℝ) : ‖normal J y z‖ = |z| / ‖y‖ := by
  rw [normal, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖y‖), J.norm,
    sq, div_mul_eq_div_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)]

theorem normal_min (hy : y ≠ 0) (hx : bracket J y x = z) :
    ‖normal J y z‖ ≤ ‖x‖ := by
  rw [normal_norm J hy, ← hx, div_le_iff₀ (norm_pos_iff.mpr hy), mul_comm]
  exact abs_bracket_le J _ _

/-- Equality in the minimum-norm rule fixes the vector itself. -/
theorem normal_unique (hy : y ≠ 0) (hx : bracket J y x = z)
    (hmin : ‖x‖ ≤ ‖normal J y z‖) : x = normal J y z := by
  let n := normal J y z
  have hn : bracket J y n = z := normal_bracket J hy _
  have horth : ⟪n, x - n⟫ = 0 := by
    change ⟪(z / ‖y‖ ^ 2) • J.op y, x - n⟫ = 0
    rw [real_inner_smul_left, inner_sub_right]
    change _ * (bracket J y x - bracket J y n) = _
    rw [hx, hn, sub_self, mul_zero]
  have h := norm_add_sq_real n (x - n)
  rw [add_sub_cancel, horth, mul_zero, add_zero] at h
  have hsq : ‖x‖ ^ 2 ≤ ‖n‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmin 2
  have hz : ‖x - n‖ ^ 2 = 0 := by linarith only [hsq, h, sq_nonneg ‖x - n‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hz))

theorem normal_of_line (hy : y ≠ 0) (hx : bracket J y x = z)
    (hline : ∃ c : ℝ, x = c • J.op y) : x = normal J y z := by
  obtain ⟨c, rfl⟩ := hline
  rw [← hx, normal, bracket, real_inner_smul_right, J.inner, real_inner_self_eq_norm_sq,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))]

/-- Expand the form after projecting onto the plane. The last term costs
only one factor of `p` since the normal is no longer than the vector. -/
theorem energy_lower {D : E →L[ℝ] E} (hD : ‖D‖ ≤ N) (hy : y ≠ 0)
    (hpos : ∀ w, bracket J y w = 0 → 0 ≤ energy D w) (x : E)
    (hp : |bracket J y x| / ‖y‖ ≤ p) :
    -(3 * N * ‖x‖ * p) ≤ energy D x := by
  let z := normal J y (bracket J y x)
  have hz : ‖z‖ ≤ p := (normal_norm J hy _).trans_le hp
  have hzx : ‖z‖ ≤ ‖x‖ := normal_min J hy rfl
  have hN := (norm_nonneg _).trans hD
  have hp' := (norm_nonneg _).trans hz
  have he : bracket J y (x - z) = 0 := by
    unfold bracket
    rw [inner_sub_right]
    exact sub_eq_zero.mpr (normal_bracket J hy _).symm
  have hl := hpos _ he
  unfold energy at hl ⊢
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right] at hl
  have hDz := (D.le_of_opNorm_le hD z).trans (mul_le_mul_of_nonneg_left hz hN)
  have hDx := D.le_of_opNorm_le hD x
  have h₁ := (abs_real_inner_le_norm x (D z)).trans
    (mul_le_mul_of_nonneg_left hDz (norm_nonneg _))
  have h₂ := (abs_real_inner_le_norm z (D x)).trans (mul_le_mul hz hDx (norm_nonneg _) hp')
  have h₃ := (real_inner_le_norm z (D z)).trans
    (mul_le_mul hzx hDz (norm_nonneg _) (norm_nonneg _))
  linarith only [hl, (abs_le.mp h₁).1, (abs_le.mp h₂).1, h₃]

end Normal

/-- The bracket prescribed at an earlier time by the terminal scalar `z`. -/
def target (J : Rotation E) (Y F : ℝ → E) (t z s : ℝ) :=
  z - ∫ u in s..t, bracket J (Y u) (F u)

/-- The size of the data in parentheses in `ev:bound`. -/
def dataSize (a t : ℝ) (y : E) (z : ℝ) (F : ℝ → E) :=
  |z| / ‖y‖ + ∫ u in a..t, ‖F u‖

omit [InnerProductSpace ℝ E] in
theorem dataSize_nonneg (hat : a ≤ t) (y : E) (z : ℝ) (F : ℝ → E) :
    0 ≤ dataSize a t y z F :=
  add_nonneg (div_nonneg (abs_nonneg _) (norm_nonneg _))
    (intervalIntegral.integral_nonneg_of_forall hat (fun _ => norm_nonneg _))

theorem target_bound (J : Rotation E) {P : ℝ} (hP : 0 ≤ P)
    (hY : ContinuousOn Y (uIcc a t)) (hne : ∀ r ∈ Icc a t, Y r ≠ 0)
    (hprop : ∀ r ∈ Icc a t, ∀ v ∈ Icc a t, r ≤ v → ‖Y v‖ ≤ P * ‖Y r‖)
    (hF : IntervalIntegrable F volume a t) (z : ℝ) (hs : s ∈ Icc a t) :
    |target J Y F t z s| / ‖Y s‖ ≤ P * dataSize a t (Y t) z F := by
  have ht := right_mem_Icc.mpr (hs.1.trans hs.2)
  have hn := norm_pos_iff.mpr (hne _ hs)
  have hnt := norm_pos_iff.mpr (hne _ ht)
  have hsub := uIcc_subset_uIcc_right (Icc_subset_uIcc hs)
  have hi := (bracket_integrable J hY hF).mono_set hsub
  have hf := (hF.norm.mono_set hsub).const_mul (P * ‖Y s‖)
  have hInt : ‖∫ v in s..t, bracket J (Y v) (F v)‖ ≤
      P * ‖Y s‖ * ∫ v in a..t, ‖F v‖ := by
    have hcomp := intervalIntegral.integral_mono_on hs.2 hi.norm hf
      (fun v hv => by
        rw [Real.norm_eq_abs]
        exact (abs_bracket_le J _ _).trans
          (mul_le_mul_of_nonneg_right (hprop s hs v ⟨hs.1.trans hv.1, hv.2⟩ hv.1)
            (norm_nonneg _)))
    rw [intervalIntegral.integral_const_mul] at hcomp
    exact (intervalIntegral.norm_integral_le_integral_norm hs.2).trans
      (hcomp.trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
        hs.1 hs.2 le_rfl (.of_forall fun _ => norm_nonneg _) hF.norm) (by positivity)))
  have hz := mul_le_mul_of_nonneg_left (hprop s hs t ht hs.2)
    (show 0 ≤ |z| / ‖Y t‖ by positivity)
  rw [div_mul_cancel₀ _ hnt.ne'] at hz
  unfold target dataSize
  apply (div_le_iff₀ hn).mpr
  rw [← Real.norm_eq_abs]
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_eq_abs z]
  linarith only [hz, hInt]

/-- The coefficient of the indefinite energy in the modified energy. -/
def weight (b N : ℝ) := 2 * N / b

/-- The paper's `R_*`. -/
def factor (b N : ℝ) := 1 + 2 * N ^ 2 / b

theorem factor_eq (b N : ℝ) : factor b N = 1 + weight b N * N := by
  unfold weight factor
  ring

theorem factor_one (hb : 0 < b) (N : ℝ) : 1 ≤ factor b N :=
  le_add_of_nonneg_right (by positivity : 0 ≤ 2 * N ^ 2 / b)

theorem sqrt_factor_one (hb : 0 < b) (N : ℝ) : 1 ≤ Real.sqrt (factor b N) :=
  Real.le_sqrt_of_sq_le (by simpa using factor_one hb N)

/-- The paper's `Z`. -/
def compensated (b N : ℝ) (D : E →L[ℝ] E) (x : E) :=
  ‖x‖ ^ 2 + weight b N * energy D x

theorem compensated_upper (hb : 0 < b) {D : E →L[ℝ] E} (hD : ‖D‖ ≤ N) (x : E) :
    compensated b N D x ≤ factor b N * ‖x‖ ^ 2 := by
  have hN := (norm_nonneg _).trans hD
  have hw : 0 ≤ weight b N := by unfold weight; positivity
  rw [factor_eq, compensated]
  linarith only [mul_le_mul_of_nonneg_left (energy_upper hD x) hw]

theorem compensated_lower (hb : 0 < b) (hN : 0 ≤ N) {D : E →L[ℝ] E} {x : E}
    (hp : 0 ≤ p) (hl : -(3 * N * ‖x‖ * p) ≤ energy D x) :
    ‖x‖ ^ 2 - 3 * factor b N * ‖x‖ * p ≤ compensated b N D x := by
  have hw : 0 ≤ weight b N := by unfold weight; positivity
  rw [factor_eq, compensated]
  linarith only [mul_le_mul_of_nonneg_left hl hw, mul_nonneg (norm_nonneg x) hp]

namespace Evolution

variable {S : Evolution E a t b}

theorem Bounds.nonneg (hB : S.Bounds N) : 0 ≤ N := zero_le_one.trans hB.one

theorem Bounds.weight_nonneg (hB : S.Bounds N) : 0 ≤ weight b N :=
  div_nonneg (mul_nonneg zero_le_two hB.nonneg) hB.pos.le

theorem Bounds.factor_nonneg (hB : S.Bounds N) : 0 ≤ factor b N :=
  zero_le_one.trans (factor_one hB.pos N)

/-- Pointwise cancellation between the norm growth and the strict form decrease. -/
theorem compensated_rate (hB : S.Bounds N) (hs : s ∈ Icc a t) (x f : E) :
    2 * ⟪x, S.A s x + f⟫ + weight b N * (2 * ⟪S.H s x, f⟫ - b * ‖x‖ ^ 2)
      ≤ 2 * factor b N * ‖x‖ * ‖f‖ := by
  have h₁ := (real_inner_le_norm x (S.A s x)).trans
    (mul_le_mul_of_nonneg_left ((S.A s).le_of_opNorm_le (hB.normA _ hs) x) (norm_nonneg _))
  have h₂ := (real_inner_le_norm (S.H s x) f).trans
    (mul_le_mul_of_nonneg_right ((S.H s).le_of_opNorm_le (hB.normH _ hs) x) (norm_nonneg _))
  have hw : weight b N * b = 2 * N := div_mul_cancel₀ _ hB.pos.ne'
  rw [inner_add_right, factor_eq]
  linarith only [h₁, real_inner_le_norm x f, mul_le_mul_of_nonneg_left h₂ hB.weight_nonneg,
    congrArg (fun w => w * ‖x‖ ^ 2) hw]

/-- The integrated bound for `Z` on any forward subinterval. -/
theorem compensated_gain (hB : S.Bounds N) (hX : S.Orbit F X)
    (hF : IntervalIntegrable F volume a t) (hs : s ∈ Icc a t) (hu : u ∈ Icc a t) (hsu : s ≤ u)
    (hM : ∀ r ∈ Icc s u, ‖X r‖ ≤ M) :
    compensated b N (S.H u) (X u) - compensated b N (S.H s) (X s) ≤
      2 * factor b N * M * ∫ r in s..u, ‖F r‖ := by
  have hi := hF.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc hu))
  have h := combine_le_integral hsu (hX.restrict hs.1 hu.2 hsu) hi 1 hB.weight_nonneg
    (hi.norm.const_mul (2 * factor b N * M)) (fun r hr => by
      rw [one_mul]
      refine (compensated_rate hB (Icc_subset_Icc hs.1 hu.2 hr) (X r) (F r)).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM r hr)
        (mul_nonneg zero_le_two hB.factor_nonneg)) (norm_nonneg _))
  rw [intervalIntegral.integral_const_mul] at h
  simpa only [compensated, one_mul, restrict] using h

theorem compensated_antitone (hB : S.Bounds N) (hX : S.Orbit 0 X) :
    AntitoneOn (fun r => compensated b N (S.H r) (X r)) (Icc a t) := by
  intro s hs u hu hsu
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hX.continuous
  have hi : IntervalIntegrable (0 : ℝ → E) volume a t := intervalIntegrable_const
  have h := compensated_gain hB hX hi hs hu hsu (M := M)
    (fun _ hr => hM _ (Icc_subset_Icc hs.1 hu.2 hr))
  apply sub_nonpos.mp
  simpa only [Pi.zero_apply, norm_zero, intervalIntegral.integral_zero, mul_zero] using h

/-- Forward growth for a homogeneous orbit joining the terminal plane. -/
theorem forward (hB : S.Bounds N) (hX : S.Orbit 0 X)
    (hterminal : 0 ≤ energy (S.H t) (X t))
    (hs : s ∈ Icc a t) (hu : u ∈ Icc a t) (hsu : s ≤ u) :
    ‖X u‖ ≤ Real.sqrt (factor b N) * ‖X s‖ := by
  have ht := right_mem_Icc.mpr (hs.1.trans hs.2)
  have he := hterminal.trans (energy_antitone hB.pos.le hX hu ht hu.2)
  have hsq : ‖X u‖ ^ 2 ≤ (Real.sqrt (factor b N) * ‖X s‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hB.factor_nonneg]
    exact (le_add_of_nonneg_right (mul_nonneg hB.weight_nonneg he)).trans
      ((compensated_antitone hB hX hs hu hsu).trans
        (compensated_upper hB.pos (hB.normH s hs) _))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem forward_plane (hB : S.Bounds N) (hY : S.Orbit 0 Y) (hX : S.Orbit 0 X)
    (hterminal : S.NonnegOnPlane t (Y t))
    (hs : s ∈ Icc a t) (hu : u ∈ Icc a t) (hsu : s ≤ u)
    (horth : bracket S.J (Y s) (X s) = 0) :
    ‖X u‖ ≤ Real.sqrt (factor b N) * ‖X s‖ := by
  have ht := right_mem_Icc.mpr (hs.1.trans hs.2)
  exact forward hB hX (hterminal _ ((bracket_constant hY hX hs ht).trans horth)) hs hu hsu

theorem forward_normal (hB : S.Bounds N) (hY : S.Orbit 0 Y)
    (hterminal : S.NonnegOnPlane t (Y t))
    (hs : s ∈ Icc a t) (hu : u ∈ Icc a t) (hsu : s ≤ u) :
    ‖Y u‖ ≤ Real.sqrt (factor b N) * ‖Y s‖ :=
  forward_plane hB hY hY hterminal hs hu hsu (bracket_self _ _)

/-- The scalar maximum argument, including zero data. -/
private theorem absorb {R U G p Z₀ Z₁ : ℝ} (hR : 1 ≤ R) (hp : 0 ≤ p)
    (hg : G ≤ p) (h₀ : Z₀ ≤ R * p ^ 2)
    (h₁ : U ^ 2 - 3 * R * U * p ≤ Z₁) (hd : Z₁ - Z₀ ≤ 2 * R * U * G) :
    U ≤ 6 * R * p := by
  have hR₀ := zero_le_one.trans hR
  rcases le_or_gt U p with h | h
  · exact h.trans (le_mul_of_one_le_left hp (by linarith only [hR]))
  have hu := hp.trans_lt h
  apply (mul_le_mul_iff_left₀ hu).mp
  have hp2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.le hp) hR₀
  have hg' := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2 * R * U by positivity)
  linarith only [hp2, hg', h₀, h₁, hd]

/-- The forced estimate with an arbitrary common bound `p` on the initial
value, total input and transverse component. -/
theorem forced_bound (hat : a ≤ t) (hB : S.Bounds N) (hX : S.Orbit F X)
    (hF : IntervalIntegrable F volume a t)
    (hinit : ‖X a‖ ≤ p) (hint : (∫ r in a..t, ‖F r‖) ≤ p)
    (hlower : ∀ r ∈ Icc a t, -(3 * N * ‖X r‖ * p) ≤ energy (S.H r) (X r))
    (hu : u ∈ Icc a t) :
    ‖X u‖ ≤ 6 * factor b N * p := by
  have hp := (norm_nonneg _).trans hinit
  have ha := left_mem_Icc.mpr hat
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hat) hX.continuous.norm
  have hδ := compensated_gain hB hX hF ha hs hs.1 (M := ‖X s‖)
    (fun _ hr => hmax (Icc_subset_Icc_right hs.2 hr))
  have hg := (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    (.of_forall (fun _ => norm_nonneg _)) hF.norm).trans hint
  refine (show ‖X u‖ ≤ ‖X s‖ from hmax hu).trans ?_
  exact absorb (factor_one hB.pos N) hp hg
    ((compensated_upper hB.pos (hB.normH _ ha) (X a)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hinit 2) hB.factor_nonneg))
    (compensated_lower hB.pos hB.nonneg hp (hlower s hs)) hδ

end Evolution
end GsqgSingular.Hyperplane
