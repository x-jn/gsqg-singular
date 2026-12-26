module

public import GsqgSingular.HyperplaneWindow

@[expose] public section

/-!
# Propagating the estimates of the late comparison

The two low-frequency branches are treated separately before combining
their losses. In the purely forward branch the early estimate does not
involve the late forcing. The projected branch never multiplies the
late source by the ratio of the final and junction weights.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set GsqgSingular.Propagator

variable {E : Type*} [NormedAddCommGroup E]
variable {a t b e u N I J h r₀ C G η κ : ℝ}

theorem early_mass {F : ℝ → E} (hae : a ≤ e) (hF : IntervalIntegrable F volume a e)
    (hI : ∀ᵐ r, r ∈ Icc a e → ‖F r‖ ≤ I) :
    (∫ r in a..e, ‖F r‖) ≤ (e - a) * I := by
  have hi : IntervalIntegrable (fun _ => I) volume a e := intervalIntegrable_const
  refine (intervalIntegral.integral_mono_ae_restrict hae hF.norm hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hI] with r hr hr'
    exact hr' hr
  · rw [intervalIntegral.integral_const, smul_eq_mul]

def startFactor (b N : ℝ) := 6 * factor b N * Real.sqrt (factor b N)

theorem startFactor_nonneg (hb : 0 < b) (N : ℝ) : 0 ≤ startFactor b N :=
  mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (factor_one hb N))) (Real.sqrt_nonneg _)

variable [InnerProductSpace ℝ E] [CompleteSpace E]
variable {S : Evolution (Pair E) a t b} {Y : Pair E} {F : ℝ → Pair E}
variable {L : ℝ → Pair E →L[ℝ] Pair E} {P : Pair E →L[ℝ] Pair E}
variable {hL : ContinuousOn L (Icc e t)}

theorem projected_raw {ρ : ℝ → ℝ}
    (he : e ∈ Icc a t) (hB : S.Bounds N) (hy : Y ≠ 0)
    (ht : S.NonnegOnPlane t Y) (hp : ∀ x, P x = 0 ↔ bracket S.J Y x = 0)
    (w : Perturbation (S.restrict he.1 le_rfl) hL P κ ρ C η)
    (hF : IntervalIntegrable F volume a t)
    (hI : ∀ᵐ r, r ∈ Icc a e → ‖F r‖ ≤ I)
    (hJ : StarSource κ ρ e t J F) (hj : 0 ≤ J) :
    let X := S.pathTo hF t Y 0
    (∀ r ∈ Icc a e, ‖X r‖ ≤ startFactor b N * (2 * C * J * ρ e + (e - a) * I)) ∧
    (∀ r ∈ Icc e t, ‖X r‖ ≤ 2 * C * J * ρ r +
      Real.sqrt (factor b N) * (‖X e‖ + 2 * C * J * ρ e)) := by
  intro X
  have hat := he.1.trans he.2
  have hX : S.Orbit F X := S.pathTo_orbit hF hat t Y 0
  obtain ⟨Z,hZ,hz,_,hP⟩ := w.comparison hJ hj
  have hmatch : bracket S.J Y (X t) = bracket S.J Y (Z t) := by
    rw [(hp _).mp hP]
    exact (congrArg (bracket S.J Y) (S.pathTo_full hF hat Y 0 (right_mem_Icc.mpr hat))).trans
      (S.selected_terminal hat hy 0 hF)
  have hz₀ := hz e (left_mem_Icc.mpr he.2)
  constructor
  · intro r hr
    have hi := hF.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc he))
    have hline : ∃ c : ℝ, X a = c • S.J.op (S.auxiliary Y a) := by
      obtain ⟨c,hc⟩ := S.selected_line hat Y 0 hF
      exact ⟨c,(S.pathTo_full hF hat Y 0 (left_mem_Icc.mpr hat)).trans hc⟩
    have hY := S.auxiliary_orbit hat Y
    have h₀ := S.auxiliary_final hat Y
    refine (Evolution.early_bound hB hY (by rwa [h₀]) (by rwa [h₀]) hX hline he hi hZ
      (by rwa [h₀]) hr).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add hz₀ (early_mass he.1 hi hI))
      (startFactor_nonneg hB.pos N)
  · intro r hr
    have h := Evolution.comparison (hB.restrict he.1 le_rfl) (hX.restrict he.1 le_rfl he.2)
      hZ (Y := fun _ => Y) ht hmatch hr
    rw [add_comm (2 * C * J * ρ r)]
    exact (norm_le_norm_sub_add (X r) (Z r)).trans (add_le_add
      (h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz₀) (Real.sqrt_nonneg _))) (hz _ hr))

theorem forward_raw (he : e ∈ Icc a t) (hB : S.Bounds N) (hy : Y ≠ 0)
    (ht : S.NonnegOnPlane e Y) (hr₀ : 0 < r₀)
    (w : Perturbation (S.restrict he.1 le_rfl) hL 0 κ (radius h r₀) C η)
    (hG : 0 ≤ G)
    (hw : ∀ r ∈ Icc e t, ‖flow hL e r‖ ≤ G * (1 + (r - e)) * Real.exp (h * (r - e)))
    (hF : IntervalIntegrable F volume a t)
    (hI : ∀ᵐ r, r ∈ Icc a e → ‖F r‖ ≤ I)
    (hJ : StarSource κ (radius h r₀) e t J F) (hj : 0 ≤ J) :
    let X := S.pathTo hF e Y 0
    let ρ := radius h r₀
    (∀ r ∈ Icc a e, ‖X r‖ ≤ startFactor b N * ((e - a) * I)) ∧
    (∀ r ∈ Icc e t, ‖X r‖ ≤ 2 * C * J * ρ r +
      2 * (G * (1 + (t - e))) * ‖X e‖ * ρ r / ρ e) := by
  intro X ρ
  have hat := he.1.trans he.2
  have hX : S.Orbit F X := S.pathTo_orbit hF hat e Y 0
  constructor
  · intro r hr
    have hi := hF.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc he))
    have heq : X r = (S.restrict le_rfl he.2).selected Y 0 hi r :=
      S.pathTo_selected hF he Y 0 hi hr
    rw [heq]
    have h := Evolution.selected_bound (hB.restrict le_rfl he.2) hy ht 0 hi hr
    rw [dataSize,abs_zero, zero_div,zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (early_mass he.1 hi hI) (startFactor_nonneg hB.pos N))
  · intro r hr
    let M := G * (1 + (t - e)) * ‖X e‖ / ρ e
    have he₀ : 0 < ρ e := radius_pos hr₀ h e
    have ht₀ := sub_nonneg.mpr he.2
    have hM : 0 ≤ M := by unfold M; positivity
    have hb (v : ℝ) (hv : v ∈ Icc e t) : ‖flow hL e v (X e)‖ ≤ M * ρ v := by
      refine ((flow hL e v).le_of_opNorm_le (hw v hv) (X e)).trans ?_
      have h₁ := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) (sub_le_sub_right hv.2 e)) hG
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le) (norm_nonneg _)).trans_eq ?_
      unfold M
      rw [div_mul_eq_mul_div, eq_div_iff he₀.ne']
      have hx : Real.exp (h * (v - e)) * ρ e = ρ v := radius_shift _ _ _ _
      rw [← hx]
      ring
    refine (w.forward_bound hJ hj (hX.restrict he.1 le_rfl he.2) hM hb r hr).trans_eq ?_
    change (2 * C * J + 2 * M) * ρ r = _
    unfold M
    ring

/-- Only the cost of the late source is multiplied by its instantaneous
weight, while the early source can grow by the full weight ratio. -/
structure TwoBounds (a e t V D I J : ℝ) (ρ : ℝ → ℝ) (X : ℝ → Pair E) : Prop where
  early : ∀ r ∈ Icc a e, ‖X r‖ ≤ D * (I + J * ρ e)
  late : ∀ r ∈ Icc e t, ‖X r‖ ≤ V * J * ρ r + D * (J * ρ e + I * ρ r / ρ e)

def joiningLoss (B R T V W : ℝ) :=
  B * (V + T) + R * (B * (V + T) + V) + W * (B * (V + T))

variable {B R T V W : ℝ} {ρ : ℝ → ℝ} {X : ℝ → Pair E}

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem combine_projected (hB : 0 ≤ B) (hR : 0 ≤ R) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (hW : 0 ≤ W) (hi : 0 ≤ I) (hj : 0 ≤ J)
    (he : e ∈ Icc a t) (hρ : 0 < ρ e) (hmono : ∀ r ∈ Icc e t, ρ e ≤ ρ r)
    (hearly : ∀ r ∈ Icc a e, ‖X r‖ ≤ B * (V * J * ρ e + T * I))
    (hlate : ∀ r ∈ Icc e t, ‖X r‖ ≤ V * J * ρ r + R * (‖X e‖ + V * J * ρ e)) :
    TwoBounds a e t V (joiningLoss B R T V W) I J ρ X := by
  have hstart (r : ℝ) (hr : r ∈ Icc a e) :
      ‖X r‖ ≤ B * (V + T) * (I + J * ρ e) := by
    refine (hearly _ hr).trans ?_
    rw [mul_assoc B]
    refine mul_le_mul_of_nonneg_left ?_ hB
    linarith only [mul_nonneg hV hi, mul_nonneg hT (mul_nonneg hj hρ.le)]
  constructor
  · intro r hr
    have hd : B * (V + T) ≤ joiningLoss B R T V W := by
      unfold joiningLoss
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    exact (hstart _ hr).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  · intro r hr
    have hd : R * (B * (V + T) + V) ≤ joiningLoss B R T V W := by
      unfold joiningLoss
      exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    have he₀ := hstart e (right_mem_Icc.mpr he.1)
    have hm : I ≤ I * ρ r / ρ e := by
      rw [le_div_iff₀ hρ]
      exact mul_le_mul_of_nonneg_left (hmono r hr) hi
    refine (hlate r hr).trans (add_le_add le_rfl ?_)
    refine le_trans ?_ (mul_le_mul hd
      (show I + J * ρ e ≤ J * ρ e + I * ρ r / ρ e by linarith only [hm])
      (by positivity) (by unfold joiningLoss; positivity))
    rw [mul_assoc R]
    exact mul_le_mul_of_nonneg_left (by linarith only [he₀,mul_nonneg hV hi]) hR

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem combine_forward (hB : 0 ≤ B) (hR : 0 ≤ R) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (hW : 0 ≤ W) (hi : 0 ≤ I) (hj : 0 ≤ J)
    (he : e ∈ Icc a t) (hρ : ∀ r ∈ Icc e t, 0 < ρ r)
    (hearly : ∀ r ∈ Icc a e, ‖X r‖ ≤ B * (T * I))
    (hlate : ∀ r ∈ Icc e t, ‖X r‖ ≤ V * J * ρ r + W * ‖X e‖ * ρ r / ρ e) :
    TwoBounds a e t V (joiningLoss B R T V W) I J ρ X := by
  have he' := hρ e (left_mem_Icc.mpr he.2)
  have hstart : B * T ≤ B * (V + T) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hV) hB
  have hd₀ : 0 ≤ joiningLoss B R T V W := by unfold joiningLoss; positivity
  constructor
  · intro r hr
    have hd : B * T ≤ joiningLoss B R T V W := by
      unfold joiningLoss
      exact hstart.trans ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
    refine (hearly r hr).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul hd (le_add_of_nonneg_right (by positivity)) hi hd₀
  · intro r hr
    have hd : W * (B * T) ≤ joiningLoss B R T V W := by
      unfold joiningLoss
      exact (mul_le_mul_of_nonneg_left hstart hW).trans (le_add_of_nonneg_left (by positivity))
    have hr' := hρ r hr
    have he₀ := hearly e (right_mem_Icc.mpr he.1)
    refine (hlate r hr).trans (add_le_add le_rfl ?_)
    refine le_trans ?_ (mul_le_mul hd (le_add_of_nonneg_left
      (show 0 ≤ J * ρ e by positivity)) (by positivity) hd₀)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he₀ hW) hr'.le) he'.le).trans_eq ?_
    ring

theorem radius_mono (hh : 0 ≤ h) (hr₀ : 0 < r₀) : Monotone (radius h r₀) :=
  fun _ _ huv => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hh)) hr₀.le

end GsqgSingular.Hyperplane
