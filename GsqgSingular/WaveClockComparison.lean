/- Jianuo Xu, 2026. CC BY 4.0. Uses the clock extension of
   x-jn/gsqg-blowup, Gsqg/ClockContinuity.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.ClockContinuity
public import GsqgSingular.WaveClockTransport

@[expose] public section

/-!
# A quantitative comparison of moving inverse clocks

Only the overlapping late intervals are compared. The cost of clipping
the inverse at two different left endpoints is at most the distance
between these endpoints. No lower speed bound before either endpoint
is involved.
-/

noncomputable section
namespace GsqgSingular.TimeChange

open Set MeasureTheory GsqgSingular.ClockContinuity

variable {a b T K D s r : ℝ} {v w : ℝ → ℝ}

/-- Quantitative stability of the entering time. If r is the crossing
for a second frequency at the same target, only the logarithmic error of
the two frequencies at r is needed. -/
theorem crossing_dist {f k : ℝ} {g χ : ℝ → ℝ} (hf : 0 < f) (hk : 0 < k)
    (hg : ∀ t ∈ Icc a T, 0 < g t)
    (hd : ∀ t ∈ Icc a T, HasDerivWithinAt g (χ t * g t) (Icc a T) t)
    (hχ : ∀ t ∈ Icc a T, k ≤ χ t) (hs : s ∈ Icc a T) (hr : r ∈ Icc a T) :
    |s-r| ≤ |Real.log (freq f T g r) - Real.log (freq f T g s)| / (2*k) := by
  have hT := hg T ⟨hs.1.trans hs.2,le_rfl⟩
  have dl (t) (ht : t ∈ Icc a T) : HasDerivWithinAt (fun u => -Real.log (freq f T g u))
      (2 * χ t) (Icc a T) t := by
    have hp := freq_pos hf hT (hg t ht)
    refine (((freq_derivative f T (hg t ht) (hd t ht)).log hp.ne').neg).congr_deriv ?_
    field_simp
  have hb (t) (ht : t ∈ Icc a T) : 2 * k ≤ 2 * χ t :=
    mul_le_mul_of_nonneg_left (hχ t ht) (by norm_num)
  rw [le_div_iff₀ (by positivity),mul_comm]
  rcases le_total r s with hrs | hsr
  · rw [abs_of_nonneg (sub_nonneg.mpr hrs)]
    linarith only [line_bound dl hb hr hs hrs,
      le_abs_self (Real.log (freq f T g r) - Real.log (freq f T g s))]
  · rw [abs_sub_comm s r,abs_of_nonneg (sub_nonneg.mpr hsr),abs_sub_comm]
    linarith only [line_bound dl hb hs hr hsr,
      le_abs_self (Real.log (freq f T g s) - Real.log (freq f T g r))]

theorem Change.inverse_dist (h : Change a T v)
    (hi : ∀ s ∈ span a T v, (v (physical a T v s))⁻¹ ≤ K)
    (hs : s ∈ span a T v) (hr : r ∈ span a T v) :
    |physical a T v s - physical a T v r| ≤ K * |s - r| := by
  have hd : ∀ t ∈ span a T v, HasDerivWithinAt (physical a T v)
      ((fun z => (v (physical a T v z))⁻¹) t) (span a T v) t := h.inverse_derivative
  have hb (t) (ht : t ∈ span a T v) : ‖(v (physical a T v t))⁻¹‖ ≤ K := by
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (h.pos _ (h.back ht)))]
    exact hi _ ht
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun z => (v (physical a T v z))⁻¹) hd hb hr hs

private theorem one_sided (h : Change a T v) (h' : Change b T w)
    (hi : ∀ s ∈ span b T w, (w (physical b T w s))⁻¹ ≤ K)
    (hk : 0 ≤ K) (hd : 0 ≤ D)
    (hc : ∀ t ∈ Icc (max a b) T, clock T v t - clock T w t ≤ D) (hs : s ≤ 0) :
    physical b T w (max s (clock T w b)) - physical a T v (max s (clock T v a)) ≤
      |b-a| + K * D := by
  let x := physical a T v (max s (clock T v a))
  let z := max x b
  have hm : max s (clock T v a) ∈ span a T v :=
    ⟨le_max_right _ _, max_le hs h.zero_mem.1⟩
  have hx : x ∈ Icc a T := h.back hm
  have hz : z ∈ Icc (max a b) T :=
    ⟨max_le_max hx.1 le_rfl,max_le hx.2 h'.start⟩
  have hzv : z ∈ Icc a T := ⟨(le_max_left _ _).trans hz.1,hz.2⟩
  have hzw : z ∈ Icc b T := ⟨(le_max_right _ _).trans hz.1,hz.2⟩
  have hzx : z - x ≤ |b-a| := by
    rw [sub_le_iff_le_add]
    exact max_le (le_add_of_nonneg_left (abs_nonneg _))
      (by linarith only [le_abs_self (b-a),hx.1])
  have hkd := mul_nonneg hk hd
  rcases le_total s (clock T w b) with hlo|hlo
  · rw [max_eq_right hlo,h'.left (left_mem_Icc.mpr h'.start)]
    change b - x ≤ _
    linarith only [hzw.1,hzx,hkd]
  rw [max_eq_left hlo]
  have hsm : s ∈ span b T w := ⟨hlo,hs⟩
  let y := physical b T w s
  have hy : y ∈ Icc b T := h'.back hsm
  change y - x ≤ _
  rcases le_total y z with hyz|hzy
  · linarith only [hyz,hzx,hkd]
  have hvz : s ≤ clock T v z :=
    (le_max_left _ _).trans ((h.right hm).symm.trans_le
      (h.strict.monotoneOn hx hzv (le_max_left _ _)))
  have hwz : clock T w z ≤ s := (h'.strict.monotoneOn hzw hy hzy).trans_eq (h'.right hsm)
  have hdz := h'.inverse_dist hi hsm (h'.forward hzw)
  rw [h'.left hzw,abs_of_nonneg (sub_nonneg.mpr hwz)] at hdz
  have hyd : y - z ≤ K * D := (le_abs_self _).trans (hdz.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hvz,hc _ hz]) hk))
  linarith only [hyd,hzx]

/-- Uniform comparison on the entire half-line of nonpositive clock
times. Clipping at the initial time is part of the definition of inverse. -/
theorem Change.compare_clipped (h : Change a T v) (h' : Change b T w)
    (hi : ∀ s ∈ span a T v, (v (physical a T v s))⁻¹ ≤ K)
    (hi' : ∀ s ∈ span b T w, (w (physical b T w s))⁻¹ ≤ K)
    (hc : ∀ t ∈ Icc (max a b) T, |clock T v t - clock T w t| ≤ D) (hs : s ≤ 0) :
    |physical a T v (max s (clock T v a)) - physical b T w (max s (clock T w b))| ≤
      |a-b| + K * D := by
  have hk : 0 ≤ K := (inv_pos.mpr (h.pos _ (h.back h.zero_mem))).le.trans (hi _ h.zero_mem)
  have hd := (abs_nonneg _).trans (hc T (right_mem_Icc.mpr (max_le h.start h'.start)))
  apply abs_sub_le_iff.mpr
  constructor
  · apply one_sided h' h hi hk hd _ hs
    intro t ht
    rw [max_comm] at ht
    exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hc _ ht))
  · rw [abs_sub_comm a b]
    exact one_sided h h' hi' hk hd (fun t ht => (le_abs_self _).trans (hc t ht)) hs

/-- The bound applies to the common extension used for continuous
dependence on the data. -/
theorem Late.compare_inverse {X : Type*} {u : X → ℝ → ℝ} {t : X → ℝ} {x y : X}
    {α C l Q S f A : ℝ} {g b₀ bstar : X → ℝ → ℝ}
    (h : Late (t x) T α C l Q S f (g x) (b₀ x) (bstar x) (u x) A)
    (h' : Late (t y) T α C l Q S f (g y) (b₀ y) (bstar y) (u y) A)
    (hc : ∀ r ∈ Icc (max (t x) (t y)) T, |clock T (u x) r - clock T (u y) r| ≤ D)
    (hs : s ≤ 0) :
    |inverse T u t x s - inverse T u t y s| ≤ |t x - t y| + Q ^ A * D :=
  h.rescale.compare_clipped h'.rescale (fun _ hr => (h.control _ hr).2)
    (fun _ hr => (h'.control _ hr).2) hc hs

end GsqgSingular.TimeChange
