module

public import GsqgSingular.StrictPeakLimit

@[expose] public section

/-!
# The terminal scalar has no new maxima

Near a point outside the period lattice, use a compact ball missing the
lattice. Bounded speed keeps a short backward trajectory inside the ball.
Its scalar value is therefore bounded by the maximum on this ball at a
fixed earlier time. This supplies a positive deficit uniform in a space-time
neighbourhood up to the endpoint, without a terminal inverse flow.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StrictPeak
open TorusFlow StripLimit

variable {α S s t M : ℝ} {f : Field} {χ : Path} {v : Velocity}
  {z : Field} {A B : ℝ → ℝ} {x : Point}

theorem earlier_value (h : Solves α f t χ v) (hs : s ∈ Icc 0 t)
    (hv : ∀ r ∈ Icc 0 t, ∀ y, ‖v r y‖ ≤ M) (x : Point) :
    ∃ y, dist y x ≤ M * (t-s) ∧ χ t x = χ s y := by
  have ht : t ∈ Icc 0 t := right_mem_Icc.mpr h.positive.le
  obtain ⟨X,hX,hder⟩ := exists_trajectory (of_solves h) ht x
  have hd := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := X) (f' := fun r => v r (X r)) hder (fun r hr => hv r hr _) hs ht
  have hc := (transported h hder ht).trans (transported h hder hs).symm
  rw [hX] at hc
  rw [hX,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)] at hd
  exact ⟨X s,by rw [dist_comm,dist_eq_norm]; exact hd,hc⟩

theorem Outcome.terminal_gap (o : Outcome α S f χ v z M A B) (hx : x ∉ range lattice) :
    ∃ r > 0, ∃ d > 0, ∀ᶠ t in 𝓝[<] S, ∀ y ∈ Metric.closedBall x r,
      χ t y ≤ f 0 - d := by
  have hS := o.blowup.2.1
  have hf := o.blowup.1.regular
  have hU : {y | f y < f 0} ∈ 𝓝 x :=
    (isOpen_lt hf.1.continuous continuous_const).mem_nhds (o.peak x hx)
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  have hnear : Tendsto (fun u : ℝ => M * (S-u)) (𝓝[<] S) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ => M * (S-u)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    have hh : Tendsto (fun u : ℝ => M * (S-u)) (𝓝[<] S) (𝓝 (M*(S-S))) :=
      hc.continuousWithinAt.tendsto
    simpa only [sub_self,mul_zero] using hh
  have hmem : ∀ᶠ s in 𝓝[<] S, s ∈ Ioo 0 S := Ioo_mem_nhdsLT hS
  obtain ⟨s,hs,hsmall⟩ := (hmem.and (hnear.eventually (gt_mem_nhds (half_pos hr)))).exists
  change M * (S-s) < r/2 at hsmall
  have sol (u : ℝ) (hu : u ∈ Ioo 0 S) := o.maximal.solves u hu.1
    (((ENNReal.ofReal_lt_ofReal_iff hS).mpr hu.2).trans_eq o.blowup.2.2.1.symm)
  have hc := (Lifetime.slice (sol s hs) (right_mem_Icc.mpr hs.1.le)).1.continuous
  obtain ⟨p,hp,hm⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x,Metric.mem_closedBall_self hr.le⟩ hc.continuousOn
  have hp' : p ∉ range lattice := by
    intro h
    exact (show f p < f 0 from hball hp).ne ((o.peak.eq_iff hf.2 p).mpr h)
  have hmax := o.strict s ⟨hs.1.le,hs.2⟩ p hp'
  rw [o.value s ⟨hs.1.le,hs.2⟩] at hmax
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (o.velocity.2.2.2.2.1 0 (left_mem_Icc.mpr hS.le) 0)
  refine ⟨r/2,half_pos hr,f 0 - χ s p,sub_pos.mpr hmax,?_⟩
  filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
  intro y hy
  have hts := sol t ⟨hs.1.trans ht.1,ht.2⟩
  obtain ⟨q,hq,he⟩ := earlier_value hts (show s ∈ Icc 0 t from ⟨hs.1.le,ht.1.le⟩)
    (fun u hu => o.velocity.2.2.2.2.1 u (Icc_subset_Icc_right ht.2.le hu)) y
  rw [he,sub_sub_cancel]
  apply hm
  rw [Metric.mem_closedBall]
  refine (dist_triangle _ y _).trans ?_
  have hq' := hq.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le s) hM)
  linarith only [hsmall,hq',Metric.mem_closedBall.mp hy]

theorem Outcome.terminal_peak (o : Outcome α S f χ v z M A B) : Peak z := by
  intro x hx
  obtain ⟨r,hr,d,hd,hgap⟩ := o.terminal_gap hx
  rw [o.terminal_value]
  exact (le_of_tendsto (o.trace.tendsto_at x)
    (hgap.mono fun _ h => h x (Metric.mem_closedBall_self hr.le))).trans_lt
      (sub_lt_self _ hd)

theorem Outcome.closed_peak (o : Outcome α S f χ v z M A B) (t : ℝ) (ht : t ∈ Icc 0 S) :
    Peak (closeScalar S χ z t) ∧
    (∀ y, closeScalar S χ z t y = closeScalar S χ z t 0 ↔ y ∈ range lattice) ∧
    ∀ y : Quotient.Torus, y ≠ 0 →
      Quotient.descend (closeScalar S χ z t) y < Quotient.descend (closeScalar S χ z t) 0 := by
  have hh : Peak (closeScalar S χ z t) ∧ Periodic (closeScalar S χ z t) := by
    rcases ht.2.eq_or_lt with he|hl
    · subst t
      rw [show closeScalar S χ z S = z by simp [closeScalar]]
      exact ⟨o.terminal_peak,o.periodic⟩
    obtain ⟨s,h₁,h₂⟩ := exists_between hl
    have hs := o.maximal.solves s (ht.1.trans_lt h₁)
      (((ENNReal.ofReal_lt_ofReal_iff o.blowup.2.1).mpr h₂).trans_eq o.blowup.2.2.1.symm)
    rw [show closeScalar S χ z t = χ t from ite_eq_left hl]
    exact ⟨o.strict t ⟨ht.1,hl⟩,hs.periodic t ⟨ht.1,h₁.le⟩⟩
  exact ⟨hh.1,hh.1.eq_iff hh.2,(Quotient.strict_iff hh.2).mp hh.1⟩

end GsqgSingular.StrictPeak
