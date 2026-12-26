/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedPath
public import GsqgSingular.CausalObserved
public import GsqgSingular.FrameGrowth

@[expose] public section

/-!
# Time control of the central gradient by transport

We use the full-plane representation on the periodic lift. Moving the
labels in the integral uses the unit Jacobian, so the derivative falls
on the kernel and no spatial derivative of the transported profile is
lost. The argument also applies on a slowed clock. Only the velocity on
the nonconstant labels has to satisfy the radial bound.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.Causal.Observed
open PV PV.Convolution TorusFlow FlowJacobian

variable {α D T s t : ℝ} {u : Velocity} {g : Field}

theorem farMass_half (α δ : ℝ) (hδ : 0 < δ) :
    farMass (α+1) (δ/2) = 2 * Real.pi / α * (1/2 : ℝ)^(-α) * δ^(-α) := by
  rw [farMass, show 1-(α+1) = -α by ring, add_sub_cancel_right,
    show δ/2 = (1/2)*δ by ring, Real.mul_rpow (by norm_num) hδ.le]
  ring

private theorem label_value (h : Regular T u) (g : Field) (a b : Time T) (y : Point) :
    passive h g b (flow h a b y) = passive h g a y := by
  have h₁ := passive_trace h g (trace_solves h a y) b.property
  have h₂ := passive_trace h g (trace_solves h a y) a.property
  rw [trace_start] at h₂
  exact h₁.trans h₂.symm

private theorem flat_bound {a : ℝ} (ha : a ∈ Icc 0 1) : |a - 1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩

/-- The width at the initial endpoint controls this short-time difference.
There is no regularity requirement on its variation in between. -/
theorem gradient_transport (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T D s t : ℝ} {u : Velocity} (h : Regular T u) (g : Field)
      (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T),
      s ≤ t → 0 ≤ D → D * (t-s) ≤ 1/8 →
      UnitJacobian (flow h ⟨s,hs⟩ ⟨t,ht⟩) →
      ∀ δ ε : ℝ, 0 < δ → 0 < ε →
      SmoothPeriodic (passive h g s) → SmoothPeriodic (passive h g t) →
      (∀ z, passive h g s z ∈ Icc 0 1) → (∀ z, passive h g t z ∈ Icc 0 1) →
      (∀ z, radius z ≤ δ/2 → passive h g s z = 1) →
      (∀ z, radius z ≤ ε/2 → passive h g t z = 1) →
      (∀ r ∈ Icc s t, ∀ z, passive h g r z ≠ 1 → ‖u r z‖ ≤ D * radius z) →
      ‖fderiv ℝ (Synthesis.velocity α (passive h g t)) 0 -
       fderiv ℝ (Synthesis.velocity α (passive h g s)) 0‖ ≤ C * D * δ^(-α) * (t-s) := by
  obtain ⟨C,hC,hvar⟩ := entry_variation ha
  have hα : 0 < α := zero_lt_one.trans ha
  refine ⟨2*C * (2*Real.pi/α) * (1/2 : ℝ)^(-α), by positivity, ?_⟩
  intro T D s t u h g hs ht hst hD hsmall hj δ ε hδ hε hqs hqt hbs hbt hzs hzt hv
  let a : Time T := ⟨s,hs⟩
  let b : Time T := ⟨t,ht⟩
  let q := passive h g
  let E := flow h a b
  let e : Point ≃ᵐ Point := ⟨E,hj.preserving.measurable,hj.inverse.preserving.measurable⟩
  have he : MeasurableEmbedding E := e.measurableEmbedding
  have hpres : MeasurePreserving E := hj.preserving
  let M := fun r => fderiv ℝ (Synthesis.velocity α (q r)) 0
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
  have heq (r) (hr : r ∈ Icc s t) (y : Point) : q r (tracePath h a y r) = q s y :=
    label_value h g a ⟨r,hsub hr⟩ y
  have hentry (i : Bool) (v : Point) (hv1 : ‖v‖ = 1) :
      |component i (M t v) - component i (M s v)| ≤ C * D * (t-s) * farMass (α+1) (δ/2) := by
    let F := fun r y => (q r y - 1) * entryKernel α i v y
    have his : Integrable (F s) :=
      weighted_integrable ha (show 0 < δ/2 by positivity)
        (hqs.1.continuous.measurable.sub measurable_const) (fun y hy => sub_eq_zero.mpr (hzs y hy))
        (fun y => flat_bound (hbs y)) i v
    have hit : Integrable (F t) :=
      weighted_integrable ha (show 0 < ε/2 by positivity)
        (hqt.1.continuous.measurable.sub measurable_const) (fun y hy => sub_eq_zero.mpr (hzt y hy))
        (fun y => flat_bound (hbt y)) i v
    have hmeas (r) (hr : SmoothPeriodic (q r)) : Measurable (F r) :=
      (hr.1.continuous.measurable.sub measurable_const).mul (entryKernel_measurable α i v)
    have hd : Measurable (fun y => F t (E y) - F s y) :=
      ((hmeas t hqt).comp he.measurable).sub (hmeas s hqs)
    have hid : Integrable (fun y => F t (E y)) :=
      (hpres.integrable_comp_emb he).mpr hit
    have hdiff (y : Point) : F t (E y) - F s y =
        (q s y - 1) * (entryKernel α i v (E y) - entryKernel α i v y) := by
      have he' : q t (E y) = q s y := label_value h g a b y
      unfold F
      rw [he', mul_sub]
    have hz (y) (hy : radius y ≤ δ/2) : F t (E y) - F s y = 0 := by
      rw [hdiff, show q s y = 1 from hzs y hy, sub_self, zero_mul]
    have hb (y) (hy : δ/2 < radius y) :
        |F t (E y) - F s y| ≤ C * D * (t-s) * radius y ^ (-2-α) := by
      rw [hdiff, abs_mul]
      by_cases hy' : q s y = 1
      · rw [hy', sub_self, abs_zero, zero_mul]
        have ht' := sub_nonneg.mpr hst
        have hr := radius_nonneg y
        positivity
      have hpath (r) (hr : r ∈ Icc s t) :
          HasDerivWithinAt (tracePath h a y) (u r (tracePath h a y r)) (Icc s t) r :=
        (trace_solves h a y r (hsub hr)).mono hsub
      have hu' (r) (hr : r ∈ Icc s t) :
          ‖u r (tracePath h a y r)‖ ≤ D * radius (tracePath h a y r) :=
        hv r hr _ (fun hv' => hy' ((heq r hr y).symm.trans hv'))
      have hstart : tracePath h a y s = y := trace_start h a y
      have hx := hvar hD hst hsmall hpath hu'
        (by rw [hstart]; exact lt_trans (by positivity) hy) i v
      rw [hstart,hv1,mul_one] at hx
      exact (mul_le_of_le_one_left (abs_nonneg _) (flat_bound (hbs y))).trans hx
    have htail := (tail_integral ha (by positivity : 0 < δ/2) hd hz hb).2
    have ht' : component i (M t v) = ∫ y, F t y :=
      gradient_flat ha hu (by positivity : 0 < ε/2) hqt hzt hbt i v
    have hs' : component i (M s v) = ∫ y, F s y :=
      gradient_flat ha hu (by positivity : 0 < δ/2) hqs hzs hbs i v
    rw [ht',hs',← hpres.integral_comp he (F t),← integral_sub hid his]
    exact htail
  have hbox : FirstStretch.Box (M t - M s) (C * D * (t-s) * farMass (α+1) (δ/2)) :=
    ⟨hentry false (1,0) (by simp), hentry false (0,1) (by simp),
      hentry true (1,0) (by simp), hentry true (0,1) (by simp)⟩
  exact hbox.opNorm.trans_eq (by rw [farMass_half α δ hδ]; ring)

end GsqgSingular.Causal.Observed
