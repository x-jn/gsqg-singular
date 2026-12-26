module

public import GsqgSingular.HyperplaneHermitianTarget

@[expose] public section

/-! # The moving complex hyperplane

The extra rotation is multiplication by i on the real Hilbert space.
The terminal condition is allowed any isotropic complex normal. The
energy only needs to be nonnegative on the complex hyperplane.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory Filter GsqgSingular.Propagator
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a t b N s u : ℝ} {X Y F : ℝ → E} {x y : E} {z : ℂ}

structure Compatible (S : Evolution E a t b) (I : Rotation E) : Prop where
  commJ : ∀ x, I.op (S.J.op x) = S.J.op (I.op x)
  commH : ∀ r ∈ Icc a t, ∀ x, I.op (S.H r x) = S.H r (I.op x)

namespace Evolution

def NonnegOnComplexPlane (S : Evolution E a t b) (I : Rotation E) (s : ℝ) (y : E) : Prop :=
  ∀ x, hBracket S.J I y x = 0 → 0 ≤ energy (S.H s) x

end Evolution

namespace Compatible

variable {S : Evolution E a t b} {I : Rotation E} (c : Compatible S I)
include c

theorem orbit (hY : S.Orbit 0 Y) : S.Orbit 0 (fun r => I.op (Y r)) := by
  refine ⟨I.op.lipschitzWith.comp_absolutelyContinuousOnInterval hY.1,?_⟩
  filter_upwards [hY.2] with r hr hr'
  have hd := I.op.hasFDerivAt.comp_hasDerivAt r (hr hr')
  simp only [Pi.zero_apply,add_zero,Evolution.A,generator_apply,map_smul,c.commJ,
    c.commH r hr'] at hd ⊢
  exact hd

theorem bracket_integral (hY : S.Orbit 0 Y) (hX : S.Orbit F X)
    (hF : IntervalIntegrable F volume a t) (hs : s ∈ Icc a t) (hu : u ∈ Icc a t) :
    hBracket S.J I (Y u) (X u) - hBracket S.J I (Y s) (X s) =
      ∫ r in s..u, hBracket S.J I (Y r) (F r) := by
  have hi := (hBracket_integrable S.J I hY.1.continuousOn hF).mono_set
    (uIcc_subset_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc hu))
  apply Complex.ext
  · have he := Complex.reCLM.intervalIntegral_comp_comm hi
    exact (Evolution.bracket_integral (c.orbit hY) hX hs hu).trans he
  · have he := Complex.imCLM.intervalIntegral_comp_comm hi
    refine Eq.trans ?_ he
    change -bracket S.J (Y u) (X u) - -bracket S.J (Y s) (X s) =
      ∫ r in s..u, -bracket S.J (Y r) (F r)
    rw [intervalIntegral.integral_neg,← Evolution.bracket_integral hY hX hs hu]
    ring

theorem monotonicity_ae (hat : a ≤ t) (hY : S.Orbit 0 Y)
    (hX : S.Orbit F X) (hF : IntervalIntegrable F volume a t) :
    ∀ᵐ r, r ∈ Icc a t →
      HasDerivAt (fun u => hBracket S.J I (Y u) (X u)) (hBracket S.J I (Y r) (F r)) r ∧
      ∃ d : ℝ, HasDerivAt (fun u => energy (S.H u) (X u)) d r ∧
        d ≤ -b * ‖X r‖ ^ 2 + 2 * ⟪S.H r (X r),F r⟫ := by
  filter_upwards [Evolution.monotonicity_ae hat hY hX hF,
    Evolution.monotonicity_ae hat (c.orbit hY) hX hF] with r h₁ h₂ hr
  refine ⟨?_,(h₁ hr).2⟩
  have he (y x : E) : hBracket S.J I y x =
      Complex.ofRealCLM (bracket S.J (I.op y) x) -
        Complex.I • Complex.ofRealCLM (bracket S.J y x) := by
    apply Complex.ext <;> simp [hBracket]
  simp only [he]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (h₂ hr).1).sub
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (h₁ hr).1).const_smul Complex.I)

theorem target (hY : S.Orbit 0 Y) (hX : S.Orbit F X)
    (hF : IntervalIntegrable F volume a t) (hz : hBracket S.J I (Y t) (X t) = z)
    (hs : s ∈ Icc a t) :
    hBracket S.J I (Y s) (X s) = hTarget S.J I Y F t z s := by
  rw [hTarget,← c.bracket_integral hY hX hF hs (right_mem_Icc.mpr (hs.1.trans hs.2)),
    hz,sub_sub_cancel]

variable [CompleteSpace E]

theorem flow_bracket (hY : S.Orbit 0 Y) (hs : s ∈ Icc a t) (hu : u ∈ Icc a t)
    (x : E) : hBracket S.J I (Y u) (flow S.contA s u x) = hBracket S.J I (Y s) x :=
  Complex.ext (Evolution.flow_bracket (c.orbit hY) hs hu x)
    (congrArg Neg.neg (Evolution.flow_bracket hY hs hu x))

theorem nonneg_earlier (hb : 0 ≤ b) (hY : S.Orbit 0 Y)
    (ht : S.NonnegOnComplexPlane I t (Y t)) (hs : s ∈ Icc a t) :
    S.NonnegOnComplexPlane I s (Y s) := by
  intro x hx
  exact (ht _ ((c.flow_bracket hY hs (right_mem_Icc.mpr (hs.1.trans hs.2)) x).trans hx)).trans
    (S.flow_energy hb hs (right_mem_Icc.mpr hs.2) x)

theorem hyperplane (hB : S.Bounds N) (hy : hBracket S.J I y y = 0)
    (ht : S.NonnegOnComplexPlane I t y) (hs : s ∈ Icc a t) :
    S.NonnegOnComplexPlane I s (S.auxiliary y s) ∧
    ∀ u ∈ Icc s t,
      (∀ x, hBracket S.J I (S.auxiliary y s) x = 0 →
        ‖flow S.contA s u x‖ ≤ Real.sqrt (factor b N) * ‖x‖) ∧
      ‖S.auxiliary y u‖ ≤ Real.sqrt (factor b N) * ‖S.auxiliary y s‖ := by
  have hat := hs.1.trans hs.2
  have hY := S.auxiliary_orbit hat y
  have hterm : S.NonnegOnComplexPlane I t (S.auxiliary y t) := by
    rwa [S.auxiliary_final hat]
  refine ⟨c.nonneg_earlier hB.pos.le hY hterm hs,fun u hu => ⟨?_,?_⟩⟩
  · intro x hx
    have he := hterm _ ((c.flow_bracket hY hs (right_mem_Icc.mpr hat) x).trans hx)
    have hb := Evolution.forward hB (S.flow_orbit hs x) he hs
      (Icc_subset_Icc_left hs.1 hu) hu.1
    simpa only [flow_self S.contA hs] using hb
  · have he : 0 ≤ energy (S.H t) (S.auxiliary y t) := by
      rw [S.auxiliary_final hat]
      exact ht y hy
    exact Evolution.forward hB hY he hs (Icc_subset_Icc_left hs.1 hu) hu.1

end Compatible

namespace Evolution

variable [CompleteSpace E]

def hInitial (S : Evolution E a t b) (I : Rotation E) (y : E) (z : ℂ) (F : ℝ → E) :=
  hNormal S.J I (S.auxiliary y a) (hTarget S.J I (S.auxiliary y) F t z a)

def hSelected (S : Evolution E a t b) (I : Rotation E) (y : E) (z : ℂ)
    (hF : IntervalIntegrable F volume a t) := solveInt S.contA hF a (S.hInitial I y z F)

theorem hSelected_orbit (S : Evolution E a t b) (I : Rotation E) (hat : a ≤ t)
    (y : E) (z : ℂ) (hF : IntervalIntegrable F volume a t) :
    S.Orbit F (S.hSelected I y z hF) := by
  have h := solveInt_solves S.contA hF (left_mem_Icc.mpr hat) (S.hInitial I y z F)
  exact ⟨h.1,h.2.2⟩

theorem hSelected_initial (S : Evolution E a t b) (I : Rotation E) (hat : a ≤ t)
    (y : E) (z : ℂ) (hF : IntervalIntegrable F volume a t) :
    S.hSelected I y z hF a = S.hInitial I y z F :=
  solveInt_self S.contA hF (left_mem_Icc.mpr hat) _

end Evolution

namespace Compatible

variable [CompleteSpace E] {S : Evolution E a t b} {I : Rotation E} (c : Compatible S I)
include c

theorem terminal (hat : a ≤ t) (hy : y ≠ 0) (z : ℂ)
    (hF : IntervalIntegrable F volume a t) :
    hBracket S.J I y (S.hSelected I y z hF t) = z := by
  have ha := left_mem_Icc.mpr hat
  have h := c.bracket_integral (S.auxiliary_orbit hat y) (S.hSelected_orbit I hat y z hF)
    hF ha (right_mem_Icc.mpr hat)
  rw [S.auxiliary_final hat,S.hSelected_initial I hat,Evolution.hInitial,
    hNormal_bracket _ _ (S.auxiliary_nonzero hy ha),hTarget] at h
  rw [sub_eq_iff_eq_add] at h
  exact h.trans (by abel)

theorem minimum (hat : a ≤ t) (hy : y ≠ 0) (hX : S.Orbit F X)
    (hF : IntervalIntegrable F volume a t) (hterm : hBracket S.J I y (X t) = z) :
    ‖S.hInitial I y z F‖ ≤ ‖X a‖ ∧
      (‖X a‖ ≤ ‖S.hInitial I y z F‖ → X a = S.hInitial I y z F) := by
  have ha := left_mem_Icc.mpr hat
  have hne := S.auxiliary_nonzero hy ha
  have h := c.target (S.auxiliary_orbit hat y) hX hF
    (z := z) (by rwa [S.auxiliary_final hat]) ha
  exact ⟨hNormal_min _ _ hne h,hNormal_unique _ _ hne h⟩

/-- Full complex ev:bound, with only isotropy and positivity on the
complex kernel imposed at the terminal time. -/
theorem selected_bound (hB : S.Bounds N) (hy : y ≠ 0)
    (hi : hBracket S.J I y y = 0) (ht : S.NonnegOnComplexPlane I t y)
    (z : ℂ) (hF : IntervalIntegrable F volume a t) (hu : u ∈ Icc a t) :
    ‖S.hSelected I y z hF u‖ ≤ 6 * factor b N * Real.sqrt (factor b N) * hData a t y z F := by
  let Y := S.auxiliary y
  let X := S.hSelected I y z hF
  let P := Real.sqrt (factor b N) * hData a t y z F
  have hat := hu.1.trans hu.2
  have ha := left_mem_Icc.mpr hat
  have hY : S.Orbit 0 Y := S.auxiliary_orbit hat y
  have hX : S.Orbit F X := S.hSelected_orbit I hat y z hF
  have hfin : Y t = y := S.auxiliary_final hat y
  have hne : ∀ r ∈ Icc a t, Y r ≠ 0 := fun _ hr => S.auxiliary_nonzero hy hr
  have hprop : ∀ r ∈ Icc a t, ∀ v ∈ Icc a t, r ≤ v →
      ‖Y v‖ ≤ Real.sqrt (factor b N) * ‖Y r‖ := fun _ hr _ hv hrv =>
    ((c.hyperplane hB hi ht hr).2 _ ⟨hrv,hv.2⟩).2
  have hn (r : ℝ) (hr : r ∈ Icc a t) : ‖hTarget S.J I Y F t z r‖ / ‖Y r‖ ≤ P := by
    have h := hTarget_bound S.J I (Real.sqrt_nonneg _) hY.1.continuousOn hne hprop hF z hr
    rwa [hfin] at h
  have hinit : ‖X a‖ ≤ P := by
    unfold X
    rw [S.hSelected_initial I hat,Evolution.hInitial,hNormal_norm _ _ (hne _ ha)]
    exact hn _ ha
  have hint : (∫ r in a..t, ‖F r‖) ≤ P :=
    (le_add_of_nonneg_left (div_nonneg (norm_nonneg z) (norm_nonneg y))).trans
      (le_mul_of_one_le_left (hData_nonneg hat y z F) (sqrt_factor_one hB.pos N))
  have hz : hBracket S.J I (Y t) (X t) = z := by
    rw [hfin]
    exact c.terminal hat hy z hF
  have hl (r : ℝ) (hr : r ∈ Icc a t) : -(3 * N * ‖X r‖ * P) ≤ energy (S.H r) (X r) := by
    refine hEnergy_lower S.J I (hB.normH _ hr) (hne _ hr) (c.hyperplane hB hi ht hr).1 _ ?_
    rw [c.target hY hX hF hz hr]
    exact hn _ hr
  rw [mul_assoc (6 * factor b N)]
  exact Evolution.forced_bound hat hB hX hF hinit hint hl hu

end Compatible
end GsqgSingular.Hyperplane
