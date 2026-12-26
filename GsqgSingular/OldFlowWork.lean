/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowPaths
public import GsqgSingular.OldFlowFundamental

@[expose] public section

/-!
# Variation of constants with a finite number of impulses

Test against a single homogeneous solution on the entire interval.
The pairing is the signed area. The forcing and jumps are additive in
this pairing, so no norm factor is incurred when pieces are joined.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter MeasureTheory MovingFrame
set_option maxRecDepth 4096

variable {A : ℝ → Mat} {k d : ℝ → ℝ} {a b c m R : ℝ}
    {X F Y : ℝ → Point} {x y : Point}

def linearField (A : ℝ → Mat) : Velocity := fun t x => A t x

theorem area_charge (hk : normE x ≤ c * m) (hy : c * normE y ≤ R) (hm : 0 ≤ m) :
    |FlowJacobian.wedge x y| ≤ R*m := by
  have ha : |FlowJacobian.wedge x y| ≤ normE x * normE y := by
    refine abs_le.mpr ⟨?_,wedge_bound _ _⟩
    have hh := wedge_bound y x
    rw [show FlowJacobian.wedge y x = -FlowJacobian.wedge x y by simp [FlowJacobian.wedge],
      mul_comm] at hh
    linarith only [hh]
  exact ha.trans ((mul_le_mul_of_nonneg_right hk (normE_nonneg y)).trans
    ((mul_right_comm c m _).trans_le (mul_le_mul_of_nonneg_right hy hm)))

theorem Piece.area_work (h : Piece (linearField A) k a b X F d)
    (hy : LinearPath A a b Y) (ht : ∀ᵐ r, r ∈ Icc a b → traceless (A r))
    (hR : ∀ r ∈ Icc a b, k r*normE (Y r) ≤ R) :
    |FlowJacobian.wedge (X b) (Y b) - FlowJacobian.wedge (X a) (Y a)| ≤
      R * ∫ r in a..b, d r := by
  let f := fun r => FlowJacobian.wedge (X r) (Y r)
  have hac : AbsolutelyContinuousOnInterval f a b :=
    ((ac_fst h.path).fun_mul (ac_snd hy.ac)).sub ((ac_fst hy.ac).fun_mul (ac_snd h.path))
  rw [← intervalIntegral.integral_const_mul]
  refine ac_increment h.time hac (h.density.const_mul R) ?_
  filter_upwards [h.deriv,hy.law,ht,h.force,h.nonneg] with r hx hy' ht' hf hd hr
  have hd' : HasDerivAt f (FlowJacobian.wedge (F r) (Y r)) r := by
    refine (FlowJacobian.wedge_derivative (hx hr) (hy' hr)).congr_deriv ?_
    have hs := FrameExistence.wedge_trace (ht' hr) (X r) (Y r)
    simp only [linearField,FlowJacobian.wedge,Prod.fst_add,Prod.snd_add] at hs ⊢
    linarith only [hs]
  rw [hd'.deriv]
  exact area_charge (hf hr) (hR _ hr) (hd hr)

theorem Reach.area_work (h : Reach (linearField A) k a x b y m)
    (hy : LinearPath A a b Y) (ht : ∀ᵐ r, r ∈ Icc a b → traceless (A r))
    (hR : ∀ r ∈ Icc a b, k r*normE (Y r) ≤ R) :
    |FlowJacobian.wedge y (Y b) - FlowJacobian.wedge x (Y a)| ≤ R*m := by
  induction h with
  | arc h => exact h.area_work hy ht hR
  | @jump a x y m hm he =>
    have hw := area_charge he (hR a (left_mem_Icc.mpr le_rfl)) hm
    rw [show FlowJacobian.wedge (y-x) (Y a) = FlowJacobian.wedge y (Y a) -
      FlowJacobian.wedge x (Y a) by simp only [FlowJacobian.wedge,Prod.fst_sub,Prod.snd_sub]; ring] at hw
    exact hw
  | @trans a b c x y z m n h₁ h₂ ih₁ ih₂ =>
    have hb : b ∈ Icc a c := ⟨h₁.time,h₂.time⟩
    have hleft : Icc a b ⊆ Icc a c := Icc_subset_Icc_right h₂.time
    have hright : Icc b c ⊆ Icc a c := Icc_subset_Icc_left h₁.time
    have hc := h₁.time.trans h₂.time
    have hl := ih₁ (hy.restrict (left_mem_Icc.mpr hc) hb)
      (ht.mono fun _ h r => h (hleft r)) (fun _ r => hR _ (hleft r))
    have hr := ih₂ (hy.restrict hb (right_mem_Icc.mpr hc))
      (ht.mono fun _ h r => h (hright r)) (fun _ r => hR _ (hright r))
    rw [add_comm m n,mul_add]
    exact (abs_sub_le _ (FlowJacobian.wedge y (Y b)) _).trans (add_le_add hr hl)

variable {S u : ℝ} {Φ : ℝ → ℝ → Mat}

theorem Fundamental.wedge (h : Fundamental A 0 S Φ)
    (ht : ∀ᵐ r, r ∈ Icc 0 S → traceless (A r)) (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S)
    (x y : Point) :
    FlowJacobian.wedge (Φ a b x) (Φ a b y) = FlowJacobian.wedge x y := by
  have hw := (h.path a ha x).wedge_eq (h.path a ha y) ht ha hb
  rw [h.initial _ ha,h.initial _ ha] at hw
  exact hw

theorem Fundamental.pair (h : Fundamental A 0 S Φ)
    (ht : ∀ᵐ r, r ∈ Icc 0 S → traceless (A r)) (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S)
    (x y : Point) :
    FlowJacobian.wedge x (Φ b a y) = FlowJacobian.wedge (Φ a b x) y := by
  rw [← h.wedge ht ha hb x (Φ b a y),h.cancel hb ha]

/-- Pull both endpoint values to an arbitrary reference time, with one
operator-norm loss for the whole piecewise trajectory. -/
theorem Reach.defect (h : Reach (linearField A) k a x b y m)
    (hp : Fundamental A 0 S Φ) (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) (hu : u ∈ Icc 0 S)
    (ht : ∀ᵐ r, r ∈ Icc 0 S → traceless (A r)) (hk : ∀ r ∈ Icc a b, 0 ≤ k r)
    (hR : ∀ r ∈ Icc a b, k r * opE (Φ u r) ≤ R) :
    normE (Φ b u y - Φ a u x) ≤ R*m := by
  let z := Φ b u y - Φ a u x
  let Y := fun r => Φ u r (J z)
  have hs : Icc a b ⊆ Icc 0 S := Icc_subset_Icc ha.1 hb.2
  have hc : ∀ r ∈ Icc a b, k r * normE (Y r) ≤ R * normE z := by
    intro r hr
    refine (mul_le_mul_of_nonneg_left ((op_bound (Φ u r)).2 (J z)) (hk _ hr)).trans ?_
    rw [normE_J,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hR r hr) (normE_nonneg _)
  have hy : LinearPath A a b Y := (hp.path _ hu (J z)).restrict ha hb
  have hw := h.area_work hy
    (ht.mono fun _ h' hr => h' (hs hr)) hc
  dsimp only [Y] at hw
  rw [hp.pair ht hb hu,hp.pair ht ha hu] at hw
  have hz : FlowJacobian.wedge (Φ b u y) (J z) - FlowJacobian.wedge (Φ a u x) (J z) =
      normE z ^ 2 := by
    rw [← wedge_self]
    simp only [z,FlowJacobian.wedge,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [hz,abs_of_nonneg (sq_nonneg _),sq,mul_right_comm R] at hw
  rcases (normE_nonneg z).eq_or_lt with hzero|hpos
  · change normE z ≤ _
    rw [← hzero]
    have ha' := left_mem_Icc.mpr h.time
    have hR' := (mul_nonneg (hk _ ha') (op_bound _).1).trans (hR _ ha')
    exact mul_nonneg hR' h.nonneg
  exact (mul_le_mul_iff_left₀ hpos).mp hw

end GsqgSingular.OldFlow
end
