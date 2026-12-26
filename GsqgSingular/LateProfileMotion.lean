/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileRegular
public import GsqgSingular.LateProfileMargins
public import GsqgSingular.LateGraphPrices
public import GsqgSingular.LateIterationSafety
public import GsqgSingular.CarrierPrincipalMotion
public import GsqgSingular.LateGraphUniformCut

@[expose] public section

/-!
# One polynomial price for the frequency, rate and inverse

The amplitude comparison uses the rescaled time exactly. The work
price is used only in estimates multiplied by the projected tail.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set Filter
namespace GsqgSingular.LateProfile.Lattice
open LateGraph StripTimes PacketBudget

variable {α E l M H : ℝ} {b c m : ℕ}

theorem motion_amplitude (A : Motion (nextScale l) E) (α : ℝ) (b c : ℕ) (t : ℝ) :
    (A.clock α b c).r t = MovingProfile.amplitude l A.f t := by
  rw [Moving.r,Propagator.amplitude,Carrier.Principal.terminal]
  rfl

theorem motion_base (I : Range) (A : Motion (nextScale l) E) (hf : A.f ∈ Icc I.lo I.hi)
    (α : ℝ) (b c : ℕ) :
    I.lo/16 ≤ (A.clock α b c).base ∧ (A.clock α b c).base ≤ I.hi/16 :=
  ⟨div_le_div_of_nonneg_right hf.1 (by norm_num),
    div_le_div_of_nonneg_right hf.2 (by norm_num)⟩

theorem motion_price (I : Range) (E α : ℝ) (b c m : ℕ) :
    ∃ n : ℕ, 3 ≤ n ∧ ⌈E⌉₊ ≤ n ∧ ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E,
      A.f ∈ Icc I.lo I.hi → 2^m * (A.clock α b c).workCost m ≤ q l^(n:ℝ) := by
  obtain ⟨j,hj⟩ := I.bound_work (E := E) α b c m
  refine ⟨j+⌈E⌉₊+3,by omega,by omega,?_⟩
  filter_upwards [tendsto_q.eventually_ge_atTop ((2:ℝ)^m),hj] with l hq h A hA
  obtain ⟨h₀,h₁⟩ := h A hA
  rw [Real.rpow_natCast]
  apply le_trans (mul_le_mul hq h₁ h₀ (q_pos _).le)
  rw [← pow_succ']
  exact pow_le_pow_right₀ (q_ge_one _) (by omega)

theorem motion_window {s : ℝ}
    (I : Range) (A : Motion (nextScale l) E) (hf : A.f ∈ Icc I.lo I.hi)
    (α : ℝ) (b c : ℕ)
    (hs : s ∈ Icc A.s 0) (x : ℝ)
    (hx : (A.stretch α b c).lam ⟨s,hs⟩ = x) :
    |x| ≤ q l ^ ⌈E⌉₊ ∧ (-(A.clock α b c).S ≤ s → |x| ≤ I.hi+1) := by
  subst x
  rw [abs_of_pos (show 0 < (A.stretch α b c).lam ⟨s,hs⟩ from (A.law.pos s hs).1)]
  obtain ⟨h₁,h₂⟩ := LateIteration.stretch_limits A hf.2 α b c
  exact ⟨h₁ _,fun h => h₂ _ ⟨h,hs.2⟩⟩

theorem motion_period (H l : ℝ) : halfPeriod H l = (grid H l).period/2 := by
  change Real.pi * cells H l = 2*Real.pi*(cells H l:ℝ)/2
  ring

theorem motion_cells (I : Range) (ha : 1 < α) (hu : α < 2)
    (hH : 0 ≤ H) (hM : 0 < M) (E : ℝ) (b c m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi →
      Primitive.edge (radius α 30 l) (rounds (mass M l)) < (grid H l).period/2 ∧
      ∀ j ≤ rounds (mass M l),
        CutBound (grid H l) (radius α 30 l) j m (cap M l) (A.clock α b c).base B δ := by
  obtain ⟨B,δ,hB,hδ,hcut⟩ := pk_cut_uniform
  have hh := I.pos.trans_le I.upper
  refine ⟨B m,hB m,δ,hδ,?_⟩
  filter_upwards [hcut ha hu hH hM.le (show 0 < I.hi/16 by positivity),
    period_room ha hu hH hM.le] with l h hP A hA
  rw [motion_period] at hP
  refine ⟨?_,fun j hj => (h m j hj).mono (show 0 ≤ cap M l from sq_nonneg _)
    (motion_base I A hA α b c).2⟩
  apply lt_trans _ hP
  exact mul_lt_mul_of_pos_right (by linarith) (radius_pos α 30 l)

end GsqgSingular.LateProfile.Lattice
