/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphMotion
public import GsqgSingular.LateGraphError
public import GsqgSingular.PacketBudgetScale
public import GsqgSingular.PacketBudgetSource

@[expose] public section

/-!
# Uniform estimates for the physical clock

A single large parent scale must work for every exterior path and
terminal frequency in a fixed positive interval. In particular, powers
of Q are fixed before the choice of the path.
-/

noncomputable section
set_option maxHeartbeats 580000
open Filter Real Set
namespace GsqgSingular.LateGraph
open Horizontal.Capped PacketBudget StripTimes

theorem CutBound.mono {G : Grid} {Δ K ρ ρ' B c : ℝ} {i a : ℕ}
    (h : CutBound G Δ i a K ρ B c) (hK : 0 ≤ K) (hρ : ρ' ≤ ρ) :
    CutBound G Δ i a K ρ' B c := by
  let F := etaCoeff G Δ i
  have ht (n : ℤ) : windowCost G a K ρ' F n ≤ windowCost G a K ρ F n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ (le_min (abs_nonneg _) hK)))
      (by positivity : 0 ≤ (1+|G.freq n|)^a)) (norm_nonneg _)
  have hd (n : ℤ) : derivativeCost G a K ρ' F n ≤ derivativeCost G a K ρ F n :=
    mul_le_mul_of_nonneg_left (ht n) (abs_nonneg _)
  have hh (n : ℤ) : highCost G a K ρ' F n ≤ highCost G a K ρ F n := by
    unfold highCost
    split
    · exact ht n
    exact le_rfl
  have hn (n : ℤ) : 0 ≤ highCost G a K ρ' F n := by
    unfold highCost
    split
    · exact windowCost_nonneg ..
    exact le_rfl
  have hu := Summable.of_nonneg_of_le (fun _ => windowCost_nonneg ..) ht h.summable
  have hv := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (abs_nonneg _) (windowCost_nonneg ..)) hd h.derivative
  have hw := Summable.of_nonneg_of_le hn hh h.high
  exact ⟨h.fits,hu,(hu.tsum_le_tsum ht h.summable).trans h.total,
    hv,(hv.tsum_le_tsum hd h.derivative).trans h.first,
    hw,(hw.tsum_le_tsum hh h.high).trans h.tail⟩

structure Range where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  upper : lo ≤ hi

namespace Range
variable (I : Range) {E : ℝ}

abbrev Price (E : ℝ) := ∀ l : ℝ, Motion (nextScale l) E → ℝ

def Bounded (x : Price E) : Prop :=
  ∃ n : ℕ, ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E,
    A.f ∈ Icc I.lo I.hi → 0 ≤ x l A ∧ x l A ≤ q l ^ n

theorem bound_const {x : ℝ} (hx : 0 ≤ x) :
    I.Bounded (E := E) (fun _ _ => x) := by
  refine ⟨1,?_⟩
  filter_upwards [tendsto_q.eventually_ge_atTop x] with l hl A hA
  exact ⟨hx,by rw [pow_one]; exact hl⟩

theorem bound_q : I.Bounded (E := E) (fun l _ => q l) :=
  ⟨1,Eventually.of_forall fun l _ _ => ⟨(q_pos l).le,(pow_one _).symm.le⟩⟩

theorem bound_L : I.Bounded (E := E) (fun l _ => nextScale l) := by
  refine ⟨1,?_⟩
  filter_upwards [tendsto_next.eventually (Hyperplane.scaleQ_large 1)] with l hl A hA
  rw [pow_one] at hl ⊢
  exact ⟨zero_le_one.trans A.large,hl⟩

theorem bound_log {M : ℝ} (hM : 0 < M) :
    I.Bounded (E := E) (fun l _ => Real.log ((rounds (mass M l):ℝ)+2)) := by
  obtain ⟨n,hn⟩ := I.bound_L (E := E)
  refine ⟨n,?_⟩
  filter_upwards [hn,updateCost_small hM.le zero_le_one zero_lt_one] with l hl hm A hA
  rw [updateCost,one_mul,one_mul] at hm
  have hp : 1 ≤ (rounds (mass M l):ℝ)+2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (rounds (mass M l))]
  exact ⟨log_nonneg hp,(le_add_of_nonneg_left zero_le_one).trans (hm.trans (hl A hA).2)⟩

namespace Bounded
variable {I : Range} {x y : Price E}

theorem add (hx : I.Bounded x) (hy : I.Bounded y) :
    I.Bounded (fun l A => x l A + y l A) := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  refine ⟨max n m + 1,?_⟩
  filter_upwards [hn,hm,tendsto_q.eventually_ge_atTop 2] with l hl hl' hq A hA
  obtain ⟨hx₀,hx⟩ := hl A hA
  obtain ⟨hy₀,hy⟩ := hl' A hA
  refine ⟨add_nonneg hx₀ hy₀,?_⟩
  rw [pow_succ']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (pow_nonneg (q_pos l).le _))
  rw [two_mul]
  exact add_le_add (hx.trans (pow_le_pow_right₀ (q_ge_one l) (le_max_left _ _)))
    (hy.trans (pow_le_pow_right₀ (q_ge_one l) (le_max_right _ _)))

theorem mul (hx : I.Bounded x) (hy : I.Bounded y) :
    I.Bounded (fun l A => x l A * y l A) := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  refine ⟨n+m,?_⟩
  filter_upwards [hn,hm] with l hl hl' A hA
  obtain ⟨hx₀,hx⟩ := hl A hA
  obtain ⟨hy₀,hy⟩ := hl' A hA
  rw [pow_add]
  exact ⟨mul_nonneg hx₀ hy₀,mul_le_mul hx hy hy₀ (hx₀.trans hx)⟩

theorem pow (hx : I.Bounded x) (r : ℕ) :
    I.Bounded (fun l A => x l A ^ r) := by
  obtain ⟨n,hn⟩ := hx
  refine ⟨n*r,?_⟩
  filter_upwards [hn] with l hl A hA
  obtain ⟨hx₀,hx⟩ := hl A hA
  rw [pow_mul]
  exact ⟨pow_nonneg hx₀ _,pow_le_pow_left₀ hx₀ hx _⟩

theorem mono (hx : I.Bounded x)
    (h : ∀ l, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi →
      0 ≤ y l A ∧ y l A ≤ x l A) : I.Bounded y := by
  obtain ⟨n,hn⟩ := hx
  refine ⟨n,?_⟩
  filter_upwards [hn] with l hl A hA
  exact ⟨(h l A hA).1,(h l A hA).2.trans (hl A hA).2⟩

theorem gap (hx : I.Bounded x) {α : ℝ} (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi →
      x l A ≤ radius α 30 l := by
  obtain ⟨n,hn⟩ := hx
  filter_upwards [hn,radius_large (zero_lt_one.trans ha) hu
    (by norm_num : (1:ℝ) ≤ 30) zero_lt_one n] with l hl hi A hA
  rw [rpow_natCast,one_mul] at hi
  exact (hl A hA).2.trans hi

end Bounded
end Range
end GsqgSingular.LateGraph
