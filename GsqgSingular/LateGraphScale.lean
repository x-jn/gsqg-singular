/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphActual

@[expose] public section

/-!
# A common threshold for the cutoff, inverse and commutator estimates

The s-dependent operator uses the physical coefficients. The bounds
apply to every path in a given frequency interval at a given scale.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set Filter Real
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet StripTimes Propagator PacketBudget

variable {l E α ε Q C M H : ℝ} {φ : ℝ → ℝ} {m : ℕ}
  (w : StripProfile α ε φ) (hm : 0 < m)
  (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (b c : ℕ)

theorem cap_nonneg (M l : ℝ) : 0 ≤ cap M l := sq_nonneg _

theorem remote_nonneg (α l : ℝ) : 0 ≤ remote α l :=
  add_nonneg (div_nonneg (radius_pos ..).le (radius_pos ..).le)
    (Real.rpow_nonneg (radius_pos ..).le _)

namespace Motion

structure Standard (A : Motion (nextScale l) E) (H M C : ℝ) (B : ℕ → ℝ) (t : ℝ) (n : ℕ) : Prop where
  nonneg : 0 ≤ C
  pos : ∀ a, 0 < B a
  tail : 0 < t
  large : 1 ≤ radius α 20 l
  cells : ∀ a i : ℕ, i ≤ rounds (mass M l) →
    CutBound (grid H l) (radius α 30 l) i a (cap M l) (A.clock α b c).base (B a) t
  room : A.allowanceLoss w hm hp b c C ≤ radius α 30 l
  pair : 2 * (A.lengthPrice w hm hp b c C + A.speed w hm hp b c C) ≤ q l ^ n
  cost : A.gain w hm hp b c (B m) (B (m+1)) C (rounds (mass M l)) ≤ q l ^ n

end Motion

theorem Range.standard_with_cut (I : Range) {B : ℕ → ℝ} {t : ℝ}
    (hM : 0 < M) (hC : 0 ≤ C) (hB : ∀ a, 0 < B a) (ht : 0 < t)
    (hcut : ∀ᶠ l : ℝ in atTop, ∀ a i : ℕ, i ≤ rounds (mass M l) →
      CutBound (grid H l) (radius α 30 l) i a (cap M l) (I.hi/16) (B a) t) :
    ∃ n : ℕ, ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi →
        A.Standard w hm hp b c H M C B t n := by
  obtain ⟨n₁,hn₁⟩ := I.bound_pair (E := E) w hm hp b c hC
  obtain ⟨n₂,hn₂⟩ := I.bound_gain (E := E) w hm hp b c hC hM (hB m).le (hB (m+1)).le
  refine ⟨max n₁ n₂,?_⟩
  filter_upwards [hcut,hn₁,hn₂,(I.bound_room (E := E) w hm hp b c hC).gap w.lower w.upper,
    radius_large (zero_lt_one.trans w.lower) w.upper (by norm_num : (1:ℝ) ≤ 20)
      zero_lt_one 0] with l hl h₁ h₂ hroom hd A hA
  rw [Real.rpow_zero,one_mul] at hd
  exact ⟨hC,hB,ht,hd,fun a i hi => (hl a i hi).mono (cap_nonneg _ _)
    (div_le_div_of_nonneg_right hA.2 (by norm_num : (0:ℝ) ≤ 16)),hroom A hA,
    (h₁ A hA).2.trans (pow_le_pow_right₀ (q_ge_one l) (le_max_left _ _)),
    (h₂ A hA).2.trans (pow_le_pow_right₀ (q_ge_one l) (le_max_right _ _))⟩

theorem Range.standard (I : Range) (hH : 0 ≤ H) (hM : 0 < M) (hC : 0 ≤ C) :
    ∃ (B : ℕ → ℝ) (t : ℝ) (n : ℕ), (∀ a, 0 < B a) ∧ 0 < t ∧
      ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi →
        A.Standard w hm hp b c H M C B t n := by
  have hr : 0 < I.hi/16 := div_pos (I.pos.trans_le I.upper) (by norm_num)
  obtain ⟨B,t,hB,ht,hcut⟩ := pk_cut w.lower w.upper hH hM.le hr
  obtain ⟨n,hn⟩ := I.standard_with_cut (E := E) w hm hp b c hM hC hB ht hcut
  exact ⟨B,t,n,hB,ht,hn⟩

end GsqgSingular.LateGraph
