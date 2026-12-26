/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateLipschitzTangent
public import GsqgSingular.LateGraphMask
public import GsqgSingular.PacketBudgetSpread
public import GsqgSingular.PreparedYoungStrong
public import GsqgSingular.CarrierPrincipal

@[expose] public section

/-!
# Windowed principal frequencies

The energy transfer price on a translated unit harmonic is one on the
central quarter of the mask spectrum. Only the complementary sum pays
the factor L⁵. Translation preserves every summation over the full grid.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateLipschitz
open scoped LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator GraphKernel

open PacketBudget (windowCost gridWeight windowCost_nonneg)
variable {P : Moving} {G : Grid} {m : ℕ} {ε K ρ B c Δ : ℝ}
  {ω : P.Time → ℝ} {E : Set ℝ} [CompactSpace E]

theorem Charge.scale {t x h g A : ℝ} (H : Charge P m t x h g) (hA : 0 ≤ A) :
    Charge P m t x (A*h) (A*g) := by
  refine ⟨mul_nonneg hA H.1,mul_nonneg hA H.2.1,?_,fun ht => ?_,fun ht => ?_⟩
  · rw [mul_left_comm P.r₀]
    exact mul_le_mul_of_nonneg_left H.2.2.1 hA
  · rw [mul_left_comm,mul_left_comm P.Γ]
    exact mul_le_mul_of_nonneg_left (H.2.2.2.1 ht) hA
  · rw [mul_left_comm,mul_left_comm (P.r₀ * _)]
    exact mul_le_mul_of_nonneg_left (H.2.2.2.2 ht) hA

theorem Charge.translate {t x h g : ℝ} (H : Charge P m t x h g) (y : ℝ) :
    Charge P m t y h (fee P.L y * g) := by
  have h₁ := (fee_range P.large y).1
  have hg := le_mul_of_one_le_left H.2.1 h₁
  refine ⟨H.1,H.2.1.trans hg,H.2.2.1.trans (mul_le_mul_of_nonneg_left hg P.rpos.le),
    fun ht => (H.2.2.2.1 ht).trans (mul_le_mul_of_nonneg_left hg P.Γpos.le),fun ht => ?_⟩
  have h₀ : P.v t * h ≤ P.r₀ * P.r t * g := by
    refine le_trans ?_ (H.2.2.2.2 ht)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (P.v_pos _).le H.1) (fee_range P.large _).1
  rw [mul_assoc,mul_left_comm (P.r₀ * P.r _)]
  exact mul_le_mul_of_nonneg_left h₀ (zero_le_one.trans h₁)

theorem high_add {k ν : ℝ} (hν : 0 ≤ ν) (u v : Jet (domain ε) (m+1)) :
    high ν k (u+v) ≤ high ν k u + high ν k v := by
  unfold GraphKernel.high
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (P_nonneg zero_le_one _) _)
  unfold GraphKernel.highSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [map_add]; exact A_add hν _ _ _

theorem Charged.add {x y : P.Paths G K (domain ε) m} {a b : ℤ → ℝ}
    (hω : ∀ t, 0 ≤ ω t) (hx : Charged P ω x a) (hy : Charged P ω y b) :
    Charged P ω (x+y) (fun j => a j + b j) := by
  obtain ⟨ha,ha₀,u,hu⟩ := hx
  obtain ⟨hb,hb₀,v,hv⟩ := hy
  refine ⟨ha.add hb,fun j => add_nonneg (ha₀ j) (hb₀ j),fun j t => u j t + v j t,
    fun j t => ⟨?_,?_⟩⟩
  · rw [coeff_add,add_apply,(hu j t).1,(hv j t).1,map_add]
  · refine ((hu j t).2.add (hv j t).2).mono
      (mul_nonneg (multiplier_pos ..).le (high_nonneg (hω t) _ _)) ?_ le_rfl
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (high_add (hω t) _ _) (multiplier_pos ..).le

theorem mask_place (a : Admissible P.W K ρ) {C : ℤ → ℂ}
    (hs : Summable (windowCost G m K ρ C)) (j : ℤ)
    (U : C(P.Time,Jet E m)) (l : ℤ) :
    coeff (a.mask G E m C (place G (ENNReal.ofReal K) P.W j U)) l = C (l-j) • U := by
  rw [← (a.mask_coeff hs _ l).tsum_eq,tsum_eq_single (l-j)]
  · rw [coeff_place,sub_sub_cancel,ite_eq_left rfl]
  · intro n hn
    rw [coeff_place,ite_eq_right (by omega : l-n ≠ j)]
    exact ContinuousMap.ext (fun t => by rw [smul_apply,zero_apply,smul_zero])

def maskPrice (G : Grid) (m : ℕ) (K ρ L Δ : ℝ) (n : ℤ) :=
  windowCost G m K ρ (etaCoeff G Δ 0) n +
    L^5 * highCost G m K ρ (etaCoeff G Δ 0) n

theorem maskPrice_sum {L : ℝ} (hL : 1 ≤ L) (hb : CutBound G Δ 0 m K ρ B c) :
    Summable (maskPrice G m K ρ L Δ) ∧
      ∑' n, maskPrice G m K ρ L Δ n ≤ B * log 2 + L^5 * (B * exp (-c*√Δ)) := by
  have hp := zero_lt_one.trans_le hL
  have h := hb.high.mul_left (L^5)
  refine ⟨hb.summable.add h,?_⟩
  unfold maskPrice
  rw [hb.summable.tsum_add h,tsum_mul_left]
  exact add_le_add (by simpa using hb.total) (mul_le_mul_of_nonneg_left hb.tail (by positivity))

theorem maskPrice_nonneg {L : ℝ} (hL : 1 ≤ L) (G : Grid) (m : ℕ) (K ρ Δ : ℝ) (n : ℤ) :
    0 ≤ maskPrice G m K ρ L Δ n := by
  refine add_nonneg (windowCost_nonneg ..) (mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) ?_)
  unfold highCost
  split
  · exact windowCost_nonneg ..
  · exact le_rfl

theorem fee_mask {L : ℝ} (hL : 1 ≤ L) {p : ℤ} (hp : |G.freq p| = 1)
    (m : ℕ) (K ρ Δ : ℝ) (l : ℤ) :
    fee L (G.freq l) * windowCost G m K ρ (etaCoeff G Δ 0) (l-p) ≤
      maskPrice G m K ρ L Δ (l-p) := by
  unfold maskPrice highCost
  split
  · exact (mul_le_mul_of_nonneg_right (fee_range hL _).2 (windowCost_nonneg ..)).trans
      (le_add_of_nonneg_left (windowCost_nonneg ..))
  · rename_i hn
    have h : abs (|G.freq l|-1) ≤ 1/4 := by
      conv_lhs => rw [← hp]
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [sub_eq_add_neg,← G.freq_neg,← G.freq_add,← sub_eq_add_neg]
      exact (not_le.mp hn).le
    rw [fee,ite_eq_left h,one_mul,mul_zero,add_zero]

theorem shifted_price (a : Admissible P.W K ρ) {p : ℤ} (hp : |G.freq p| = 1)
    (m : ℕ) (l : ℤ) (t : P.Time) :
    multiplier P K (G.freq l) t * (1 + |G.freq l|)^m ≤
      2^m * exp ρ * gridWeight G m K ρ (l-p) := by
  have h : gridWeight G m K ρ p ≤ 2^m * exp ρ := by
    unfold gridWeight PacketBudget.multiplier
    rw [hp,one_add_one_eq_two]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_monotone (mul_le_of_le_one_right a.radius (min_le_left _ _))) (by positivity)
  have h₁ := PacketBudget.gridWeight_add G m a.cap a.radius p (l-p)
  rw [add_sub_cancel] at h₁
  refine le_trans ?_ (h₁.trans (mul_le_mul_of_nonneg_right h (PacketBudget.gridWeight_pos ..).le))
  unfold multiplier gridWeight PacketBudget.multiplier
  rw [height_finite a.cap,mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_monotone (mul_le_mul_of_nonneg_right
    (show P.radius t ≤ ρ from a.strip t) (le_min (abs_nonneg _) a.cap))) (by positivity)

def unitPrice (m : ℕ) (ρ : ℝ) := ((m:ℝ)+1) * (2^(m+1) * exp ρ)

theorem unitPrice_pos (m : ℕ) (ρ : ℝ) : 0 < unitPrice m ρ := by
  unfold unitPrice
  positivity

theorem shifted_high (a : Admissible P.W K ρ) {p : ℤ} (hp : |G.freq p| = 1)
    {ν : ℝ} (hν : 0 ≤ ν) (V : Jet (domain ε) (m+1)) (C : ℤ → ℂ)
    (l : ℤ) (t : P.Time) :
    multiplier P K (G.freq l) t * high ν (G.freq l) (C (l-p) • V) ≤
      (windowCost G (m+1) K ρ C (l-p) * unitPrice m ρ) * (max 1 ν * ‖V‖) := by
  refine (mul_le_mul_of_nonneg_left (PreparedYoung.high_bound hν _ _)
    (multiplier_pos ..).le).trans ?_
  rw [norm_smul]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (shifted_price a hp (m+1) l t)
    (show 0 ≤ ((m:ℝ)+1) * max 1 ν * (‖C (l-p)‖ * ‖V‖) by positivity)).trans_eq ?_)
  · ring
  · unfold windowCost unitPrice
    ring

def maskTotal (m : ℕ) (ρ L Δ B c A : ℝ) :=
  (B * log 2 + L^5 * (B * exp (-c*√Δ))) * (unitPrice m ρ * A)

theorem charged_harmonic (a : Admissible P.W K ρ) {p : ℤ} (hp : |G.freq p| = 1)
    (hb : CutBound G Δ 0 (m+1) K ρ B c) (hω : ∀ t, 0 ≤ ω t)
    (U : C(P.Time,Jet (domain ε) m)) (V : P.Time → Jet (domain ε) (m+1))
    (hu : ∀ t, U t = derivativeCLM _ (m+1) (show 0+m ≤ m+1 by omega) (V t))
    {A : ℝ} (hA : 0 ≤ A)
    (hv : ∀ t : P.Time, Charge P m t 1 (max 1 (ω t) * ‖V t‖) A) :
    ∃ g, Charged P ω (a.mask G (domain ε) m (etaCoeff G Δ 0)
      (place G (ENNReal.ofReal K) P.W p U)) g ∧ ∑' j, g j ≤ maskTotal m ρ P.L Δ B c A := by
  let C := etaCoeff G Δ 0
  have hC : Summable (windowCost G m K ρ C) :=
    Summable.of_nonneg_of_le (windowCost_nonneg _ _ _ _ _) (fun n => by
      unfold windowCost gridWeight PacketBudget.multiplier
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (Nat.le_succ _))
        (exp_pos _).le) (norm_nonneg _)) hb.summable
  obtain ⟨hs,ht⟩ := maskPrice_sum P.large hb
  have hr := mul_nonneg (unitPrice_pos m ρ).le hA
  obtain ⟨hg,he⟩ := PacketBudget.shift_sum hs p (unitPrice m ρ * A)
  refine ⟨_,⟨hg,fun l => mul_nonneg (maskPrice_nonneg P.large ..) hr,
    fun l t => C (l-p) • V t,fun l t => ⟨?_,?_⟩⟩,he.trans_le
      (mul_le_mul_of_nonneg_right ht hr)⟩
  · rw [mask_place a hC,smul_apply,hu,map_smul]
  have hn := mul_nonneg (windowCost_nonneg G (m+1) K ρ C (l-p)) (unitPrice_pos m ρ).le
  refine (((hv t).translate (G.freq l)).scale hn).mono
    (mul_nonneg (multiplier_pos ..).le (high_nonneg (hω t) _ _))
    (shifted_high a hp (hω t) (V t) C l t) ?_
  exact le_trans (le_of_eq (by unfold C; ring))
    (mul_le_mul_of_nonneg_right (fee_mask P.large hp (m+1) K ρ Δ l) hr)

open Carrier.Principal

theorem charged_principal (a : Admissible P.W K ρ)
    (hb : CutBound G Δ 0 (m+1) K ρ B c) (hω : ∀ t, 0 ≤ ω t)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (U : C(P.Time,Jet (domain ε) m)) (V : P.Time → Jet (domain ε) (m+1))
    (hu : ∀ t, U t = derivativeCLM _ (m+1) (show 0+m ≤ m+1 by omega) (V t))
    {A : ℝ} (hA : 0 ≤ A)
    (hv : ∀ t : P.Time, Charge P m t 1 (max 1 (ω t) * ‖V t‖) A) :
    ∃ g, Charged P ω (a.mask G (domain ε) m (etaCoeff G Δ 0)
      (ell G (ENNReal.ofReal K) P.W h₀ hε U)) g ∧
      ∑' j, g j ≤ 2 * maskTotal m ρ P.L Δ B c A := by
  have h₁ : |G.freq G.N| = 1 := by rw [freq_one,abs_one]
  have h₂ : |G.freq (-(G.N:ℤ))| = 1 := by rw [G.freq_neg,abs_neg,h₁]
  have hu' (t) : dual h₀ hε U t = derivativeCLM _ (m+1)
      (show 0+m ≤ m+1 by omega) (mirror h₀ hε (V t)) := by
    rw [dual_apply,hu]
    exact VerticalJet.ext _ _ fun i => ContinuousMap.ext fun y => rfl
  have hv' (t : P.Time) : Charge P m t 1 (max 1 (ω t) * ‖mirror h₀ hε (V t)‖) A := by
    rw [mirror_norm]
    exact hv t
  obtain ⟨g₁,hg₁,ht₁⟩ := charged_harmonic a h₁ hb hω U V hu hA hv
  obtain ⟨g₂,hg₂,ht₂⟩ := charged_harmonic a h₂ hb hω (dual h₀ hε U)
    (fun t => mirror h₀ hε (V t)) hu' hA hv'
  rw [ell,map_add]
  exact ⟨_,Charged.add hω hg₁ hg₂,by
    rw [hg₁.1.tsum_add hg₂.1,two_mul]
    exact add_le_add ht₁ ht₂⟩

theorem strong_charged {S : P.Stretch} {A : ℝ} {F : P.Time → ℝ}
    {x : P.Paths G K (domain ε) m} (hx : PreparedYoung.Strong P S A F x)
    (hF : ∀ t : P.Time, ∀ k, Charge P m t k (F t) 1) :
    ∃ g, Charged P S.lam x g ∧ ∑' i, g i ≤ A := by
  obtain ⟨v,g,hs,hg,he,hv,hw⟩ := hx
  refine ⟨g,⟨hs,hg,v,fun i t => ⟨hv i t,?_⟩⟩,he⟩
  exact ((hF t _).scale (hg i)).mono (mul_nonneg (multiplier_pos ..).le
    (high_nonneg (S.pos _).le _ _)) (hw i t) (mul_one _).le

end GsqgSingular.LateLipschitz
