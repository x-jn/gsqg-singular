/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedAxisLimit
public import GsqgSingular.ScalesLimit

@[expose] public section

/-!
# Optimizing the terminal direction modulus

The placement of the two consecutive scales is essential. The preceding
height pays the Lipschitz term, and the next height controls the angle.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn
open Scales

variable {b K C τ t s x : ℝ}

def exponent : ℝ := 117/5

theorem exponent_pos : 0 < exponent := by norm_num [exponent]

def modulus (τ : ℝ) := Real.exp (-exponent * Real.sqrt (Real.log τ⁻¹))

theorem height_crossing (hb : 0 < b) (hx : 1 ≤ x) :
    ∃ i : ℕ, H b i ≤ x ∧ x < H b (i+1) := by
  have hex : ∃ i : ℕ, x < H b (i+1) := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp ((tendsto_H hb).eventually (eventually_gt_atTop x))
    exact ⟨n,hn _ (Nat.le_succ _)⟩
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => simpa only [H_zero] using hx
  | succ i =>
    have hi : i < Nat.find hex := by rw [h]; exact Nat.lt_succ_self i
    exact le_of_not_gt (Nat.find_min hex hi)

theorem angle_window (hb : 0 < b) (ht : 0 < τ) (hx : exponent^2 ≤ Real.log τ⁻¹) :
    ∃ i : ℕ, H b i * τ ≤ modulus τ ∧ size b (i+1) ≤ Real.exp (exponent^2) * modulus τ := by
  let x := Real.log τ⁻¹
  have he := exponent_pos
  have hx₀ : 0 ≤ x := (sq_nonneg _).trans hx
  have hy : (√x)^2 = x := Real.sq_sqrt hx₀
  have hge : exponent ≤ √x := le_of_sq_le_sq (by rwa [hy]) (Real.sqrt_nonneg x)
  have had : 1 ≤ Real.exp (x - exponent*√x) := by
    rw [Real.one_le_exp_iff]
    linarith only [hy,mul_le_mul_of_nonneg_right hge (Real.sqrt_nonneg x)]
  obtain ⟨i,h₁,h₂⟩ := height_crossing hb had
  refine ⟨i,(mul_le_mul_of_nonneg_right h₁ ht.le).trans_eq ?_,?_⟩
  · have hx' : Real.exp x = τ⁻¹ := Real.exp_log (inv_pos.mpr ht)
    rw [sub_eq_add_neg,Real.exp_add,hx',mul_comm τ⁻¹,mul_assoc,inv_mul_cancel₀ ht.ne',
      mul_one,← neg_mul]
    rfl
  let y := Real.log (L b (i+1))
  have hy₀ : 0 < y := log_L_pos hb _
  have hu : x - exponent*√x < (25/9)*y^2 := by
    have hu := Real.log_lt_log (Real.exp_pos _) h₂
    rw [Real.log_exp,log_H] at hu
    unfold y
    linarith only [hu,sq_nonneg b]
  have hbound : exponent * √x ≤ 39*y + exponent^2 := by
    have hsub : √x ≤ (5/3)*y+exponent := by
      by_contra! hgt
      have hpos : 0 < 5/3*y := by positivity
      have hlow : 5/3*y < √x - exponent := by linarith
      have hmid : 5/3*y < √x := by linarith
      linarith only [hu,hy,mul_lt_mul hlow hmid.le hpos (by linarith)]
    have hscaled := mul_le_mul_of_nonneg_left hsub he.le
    unfold exponent at hscaled ⊢
    linarith
  rw [size,inv_pow,← Real.exp_log (pow_pos (L_pos _ _) _),← Real.exp_neg,
    modulus,← Real.exp_add,Real.exp_le_exp,Real.log_pow]
  change -(↑(39:ℕ)*y) ≤ exponent^2 + -exponent*√x
  push_cast
  linarith only [hbound]

theorem rate_bound {D : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (ht : 0 < τ) (hx : exponent^2 ≤ Real.log τ⁻¹)
    (h : ∀ i, D ≤ 4*K*size b (i+1) + 2*(C*H b i)*τ) :
    D ≤ (4*K*Real.exp (exponent^2) + 2*C)*modulus τ := by
  obtain ⟨i,h₁,h₂⟩ := angle_window hb ht hx
  linarith only [h i,mul_le_mul_of_nonneg_left h₁ hC,mul_le_mul_of_nonneg_left h₂ hK]

theorem rate_eventually {e : ℝ → Point} (hb : 0 < b) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (h : ∀ i t, t ∈ Icc 0 (T b) → ∀ s ∈ Icc 0 (T b),
      ‖e t-e s‖ ≤ 4*K*size b (i+1) + 2*(C*H b i)*|t-s|) :
    ∀ᶠ t in 𝓝[<] (T b), ‖e t-e (T b)‖ ≤
      (4*K*Real.exp (exponent^2) + 2*C)*modulus (T b - t) := by
  have he : T b - Real.exp (-(exponent^2)) < T b := sub_lt_self _ (Real.exp_pos _)
  have ev : ∀ᶠ t in 𝓝[<] (T b), t < T b := eventually_mem_nhdsWithin
  have hs : ∀ᶠ t in 𝓝[<] (T b), T b - Real.exp (-(exponent^2)) < t :=
    (lt_mem_nhds he : ∀ᶠ t in 𝓝 (T b), T b - Real.exp (-(exponent^2)) < t).filter_mono
      nhdsWithin_le_nhds
  have hz : ∀ᶠ t in 𝓝[<] (T b), 0 < t :=
    (lt_mem_nhds (T_pos b) : ∀ᶠ t in 𝓝 (T b), 0 < t).filter_mono nhdsWithin_le_nhds
  filter_upwards [ev,hs,hz] with t ht hl hp
  have hτ : 0 < T b - t := sub_pos.mpr ht
  have hx : exponent^2 ≤ Real.log (T b - t)⁻¹ := by
    rw [Real.log_inv]
    have hlog : Real.log (T b - t) ≤ -(exponent^2) :=
      (Real.log_le_iff_le_exp hτ).mpr (by linarith)
    linarith
  apply rate_bound hb hK hC hτ hx
  intro i
  have hu := h i t ⟨hp.le,ht.le⟩ (T b) (right_mem_Icc.mpr (T_pos b).le)
  rwa [abs_sub_comm,abs_of_pos hτ] at hu

end GsqgSingular.Causal.Observed.Turn
