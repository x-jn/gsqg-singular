/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileExpansion
public import GsqgSingular.PacketBudgetMatrix
public import GsqgSingular.MovingProfileClock

@[expose] public section

/-!
# Quantitative matrix margins

The constants in this file precede the choice of the next scale.
Only the threshold for that scale sees the early error constant.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open MovingFrame Stretch OldField StripTimes PacketBudget
open GraphLevel (signedDensity Admissible scalarPath Event)

variable {α R e B D C G E l t r f μ : ℝ} {φ : ℝ → ℝ}

theorem cutoff_limit (ha : 1 < α) (hu : α < 2) : Tendsto (radius α 20) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_q
  filter_upwards [radius_large (zero_lt_one.trans ha) hu (by norm_num : (1:ℝ) ≤ 20)
    zero_lt_one 1] with l hl
  rwa [Real.rpow_one,one_mul] at hl

theorem cutoff_lower (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ l : ℝ in atTop, small ≤ radius α 20 l :=
  (cutoff_limit ha hu).eventually_ge_atTop _

theorem cutoff_error (ha : 1 < α) (hu : α < 2) (B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, blockK α * B * (radius α 20 l)^(1-α) ≤ η := by
  have ht : Tendsto (fun l => blockK α * B * (radius α 20 l)^(1-α)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_sub,mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp (cutoff_limit ha hu)).const_mul (blockK α * B)
  exact ht.eventually (ge_mem_nhds hη)

theorem bilinear_error {x r z : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hx : 0 ≤ x) (hX : x ≤ 1) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    C * (6*B*(D*(r+x))^2+B*(D*(z*r+x))) ≤
      C*(12*B*D^2+B*D)*(z*r+x+r^2) := by
  have hs : (r+x)^2 ≤ 2*(z*r+x+r^2) := by
    linarith only [sq_nonneg (r-x),mul_nonneg hz hr,mul_le_of_le_one_right hx hX]
  rw [mul_pow,mul_assoc C (12*B*D^2+B*D)]
  refine mul_le_mul_of_nonneg_left ?_ hC
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 6*B*D^2 by positivity),
    show 0 ≤ B*D*r^2 by positivity]

theorem affine_error {r x y : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    C*(D*(r+x)+y) ≤ C*(D+1)*(r+(x+y)) := by
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC
  linarith only [hr,hx,mul_nonneg hD hy]

theorem matrix_scalar (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (hp : Band.Bump e φ) (hE : 0 ≤ E) :
    ∃ G : ℝ, 0 < G ∧ ∀ {l r : ℝ} {W : Field},
      small ≤ radius α 20 l → 0 ≤ r → Uniform 1 W → Core W →
      (∀ z : Point, |z.1| ≤ radius α 20 l → |W z - strip φ z| ≤ E*(r+epsilon l^2)) →
      ‖center α (radius α 20 l) W - EarlyStretch.base (Band.beta (Band.density φ) (α-1))‖ ≤
        G*(r+coreRemainder α l) := by
  obtain ⟨C,hC,h⟩ := matrix_comparison ha hu
  refine ⟨C*(E+1),by positivity,?_⟩
  intro l r W hd hr hw hc hdif
  have hd' := radius_pos α 20 l
  exact (h hd hw hc s hp (by positivity : 0 ≤ E*(r+epsilon l^2)) hdif).trans
    (affine_error hC.le hE hr (sq_nonneg _) (by positivity : 0 ≤ (radius α 20 l)^(-(1+α))))

theorem inv_power {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x^(-(n:ℝ)) = (x⁻¹)^n := by
  rw [Real.rpow_neg hx.le,Real.rpow_natCast,inv_pow]

theorem matrix_early (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (hp : Band.Bump e φ) (hE : 0 ≤ E) :
    ∀ᶠ l : ℝ in atTop, ∀ {W : Field}, Uniform 1 W → Core W →
      (∀ z : Point, |z.1| ≤ radius α 20 l → |W z - strip φ z| ≤ E*epsilon l^2) →
      FirstStretch.Box (center α (radius α 20 l) W -
        EarlyStretch.base (Band.beta (Band.density φ) (α-1))) (q l*((q l)⁻¹)^500) := by
  obtain ⟨G,hG,h⟩ := matrix_scalar ha hu s hp hE
  filter_upwards [cutoff_lower ha hu,matrix_small ha hu hG 500] with l hd hs
  intro W hw hc he
  have h₁ := h hd (r := 0) le_rfl hw hc (by simpa only [zero_add] using he)
  rw [zero_add] at h₁
  have h₂ : (q l)^(-(500:ℝ)) = ((q l)⁻¹)^500 := by
    simpa only [Nat.cast_ofNat] using inv_power (q_pos l) 500
  rw [h₂] at hs
  exact EarlyStretch.box_of_norm ((h₁.trans hs).trans
    (le_mul_of_one_le_left (by positivity) (q_ge_one l)))

def localGraph (α e l D : ℝ) (I : Set ℝ) (lam : ℝ → ℝ) (Z : Event → ℝ) (u : ℝ → ℂ)
    (t r : ℝ) : Prop :=
  ∀ X, |X| ≤ radius α 20 l →
    size e lam Z t X (D*(r+epsilon l^2)) ∧ slope e I lam Z t X (D*(r+epsilon l^2)) ∧
    firstError e lam Z u t X r (D*(nextScale l^(-75:ℝ)*r+epsilon l^2))

def baseSpeed (α : ℝ) (φ : ℝ → ℝ) := Band.beta (Band.density φ) (α-1)

theorem late_errors (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (hp : Band.Bump e φ)
    (hB : 0 < B) (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hb' : ∀ y z, |signedDensity φ y - signedDensity φ z| ≤ B*|y-z|)
    (hD : 0 ≤ D) :
    ∃ G : ℝ, 0 < G ∧ ∀ {l t f μ r : ℝ} {W : Field} {lam : ℝ → ℝ}
      {u : ℝ → ℂ} {Z : Event → ℝ} {I : Set ℝ},
      0 < l → small ≤ radius α 20 l → 0 ≤ r → Uniform 1 W → Core W →
      Admissible e I (signedDensity φ) Z → t ∈ I →
      Band.SmoothWave e φ (α-1) f μ u → W = scalarPath (signedDensity φ) lam Z t →
      localGraph α e l D I lam Z u t r →
      let M := entries (center α (radius α 20 l) W)
      let β := compactWave α (radius α 20 l) (lam t) (signedDensity φ) u
      |M.a| + |M.b - baseSpeed α φ| ≤ G*(r + coreRemainder α l) ∧
      |M.c - β*r| ≤ G*(nextScale l^(-75:ℝ)*r + epsilon l^2 + r^2) := by
  obtain ⟨C,hC,h⟩ := graph_channel ha hu
  obtain ⟨K,hK,h'⟩ := matrix_scalar ha hu s hp (by positivity : 0 ≤ 2*B*D)
  let G := max (K+K) (C*(12*B*D^2+B*D))
  refine ⟨G,(add_pos hK hK).trans_le (le_max_left _ _),?_⟩
  intro l t f μ r W lam u Z I hl hd hr hw hc A ht H heq hz
  have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have hd' := radius_pos α 20 l
  have hη : 0 ≤ D*(r+epsilon l^2) := by positivity
  have hE : 0 ≤ D*(nextScale l^(-75:ℝ)*r+epsilon l^2) := by positivity
  have hf : ∀ z : Point, |z.1| ≤ radius α 20 l →
      |W z - strip φ z| ≤ (2*B*D)*(r+epsilon l^2) := by
    intro z hy
    rw [heq,mul_assoc (2*B) D]
    exact scalar_small hp A ht hb hη (hz z.1 hy).1
  have hv := EarlyStretch.box_of_norm (h' hd hr hw hc hf)
  have hx := h (X := 0) (r := r) (lam := lam) hd hw hc hp A ht H hη hE hb hb'
    (fun z _ => congrFun heq z) (fun Y hY => hz Y (by simpa using hY))
  rw [mul_zero,Real.cos_zero,one_mul,mul_comm r (compactWave _ _ _ _ _)] at hx
  constructor
  · have h₁ := add_le_add hv.a hv.b
    simp only [entries,mat_sub_apply,Prod.fst_sub,EarlyStretch.base_apply,mul_zero,
      sub_zero,mul_one,← add_mul] at h₁
    have hn : 0 ≤ r + coreRemainder α l := by unfold coreRemainder; positivity
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  · have hε : epsilon l ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Real.rpow_pos_of_pos hL _).le)
    have hε' := pow_le_one₀ (epsilon_pos l).le hε (n := 2)
    refine (hx.trans (bilinear_error hC.le hB.le hD (sq_nonneg _) hε' hr
      (by positivity : 0 ≤ nextScale l^(-75:ℝ)))).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end GsqgSingular.MovingProfile
end
