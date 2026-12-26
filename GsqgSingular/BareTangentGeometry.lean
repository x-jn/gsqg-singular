/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PVKernel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The long tangent and the short transverse test

The geometry uses Euclidean radii on the periodic lift. Covectors may
vanish, and no continuity of their unit directions is required. The
set E may be a union of transported balls, with no convexity assumption.
-/

noncomputable section
open Set
namespace GsqgSingular.BareTangent
open PV

abbrev CoVec := Point →L[ℝ] ℝ

def det (u v : Point) := u.1 * v.2 - u.2 * v.1

def turn (v : Point) : Point := (-v.2, v.1)

def dual (ξ : CoVec) : Point := (ξ (1,0), ξ (0,1))

/-- Enlarged direction set subject to the transverse constraint. -/
def test (E : Set Point) (h : ℝ) (ω : Point → CoVec) (z : Point) : Set Point :=
  {v | h⁻¹ • v ∈ E ∧ |ω z v| ≤ 1}

def HasFrame (S : Set Point) (V : Point → Set Point) (δ h B : ℝ) : Prop :=
  ∀ z ∈ S, ∃ u ∈ V z, ∃ v ∈ V z, det u v = h * δ^2 / (1+B)

variable {S E : Set Point} {ω : Point → CoVec} {δ h B R η ε : ℝ}
variable {u v z z' : Point}

theorem eval_dual (ξ : CoVec) (v : Point) :
    ξ v = v.1 * (dual ξ).1 + v.2 * (dual ξ).2 := by
  have h : v.1 • ((1,0) : Point) + v.2 • ((0,1) : Point) = v := by ext <;> simp
  exact (congrArg ξ h).symm.trans (by rw [map_add, map_smul, map_smul]; rfl)

theorem det_covectors (ξ ζ : CoVec) (u v : Point) :
    det u v * det (dual ξ) (dual ζ) = ξ u * ζ v - ξ v * ζ u := by
  rw [eval_dual ξ u, eval_dual ξ v, eval_dual ζ u, eval_dual ζ v, det, det]
  ring

theorem radius_sq (v : Point) : radius v ^ 2 = v.1^2 + v.2^2 :=
  Real.sq_sqrt (by unfold sqLen; positivity)

theorem euclidean_smul (s : ℝ) (v : Point) : radius (s • v) = |s| * radius v := by
  have he : sqLen (s • v) = s^2 * sqLen v := by
    simp only [sqLen, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [radius, he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

theorem radius_turn (v : Point) : radius (turn v) = radius v := by
  simp [radius, sqLen, turn, add_comm]

theorem eval_le (ξ : CoVec) (v : Point) : |ξ v| ≤ radius (dual ξ) * radius v := by
  have hr (x : Point) : 0 ≤ radius x := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (hr _) (hr _))
  rw [sq_abs, mul_pow, radius_sq, radius_sq, eval_dual]
  nlinarith only [sq_nonneg (v.1 * (dual ξ).2 - v.2 * (dual ξ).1)]

theorem exists_tangent (ξ : CoVec) : ∃ v : Point, radius v = 1 ∧ ξ v = 0 := by
  by_cases hr : radius (dual ξ) = 0
  · refine ⟨(1,0), by simp [radius, sqLen], ?_⟩
    have hv := eval_le ξ (1,0)
    rw [hr, zero_mul] at hv
    exact abs_nonpos_iff.mp hv
  have hp : 0 < radius (dual ξ) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
  refine ⟨(radius (dual ξ))⁻¹ • turn (dual ξ), ?_, ?_⟩
  · rw [euclidean_smul, radius_turn, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hr]
  · rw [map_smul, eval_dual ξ (turn _)]
    simp only [turn, smul_eq_mul]
    ring

theorem test_small (hh : 1 ≤ h) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hin : ∀ v, radius v ≤ δ → v ∈ E)
    (hω : δ * radius (dual (ω z)) ≤ B)
    (hv : radius v ≤ δ / (1+B)) : v ∈ test E h ω z := by
  have h₁ : 0 < h := zero_lt_one.trans_le hh
  have h₂ : 0 < 1+B := by positivity
  refine ⟨hin _ ?_, (eval_le _ _).trans ?_⟩
  · rw [euclidean_smul, abs_of_pos (inv_pos.mpr h₁)]
    exact (mul_le_of_le_one_left (show 0 ≤ radius v from Real.sqrt_nonneg _)
      (inv_le_one_of_one_le₀ hh)).trans (hv.trans (div_le_self hδ.le (by linarith)))
  · refine (mul_le_mul_of_nonneg_left hv (show 0 ≤ radius (dual (ω z))
      from Real.sqrt_nonneg _)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ h₂]
    linarith

theorem test_frame (hh : 1 ≤ h) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hin : ∀ v, radius v ≤ δ → v ∈ E)
    (hω : ∀ z ∈ S, δ * radius (dual (ω z)) ≤ B) :
    HasFrame S (test E h ω) δ h B := by
  intro z hz
  obtain ⟨v,hv,ht⟩ := exists_tangent (ω z)
  have h₁ : 0 < h := zero_lt_one.trans_le hh
  have h₂ : 0 < 1+B := by positivity
  refine ⟨(h * δ) • v, ⟨hin _ ?_, ?_⟩, (δ / (1+B)) • turn v,
    test_small hh hδ hB hin (hω _ hz) ?_, ?_⟩
  · rw [smul_smul, inv_mul_cancel_left₀ h₁.ne', euclidean_smul, hv, mul_one, abs_of_pos hδ]
  · rw [map_smul, ht, smul_zero, abs_zero]
    exact zero_le_one
  · rw [euclidean_smul, radius_turn, hv, mul_one, abs_of_pos (div_pos hδ h₂)]
  · have he : v.1^2 + v.2^2 = 1 := by rw [← radius_sq, hv, one_pow]
    simp only [det, turn, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    calc
      _ = h * δ^2 / (1+B) * (v.1^2 + v.2^2) := by ring
      _ = _ := by rw [he, mul_one]

theorem test_outer (hh : 0 < h) (hout : ∀ v ∈ E, radius v ≤ R * δ)
    (hv : v ∈ test E h ω z) : radius v ≤ h * R * δ := by
  have h₁ := hout _ hv.1
  rw [euclidean_smul, abs_of_pos (inv_pos.mpr hh), inv_mul_le_iff₀ hh] at h₁
  exact h₁.trans_eq (by ring)

/-- A comparison of unnormalised one-forms suffices even where the two
test sets have very different principal axes. -/
theorem test_parallel (hh : 0 < h) (hδ : 0 < δ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hsmall : η * (h * R) ≤ ε)
    (hbal : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∀ v ∈ E, c • v ∈ E)
    (hout : ∀ v ∈ E, radius v ≤ R * δ)
    (hω : δ * radius (dual (ω z' - ω z)) ≤ η)
    (hv : v ∈ test E h ω z) : (1+ε)⁻¹ • v ∈ test E h ω z' := by
  have h₁ : 0 < 1+ε := by positivity
  have h₂ := test_outer hh hout hv
  have h₃ : |(ω z' - ω z) v| ≤ ε := by
    apply le_of_mul_le_mul_left _ hδ
    calc
      _ ≤ δ * (radius (dual (ω z' - ω z)) * radius v) :=
        mul_le_mul_of_nonneg_left (eval_le _ _) hδ.le
      _ ≤ η * (h * R * δ) := by
        rw [← mul_assoc]
        exact mul_le_mul hω h₂ (Real.sqrt_nonneg _) hη
      _ ≤ δ * ε := (show η * (h * R * δ) = δ * (η * (h * R)) by ring).trans_le
        (mul_le_mul_of_nonneg_left hsmall hδ.le)
  refine ⟨?_, ?_⟩
  · rw [smul_comm]
    exact hbal _ (inv_pos.mpr h₁).le (inv_le_one_of_one_le₀ (by linarith)) _ hv.1
  · rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr h₁),
      inv_mul_le_iff₀ h₁, mul_one]
    have ht := add_le_add hv.2 h₃
    rw [sub_apply] at ht
    calc
      _ = |ω z v + (ω z' v - ω z v)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans ht

theorem test_transport {E' : Set Point} {ω' : Point → CoVec} {L : Point →L[ℝ] Point}
    (hL : MapsTo L E E') (hpull : ∀ v, ω' z' (L v) = ω z v)
    (hv : v ∈ test E h ω z) : L v ∈ test E' h ω' z' := by
  constructor
  · rw [← map_smul]
    exact hL hv.1
  · rw [hpull]
    exact hv.2

end GsqgSingular.BareTangent
