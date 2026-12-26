/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartPrice

@[expose] public section

/-!
# Uniform margins for the local source estimates
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

/-- The exponent covers both scale changes and the quadratic
coefficient of the summed kernel expansion. -/
def Margin (R e θ : ℝ) : Prop :=
  1 ≤ R ∧ 0 ≤ e ∧ 100000 * R^16 * e ≤ θ

namespace Margin
variable {R e θ x y z c : ℝ}

theorem pos (h : Margin R e θ) : 0 < R := zero_lt_one.trans_le h.1

theorem term (h : Margin R e θ) {n : ℕ} (hn : n ≤ 16)
    (hc : c ≤ 100000) (hu : x ≤ c * R^n * e) : x ≤ θ := by
  refine hu.trans (le_trans ?_ h.2.2)
  exact mul_le_mul_of_nonneg_right (mul_le_mul hc (pow_le_pow_right₀ h.1 hn)
    (pow_nonneg h.pos.le _) (by norm_num)) h.2.1

theorem direct (h : Margin R e θ) (hu : x ≤ e) : x ≤ θ :=
  h.term (n := 0) (c := 1) (by decide) (by norm_num) (by simpa using hu)


theorem early (h : Margin R e θ) {a b : ℝ} {n : ℕ} (hn : n ≤ 15)
    (hc : c ≤ 100000) (hc₀ : 0 ≤ c) (ha : 0 ≤ a) (ha' : a ≤ R)
    (hb : 0 ≤ b) (hb' : b ≤ e) (hx : x ≤ c * R^n) :
    a * (b * x) ≤ θ := by
  have hr := h.pos
  apply h.term (n := n+1) (by omega) hc
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hb) ha).trans ?_
  exact (mul_le_mul ha' (mul_le_mul_of_nonneg_right hb' (by positivity))
    (by positivity) hr.le).trans_eq (by rw [pow_succ]; ring)

theorem late (h : Margin R e θ) {a : ℝ} {n : ℕ} (hn : n ≤ 15)
    (hc : c ≤ 100000) (hc₀ : 0 ≤ c) (ha : 0 ≤ a) (ha' : a ≤ R)
    (hx : x ≤ c * R^n * e) : a * x ≤ θ := by
  have hr := h.pos
  have he := h.2.1
  apply h.term (n := n+1) (by omega) hc
  exact ((mul_le_mul_of_nonneg_left hx ha).trans
    (mul_le_mul_of_nonneg_right ha' (by positivity))).trans_eq (by rw [pow_succ]; ring)

end Margin

variable {P : Moving} {G : Grid} {K ε L R J e d θ : ℝ} {m : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (O : Observation (domain ε) m H) (S : P.Stretch) (D : KernelData ε m)
    {v u f : P.Paths G K (domain ε) m}


theorem mixed_small (h : Margin R e θ)
    (hc : S.maxScale^m ≤ R) (hq : quadCost D ≤ R) (hy : P.yCost m ≤ R)
    (hs : ‖S.toPlain f‖ + ‖S.toPlain v‖ ≤ 1/16)
    (hv : ‖v‖ ≤ R) (hf : ‖S.toPlain f‖ ≤ R*e) :
    P.Y O (mixed (S.Q D) f v) ≤ θ := by
  have hr := h.pos
  have he := h.2.1
  have hm := pow_nonneg S.nonneg m
  have hq₀ := quadCost_nonneg D
  refine (mixed_price O S D hs hv hf).trans ?_
  apply h.late (n := 5) (c := 2) (by decide) (by norm_num) (by norm_num) (P.yCost_pos m).le hy
  calc
    _ ≤ R^2 * R * R * (R*e) + R^2 * R * R * (R*e) := by gcongr
    _ = _ := by ring

theorem derivative_small (h : Margin R e θ)
    (hc : S.maxScale^m ≤ R) (hq : quadCost D ≤ R) (hy : outerCost m + P.D * P.re ≤ R)
    (hs : ‖S.toPlain u‖ + ‖S.toPlain v‖ ≤ 1/16)
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hd : ‖u-v‖ ≤ 2*R^2*e) :
    P.Y O (S.Q D u - S.Q D v) ≤ θ := by
  have hr := h.pos
  have he := h.2.1
  have hm := pow_nonneg S.nonneg m
  have hq₀ := quadCost_nonneg D
  refine (derivative_price O S D hs hu hv hd).trans ?_
  apply h.late (n := 7) (c := 4) (by decide) (by norm_num) (by norm_num)
    (add_nonneg (outerCost_pos _).le (mul_nonneg P.Dpos.le P.re_pos.le)) hy
  calc
    _ ≤ R^3 * R * (R+R) * (2*R^2*e) := by gcongr
    _ = _ := by ring


theorem replacement_small (h : Margin R e θ) (h' : Margin J d θ)
    (hc : S.maxScale^m ≤ R) (hq : quadCost D ≤ J) (hy : P.D ≤ R)
    (he : P.re ≤ e) (hL : inScale S P.J L)
    (hl : L^m ≤ J) (hO : outerCost m ≤ J) (hJR : J ≤ R)
    (hs : ‖S.toPlain u‖ + ‖S.toPlain v‖ ≤ 1/16)
    (hu : P.sliceMass P.I u ≤ R) (hv : P.sliceMass P.I v ≤ R)
    (hu' : P.sliceMass P.J u ≤ J) (hv' : P.sliceMass P.J v ≤ J)
    (hd : P.sliceMass P.J (u-v) ≤ J*d) :
    P.Y O (S.Q D u - S.Q D v) ≤ θ+θ := by
  have hr := h.pos
  have hj := h'.pos
  have hd₀ := h'.2.1
  have hm := pow_nonneg S.nonneg m
  have hl₀ := pow_nonneg (zero_le_one.trans hL.1) m
  have hq₀ := quadCost_nonneg D
  refine (replacement_price O S D hL hs hu hv hu' hv' hd).trans (add_le_add ?_ ?_)
  · apply h'.late (n := 6) (c := 2) (by decide) (by norm_num) (by norm_num) (outerCost_pos m).le hO
    calc
      _ ≤ J^3 * J * (J+J) * (J*d) := by gcongr
      _ = _ := by ring
  · have hq' := hq.trans hJR
    apply h.early (n := 6) (c := 4) (by decide) (by norm_num) (by norm_num) P.Dpos.le hy
      P.re_pos.le he
    calc
      _ ≤ R^3 * R * (R+R) * (R+R) := by gcongr
      _ = _ := by ring


variable {α : ℝ} {φ : ℝ → ℝ} (w : Propagator.StripProfile α ε φ) (h₀ : P.r₀ ≤ 1)
    (B : C(P.Time,ℝ))

theorem cross_small (h : Margin R e θ)
    (hc : S.maxScale^m ≤ R) (hq : productCost m ≤ R) (hy : P.yCost m ≤ R)
    (hv : ‖v‖ ≤ R) (hf : ‖S.toPlain f‖ ≤ R*e) (hB : ‖B‖ ≤ R) :
    P.Y O (LateLipschitz.bilinear w h₀ B f v) ≤ θ := by
  have hr := h.pos
  have he := h.2.1
  have hm := pow_nonneg S.nonneg m
  have hq₀ := productCost_nonneg m
  refine (cross_price O S w h₀ B hv hf hB).trans ?_
  apply h.late (n := 6) (c := 2) (by decide) (by norm_num) (by norm_num) (P.yCost_pos m).le hy
  calc
    _ ≤ R*(R^2 * R * (R*e) * R) + R*(R^2 * R * (R*e) * R) := by gcongr
    _ = _ := by ring

theorem self_small (h : Margin R e θ) (h' : Margin J d θ)
    (hc : S.maxScale^m ≤ R) (hq : productCost m ≤ J) (hy : P.D ≤ R) (he : P.re ≤ e)
    (hL : inScale S P.J L) (hl : L^m ≤ J) (hO : outerCost m ≤ J) (hJR : J ≤ R)
    (hB : ‖B‖ ≤ R) (hB' : ∀ t : P.Time, (t:ℝ) ∈ P.J → |B t| ≤ J*d)
    (hv : P.sliceMass P.I v ≤ R) (hv' : P.sliceMass P.J v ≤ J) :
    P.Y O ((1/2:ℂ) • LateLipschitz.bilinear w h₀ B v v) ≤ θ+θ := by
  have hr := h.pos
  have hj := h'.pos
  have hd₀ := h'.2.1
  have hm := pow_nonneg S.nonneg m
  have hl₀ := pow_nonneg (zero_le_one.trans hL.1) m
  have hq₀ := productCost_nonneg m
  refine (self_price O S w h₀ B hL hB (mul_nonneg hj.le hd₀) hB' hv hv').trans (add_le_add ?_ ?_)

  · apply h'.late (n := 7) (c := 1) (by decide) (by norm_num) (by norm_num) (outerCost_pos m).le hO
    calc
      _ ≤ J*d * (J^3 * J * J^2) := by gcongr
      _ = _ := by ring
  · have hq' := hq.trans hJR
    apply h.early (n := 7) (c := 1) (by decide) (by norm_num) (by norm_num) P.Dpos.le hy
      P.re_pos.le he
    calc
      _ ≤ R * (R^3 * R * R^2) := by gcongr
      _ = _ := by ring

end GsqgSingular.LateStart
