/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphTrace

@[expose] public section

/-!
# Summing initial data of all spatial orders

The lift constant R may depend on the vertical order at the initial
time. The integer p records the horizontal derivatives. The selected
band for the initial data is always the interval of radius 7/2.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {K k T R : ℝ} {G : Grid} (P : Moving) (O : Observation E m H)

def traceMode (T : ℝ) (N X : P.Paths G K E m) (j : ℤ) :=
  P.tracePrice T (P.Ymode O K (G.freq j) (coeff N j))
    ((P.Z O).mode K (G.freq j) (coeff X j))

theorem traceMode_sum (T : ℝ) (N X : P.Paths G K E m) :
    HasSum (P.traceMode O T N X) (P.tracePrice T (P.Y O N) ((P.Z O).mass X)) :=
  ((P.Y_summable O N).hasSum.mul_left (T * P.Γ)).add
    (((P.Z O).summable X).hasSum.mul_left (P.Q * (P.Γ + 1) * P.L^5))

theorem traceMode_nonneg (hT : 0 ≤ T) (N X : P.Paths G K E m) (j : ℤ) :
    0 ≤ P.traceMode O T N X j :=
  P.tracePrice_nonneg hT (P.Ymode_nonneg ..) ((P.Z O).mode_nonneg ..)

theorem supported_sum {t : ℤ → ℝ} (N X : P.Paths G K E m) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hn : ∀ j, 0 ≤ t j) (hz : ∀ j, 7/2 < |G.freq j| → t j = 0)
    (hb : ∀ j, |G.freq j| ≤ 7/2 → t j ≤ R * P.traceMode O T N X j) :
    Summable t ∧ ∑' j, t j ≤ R * P.tracePrice T (P.Y O N) ((P.Z O).mass X) := by
  have hi (j : ℤ) : t j ≤ R * P.traceMode O T N X j := by
    rcases le_or_gt |G.freq j| (7/2) with h|h
    · exact hb j h
    rw [hz j h]
    exact mul_nonneg hR (P.traceMode_nonneg O hT N X j)
  have hs := (P.traceMode_sum O T N X).mul_left R
  have ht := Summable.of_nonneg_of_le hn hi hs.summable
  exact ⟨ht,hasSum_le hi ht.hasSum hs⟩

/-- The same estimate covers every lifted vertical order. -/
theorem trace_sum {t : ℤ → ℝ} (p : ℕ) (N X : P.Paths G K E m) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hn : ∀ j, 0 ≤ t j) (hz : ∀ j, 7/2 < |G.freq j| → t j = 0)
    (hb : ∀ j, |G.freq j| ≤ 7/2 →
      t j ≤ R * ‖O.embed (coeff X j P.left)‖ / |G.freq j|)
    (htiny : ∀ j, 0 < |G.freq j| → |G.freq j| ≤ P.Q⁻¹ →
      ‖O.embed (coeff X j P.left)‖ ≤ T * |G.freq j| * (P.Γ * P.re) *
        P.sourceEarly K (G.freq j) (coeff N j)) :
    Summable (fun j => (1+|G.freq j|)^p * t j) ∧
      (∑' j, (1+|G.freq j|)^p * t j) ≤
        ((9/2)^p * R * P.re) * P.tracePrice T (P.Y O N) ((P.Z O).mass X) := by
  have hr := P.re_pos
  refine P.supported_sum O N X hT (by positivity) (fun j => mul_nonneg (by positivity) (hn j))
    (fun j hj => by rw [hz j hj,mul_zero]) ?_
  intro j hj
  have he := P.trace_div O hT K (G.freq j) (coeff N j) (coeff X j) (htiny j)
  have hd := hb j hj
  rw [mul_div_assoc] at hd
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (by linarith : 1+|G.freq j| ≤ 9/2) _) (hd.trans (mul_le_mul_of_nonneg_left he hR))
      (hn j) (by positivity)).trans_eq (by unfold traceMode; ring)

def initialCost (R : ℝ) (m : ℕ) := Real.exp (P.base * (7/2)) * (9/2)^m * R

theorem work_left_le (K : ℝ) {k y : ℝ} (u : C(P.Time,Jet E m))
    (hk : |k| ≤ 7/2) (hu : ‖u P.left‖ ≤ R * (P.re * y)) :
    P.work K k u P.left ≤ P.initialCost R m * y := by
  have hρ := (P.radius_bounds P.left).2
  have h₁ : Real.exp (P.radius P.left * height (ENNReal.ofReal K) k) ≤
      Real.exp (P.base * (7/2)) :=
    exp_le_exp.mpr (mul_le_mul hρ ((height_le ..).trans hk) (height_nonneg ..) P.base_pos.le)
  have he := A_le zero_le_one k (u P.left)
  rw [Horizontal.P,one_mul] at he
  have h₂ := he.trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+|k| ≤ 9/2) _) hu
    (norm_nonneg _) (by positivity))
  rw [work,P.allowance_early (show (P.left:ℝ) ≤ -P.S from P.early),div_mul_eq_mul_div,div_le_iff₀ P.re_pos]
  exact (mul_le_mul h₁ h₂ (A_nonneg zero_le_one ..) (exp_pos _).le).trans_eq
    (by unfold initialCost; ring)

theorem initial_sum (N X D : P.Paths G K E m) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hz : ∀ j, 7/2 < |G.freq j| → coeff X j P.left = 0)
    (hlift : ∀ j, |G.freq j| ≤ 7/2 →
      ‖coeff X j P.left‖ ≤ R * ‖O.embed (coeff X j P.left)‖)
    (htiny : ∀ j, 0 < |G.freq j| → |G.freq j| ≤ P.Q⁻¹ →
      ‖O.embed (coeff X j P.left)‖ ≤ T * |G.freq j| * (P.Γ * P.re) *
        P.sourceEarly K (G.freq j) (coeff N j)) :
    let u := fun j => P.primitive (G.freq j) (coeff X j) (coeff D j)
    Summable (fun j => P.work K (G.freq j) (u j) P.left) ∧
      (∑' j, P.work K (G.freq j) (u j) P.left) ≤
        P.initialCost R m * P.tracePrice T (P.Y O N) ((P.Z O).mass X) := by
  intro u
  refine P.supported_sum O N X hT (by unfold initialCost; positivity)
    (fun j => P.work_nonneg ..) ?_ ?_
  · intro j hj
    have h : u j P.left = 0 := by
      unfold u
      rw [P.primitive_left,hz j hj,smul_zero]
    simp [work,h,A]
  · intro j hj
    exact P.work_left_le K _ hj (P.primitive_left_le O hR hT K _ _ _ _
      (hlift j hj) (htiny j))

theorem tracePrice_bound {C : ℝ} (T : ℝ) (N X : P.Paths G K E m)
    (h : (P.Z O).mass X ≤ C * P.Y O N) :
    P.tracePrice T (P.Y O N) ((P.Z O).mass X) ≤ P.tracePrice T 1 C * P.Y O N := by
  have := P.Qpos
  have := P.Γpos
  have := P.Lpos
  unfold tracePrice
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ P.Q * (P.Γ+1) * P.L^5))).trans_eq (by ring)

end GsqgSingular.LateGraph.Moving
