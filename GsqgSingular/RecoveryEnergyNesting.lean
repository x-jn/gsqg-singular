/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyRectangles

@[expose] public section

/-!
# From the local plateau and support hypotheses to physical separation

One moving test uses the exact square root radius. The first layer uses
the full physical period in the horizontal coordinate.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

variable {α b c C first B S : ℝ} {n i : ℕ} {Ω : ℕ → Window}
  {z : Trials Ω α b first c C} {y : ℕ → Stage b} {hα : 1 < α} {hu : α < 2}

def Plateaus (hα : 1 < α) (hu : α < 2) (B S : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) : Prop :=
  ∀ s ∈ Icc 0 S, ∀ j ≤ n, ∀ x : Point, |x.1| ≤ horizontal α b first j →
    |x.2| ≤ 1/2 → strip hα hu.le B (T_pos b) n z j s
      (TrialGap.axes (axis y j s) (span y first s j) x) = 1

def Nested (hα : 1 < α) (hu : α < 2) (B S : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) : Prop :=
  let Y := TrialYoung.younger hα hu.le B n z
  (∀ s ∈ Icc 0 S, ∀ x ∈ cell, Y 0 s x ≠ 0 → |x.2| ≤ first/8) ∧
  ∀ s ∈ Icc 0 S, ∀ i, i+1 ≤ n → ∀ x ∈ cell, Y (i+1) s x ≠ 0 →
    let Z := coord (axis y (i+1) s) (span y first s (i+1)) x
    |Z.1| ≤ Q b (i+1) ∧ |Z.2| ≤ (L b (i+1) ^ 30)⁻¹

theorem younger_periodic (hα : 1 < α) (hu : α ≤ 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    Periodic (TrialYoung.younger hα hu B n z j t) := by
  intro x k
  refine Finset.sum_congr (rfl : Finset.range (n-j) = Finset.range (n-j)) fun l _ => ?_
  exact congrArg (Schauder.amplitude z (j+l+1) * ·)
    ((strip_regular hα hu B (T_pos b) n z (j+l+1) ht).2 x k)

theorem Nested.protected (h : Nested hα hu B S n z y) (p : Plateaus hα hu B S n z y)
    (hf : 0 < first) (hf' : first ≤ 1) (hb : 40 ≤ b) (hs : S ≤ T b)
    (hr : ∀ i, Q b (i+1) + 1/4 ≤ GlobalEnergy.testRadius α b i) :
    Protected hα hu B S n z y (region α first y) := by
  intro t ht j hj
  have ht' := Icc_subset_Icc_right hs ht
  have hδ : 0 < span y first t j :=
    width_pos hf (fun r _ => (y r).F.positive _ ht')
  have he := axis_unit y j ht'
  refine ⟨patch_open _ _ _, patch_constant he hδ
    (strip_regular hα hu.le B (T_pos b) n z j ht').2
    (fun x hx hy => p t ht j hj x hx.le hy.le), ?_⟩
  intro x hx a ha
  have hy : ∀ x' ∈ cell, TrialYoung.younger hα hu.le B n z j t x' ≠ 0 →
      |(coord (axis y j t) (span y first t j) x').1| ≤ horizontal α b first j - 1/4 ∧
      |(coord (axis y j t) (span y first t j) x').2| ≤ 1/2 - 1/4 := by
    intro u hu' hn
    cases j with
    | zero => exact first_inner hf hf' hu' (h.1 t ht u hu' hn)
    | succ i =>
      obtain ⟨h₁,h₂⟩ := h.2 t ht i hj u hu' hn
      exact ⟨h₁.trans (le_sub_iff_add_le.mpr (hr i)),
        h₂.trans ((vertical_margin hb _).trans (by norm_num))⟩
  exact (by ring : span y first t j / 4 = span y first t j * (1/4)).trans_le
    (patch_distance he hδ (younger_periodic hα hu.le B n z j ht') hy hx a ha)

theorem Nested.separated {P : Division}
    (h : Nested hα hu B S n z y) (p : Plateaus hα hu B S n z y)
    (hf : 0 < first) (hf' : first ≤ 1) (hb : 40 ≤ b) (hs : S ≤ T b)
    (hr : ∀ i, Q b (i+1) + 1/4 ≤ GlobalEnergy.testRadius α b i)
    (hi : i+1 ≤ n) (hreg : P.regular S) (hU : P.U = region α first y)
    (hwidth : ∀ s ∈ Icc 0 S, ∀ k < i+1, span y first s (i+1) ≤ span y first s k / 4)
    (hG : ∀ l < P.N+1, ∀ t ∈ Ioo 0 (P.ℓ l), ∀ x ∈ central α b i, |x.2| ≤ 1/2 →
      let s := t+P.τ l
      P.G l t (TrialGap.axes (axis y (i+1) s) (span y first s (i+1)) x) = 1)
    (hdis : ∀ l < P.N+1, ∀ t ∈ Ioo 0 (P.ℓ l), ∀ k < i+1,
      ∀ x ∈ tsupport (P.G l t), ∀ x' ∉ region α first y (t+P.τ l) k,
        span y first (t+P.τ l) k / 10 ≤ PV.radius (x'-x)) :
    P.separated hα hu B S n z y i := by
  have hh : Protected hα hu B S n z y P.U := hU.symm ▸ h.protected p hf hf' hb hs hr
  refine hh.separated hf hs hi hreg.1 hwidth ?_ (by rw [hU]; exact hdis)
  intro l hl t ht
  rw [hU]
  have ht' := Ioo_subset_Icc_self ht
  have htime := Icc_subset_Icc_right hs (hreg.1.mem hl ht')
  have hδ : 0 < span y first (t+P.τ l) (i+1) :=
    width_pos hf (fun r _ => (y r).F.positive _ htime)
  refine patch_constant (axis_unit y (i+1) htime) hδ ((hreg.2.1 l hl).1 _ ht').2 ?_
  intro x hx hy
  refine hG l hl t ht x (GlobalEnergy.test_square_subset hα hu b i ?_) hy.le
  have hx' : |x.1| ≤ GlobalEnergy.testRadius α b i := hx.le
  have hy' : |x.2| ≤ GlobalEnergy.testRadius α b i :=
    hy.le.trans ((by norm_num : (1/2:ℝ) ≤ 2).trans (test_lower hα hu hb _))
  exact ⟨⟨(abs_le.mp hx').1,(abs_le.mp hy').1⟩,⟨(abs_le.mp hx').2,(abs_le.mp hy').2⟩⟩

theorem Plateaus.ball (h : Plateaus hα hu B S n z y)
    (hf : 0 < first) (hf' : first ≤ 1) (hb : 40 ≤ b) (hs : S ≤ T b) :
    ∀ i ≤ n, ∀ t ∈ Icc 0 S, ∀ z', PV.radius z' ≤ span y first t i / 2 →
      strip hα hu.le B (T_pos b) n z i t z' = 1 := by
  intro i hi t ht x hx
  have ht' := Icc_subset_Icc_right hs ht
  have hδ : 0 < span y first t i :=
    width_pos hf (fun r _ => (y r).F.positive _ ht')
  have he := axis_unit y i ht'
  let u := coord (axis y i t) (span y first t i) x
  have hr : PV.radius u ≤ 1/2 := by
    change PV.radius ((span y first t i)⁻¹ • MovingFrame.transpose (axis y i t) x) ≤ _
    rw [PV.Convolution.radius_smul,abs_of_pos (inv_pos.mpr hδ),transpose_radius he,
      inv_mul_le_iff₀ hδ]
    exact hx.trans_eq (by ring)
  have hm : 1/2 ≤ horizontal α b first i := by
    cases i with
    | zero =>
      rw [horizontal,le_div_iff₀ hf]
      linarith [Real.pi_pos]
    | succ i =>
      exact (by norm_num : (1/2:ℝ) ≤ 2).trans (test_lower hα hu hb i)
  have hn := (PV.norm_le_radius u).trans hr
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hn
  have hv := h t ht i hi u (hn.1.trans hm) hn.2
  unfold u at hv
  rwa [axes_coord he hδ] at hv

end GsqgSingular.RecoveryEnergy
