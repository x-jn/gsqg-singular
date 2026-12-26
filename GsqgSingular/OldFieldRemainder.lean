/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldH3

@[expose] public section

/-!
# Older and younger contributions on the preceding plateau

We work at arbitrary horizontal positions in the preceding frame. The
subtracted matrix may have a nonzero error. The far cutoff has its own
scale and orientation, independent of the observation frame.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace GsqgSingular.OldField
open MovingFrame Synthesis PV Causal.Exterior
open PV.Convolution (exteriorVelocity)

variable {α δ Δ d ν ρ H R A B η : ℝ} {e p : Point} {U V : Point → Point}
  {S : Finset ℕ} {g : ℕ → Field} {f : Field} {r b l : ℕ → ℝ} {u : ℕ → Point} {M : Mat}

theorem scaled_grad_bound (hδ : 0 < δ) (he : dot e e = 1) (hc : ContDiff ℝ ∞ U)
    (M : Mat) (x : Point) :
    ‖fderiv ℝ (scaled δ e M U) x‖ ≤ 4 * ‖fderiv ℝ U ((δ • rotation e) x) - M‖ := by
  rw [scaled_fderiv hδ hc]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul (norm_transpose he) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_rotation he) (norm_nonneg _))) (norm_nonneg _)
    zero_le_two).trans_eq ?_
  ring

theorem scale_zero (h : Solenoidal U) (δ : ℝ) (e : Point) (M : Mat) :
    scaled δ e M U 0 = 0 := by
  simp only [scaled,map_zero,h.zero_at_origin,sub_zero]

theorem gradient_spread (hc : ContDiff ℝ ∞ U) (hr : 0 < R) (hB : 0 ≤ B)
    (h₁ : ‖fderiv ℝ U 0‖ ≤ η)
    (h₂ : ∀ z ∈ box R, ‖iteratedFDeriv ℝ 2 U z‖ ≤ B) (z : Point) (hz : z ∈ box R) :
    ‖fderiv ℝ U z‖ ≤ η + 2 * B * R := by
  have hcv : Convex ℝ (box R) := convex_closedBall _ _
  have h0 : (0 : Point) ∈ box R := Metric.mem_closedBall_self (by positivity)
  have hh := hcv.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hc.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y)
    (fun y hy => (second_of_iterated U y).le.trans (h₂ y hy)) h0 hz
  rw [sub_zero] at hh
  have hn := (norm_sub_norm_le _ _).trans (hh.trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hB))
  linarith only [h₁,hn]

theorem odd_spread (hc : ContDiff ℝ ∞ U) (hr : 0 < R) (h₀ : U 0 = 0)
    (h : ∀ z ∈ box R, ‖fderiv ℝ U z‖ ≤ B) (z : Point) (hz : z ∈ box R) :
    ‖U z‖ ≤ B * ‖z‖ := by
  have hcv : Convex ℝ (box R) := convex_closedBall _ _
  have h0 : (0 : Point) ∈ box R := Metric.mem_closedBall_self (by positivity)
  have hh := hcv.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hc.differentiable (by simp) y) h h0 hz
  rwa [h₀,sub_zero,sub_zero] at hh

def background (α δ Δ d : ℝ) (e p : Point) (M : Mat) (S : Finset ℕ) (g : ℕ → Field)
    (f : Field) : Point → Point :=
  scaled δ e M (old α S g + exteriorVelocity α (Δ*d) (transpose p) f)

/-- The error from the old linearization and the far field loses no
factor of the horizontal coordinate in the gradient. In the value
estimate the only additional factor is the distance from the centre. -/
theorem background_estimate (ha : 1 < α) (hb : α < 2) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {δ Δ d ν ρ H R η : ℝ} {e p : Point} {M : Mat}
      {S : Finset ℕ} {g : ℕ → Field} {r b l : ℕ → ℝ} {u : ℕ → Point} {f : Field},
      Layers α ρ H S g r b l u → 0 < R → 0 < δ → 0 < Δ → 0 < d →
      dot e e = 1 → dot p p = 1 → Measurable f → (∀ y, |f y| ≤ ν*Δ^α) →
      (∀ y, f (-y) = f y) → 4*δ*R ≤ ρ/4 → ‖fderiv ℝ (old α S g) 0 - M‖ ≤ η →
      let W := background α δ Δ d e p M S g f
      let E := 4*η + A*H*R*(δ/ρ) + B*ν*d^(-α)
      ContDiff ℝ ∞ W ∧ (∀ z, W (-z) = -W z) ∧
      ∀ z ∈ box R, ‖fderiv ℝ W z‖ ≤ E ∧ ‖W z‖ ≤ E*‖z‖ := by
  obtain ⟨C,hC,hg⟩ := old_gevrey ha hb
  obtain ⟨D,hD,hv⟩ := far_gevrey ha hb
  refine ⟨64*C^3,4*D^2,by positivity,by positivity,?_⟩
  intro δ Δ d ν ρ H R η e p M S g r b l u f h hR hδ hΔ hd he hp hf hν ho hbox hM W E
  have hold := h.solenoidal ha hb
  have hfar := solenoidal_exterior ha (mul_pos hΔ hd) hp hf hν ho
  have hρ := h.positive
  have hH := h.rate
  let P := scaled δ e M (old α S g)
  let Q := scaled δ e 0 (exteriorVelocity α (Δ*d) (transpose p) f)
  have hc : ContDiff ℝ ∞ P := scaled_smooth hold.smooth δ e M
  have hd' : ContDiff ℝ ∞ Q := scaled_smooth hfar.smooth δ e 0
  have hW : W = P + Q := scaled_split _ _ _ _ _
  have hcW : ContDiff ℝ ∞ W := by rw [hW]; exact hc.add hd'
  have hP : ‖fderiv ℝ P 0‖ ≤ 4*η := by
    refine (scaled_grad_bound hδ he hold.smooth M 0).trans ?_
    rw [map_zero]
    exact mul_le_mul_of_nonneg_left hM (by norm_num)
  have hQ (z : Point) : ‖fderiv ℝ Q z‖ ≤ 4*D^2*ν*d^(-α) := by
    have h1 := hv hΔ hd hp hf hν 1 ((δ • rotation e) z)
    rw [norm_iteratedFDeriv_one,Nat.cast_one,sub_self,Real.rpow_zero,one_mul,
      show (1 : ℝ)-α-1 = -α by ring] at h1
    refine (scaled_grad_bound hδ he hfar.smooth 0 z).trans ?_
    rw [sub_zero]
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by
      norm_num
      ring)
  have h₂ (z : Point) (hz : z ∈ box R) :
      ‖iteratedFDeriv ℝ 2 P z‖ ≤ 32*C^3*H*(δ/ρ) := by
    have hz' := h.small (rectangle_scaled_small he hδ hbox hz)
    refine (scaled_iterated hδ he hold.smooth (.inl le_rfl) z).trans ?_
    refine (mul_le_mul_of_nonneg_left (hg h hz' 2 (by norm_num) δ hδ) (by positivity)).trans_eq ?_
    norm_num [Nat.factorial]
    ring
  have hgrad (z : Point) (hz : z ∈ box R) : ‖fderiv ℝ W z‖ ≤ E := by
    rw [hW,fderiv_add (hc.differentiable (by simp) z) (hd'.differentiable (by simp) z)]
    refine (norm_add_le _ _).trans ((add_le_add
      (gradient_spread hc hR (by positivity) hP h₂ z hz) (hQ z)).trans_eq ?_)
    unfold E
    ring
  have hz : W 0 = 0 := scale_zero (hold.add hfar) δ e M
  refine ⟨hcW,?_,fun z h' => ⟨hgrad z h',odd_spread hcW hR hz hgrad z h'⟩⟩
  intro z
  unfold W background
  simp only [scaled,map_neg,(hold.add hfar).odd,map_sub]
  abel

/-- Errors for the profile term can now be added without changing the
coefficient of the predicted shear or the oscillatory entry. -/
theorem gradient_compare (hc : ContDiff ℝ ∞ U) (hd : ContDiff ℝ ∞ V)
    (x : Point) (hU : ‖fderiv ℝ U x‖ ≤ A) (hV : ‖fderiv ℝ V x - M‖ ≤ B) :
    ‖fderiv ℝ (U + V) x - M‖ ≤ A+B := by
  rw [fderiv_add (hc.differentiable (by simp) x) (hd.differentiable (by simp) x),add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add hU hV)

end GsqgSingular.OldField
end
