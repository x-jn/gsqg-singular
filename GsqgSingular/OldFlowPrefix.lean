/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowScales

@[expose] public section

/-!
# Comparison on every prefix, including the first wave

For a first wave the entry is zero. In that case the early coefficient
test is vacuous. On any wave the observation may precede the late interval.
-/

noncomputable section
namespace GsqgSingular.OldFlow
set_option maxRecDepth 4096
open Set Real MeasureTheory Filter Stretch MovingFrame

variable {T a b l p q f K β β₁ κ : ℝ} {s ν : ℝ → ℝ}
    {M D : ℝ → Mat} {S : ℝ → Set Mat}
    (F : Frame T M) (G : Frame T D)

theorem common_prefix
    (hsize : Range K l p q T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (hm : ContinuousOn M (Icc 0 b)) (hd : ContinuousOn D (Icc 0 b))
    (h : LateClock a T l⁻¹ f K s ν) (hp : Coefficients K β β₁ κ)
    (hr : ∀ r s, 0 ≤ r → r ≤ s → s ≤ T → F.g r ≤ 2*F.g s)
    (hclose : ∀ r ∈ Icc 0 a, ‖relative F G r - (1,0)‖ ≤ 1/2)
    (he : ∀ r ∈ Ioo 0 (min a b), ∀ P ∈ S r, Shear (localEntry F r P)
      (chi (M r) (F.e r)) (p^4) ((p⁻¹)^10))
    (hs : ∀ r ∈ Icc a b, 0 < (relative F G r).1 ∧
      -((l⁻¹)^350) ≤ (relative F G r).2/(relative F G r).1)
    (hc : ∀ r ∈ Icc a b, WaveEntry F r l⁻¹ f K β β₁ 1 s ν (D r))
    (hw : ∀ r ∈ Icc a b, ∀ P ∈ S r, ∃ ξ, |ξ| ≤ 1 ∧
      WaveEntry F r l⁻¹ f K β β₁ ξ s ν P) :
    CommonGrowth S G.g 0 b (q^5) := by
  intro A hA
  have h₀ : 128 ≤ p := hsize.old_large
  have hp₀ : 1 ≤ p := by linarith only [h₀]
  have hma : min a b ≤ a := min_le_left _ _
  have hmb : min a b ≤ b := min_le_right _ _
  have hT := hmb.trans hb.2
  have ht : 0 ≤ min a b := le_min ha.1 hb.1
  have hgg (r : ℝ) (hr : r ∈ Icc 0 b) := G.positive r (Icc_subset_Icc_right hb.2 hr)
  have hs₀ := hsize.shear ht hT (B := p^4) (by positivity) le_rfl
  have h₁ := early_wave F G (Icc_subset_Icc_right hT) (hm.mono (Icc_subset_Icc_right hmb))
    (fun _ _ h' h'' h''' => hr _ _ h' h'' (h'''.trans hT))
    (fun _ h' => hclose _ (Icc_subset_Icc_right hma h')) (by positivity) (by positivity) he
    (hsize.absorb ht hT (by positivity) le_rfl (by positivity) le_rfl)
    A (hA.mono fun _ h' h'' => h' (Icc_subset_Icc_right hmb h''))
  have h₂ : Growth A G.g (min a b) b p := by
    rcases le_total a b with hab|hba
    · rw [min_eq_left hab]
      have ht' : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha.1
      have h₃ := late_wave F G (Icc_subset_Icc ha.1 hb.2) (hm.mono ht') (hd.mono ht')
        (h.restrict ⟨hab,hb.2⟩) hp hsize.small.1 hsize.small.2.1 hsize.small.2.2 hs hc hw
        A (hA.mono fun _ h' h'' => h' (ht' h''))
      exact h₃.weaken (fun _ h' => (hgg _ (ht' h')).le) hsize.late
    · rw [min_eq_right hba]
      exact (Growth.point A G.g b).weaken
        (fun _ h' => (hgg _ (Icc_subset_Icc_left hb.1 h')).le) hp₀
  refine (h₁.join h₂ ⟨ht,hmb⟩ hgg hs₀.1 hp₀).weaken (fun _ h' => (hgg _ h').le) ?_
  exact (mul_le_mul_of_nonneg_right hs₀.2 (zero_le_one.trans hp₀)).trans
    (by rw [← pow_succ]; exact hsize.next)

/-- Direct application to any AC fundamental matrix on a subinterval.
The result also covers a measurable coefficient selected independently
at each instant, once the columns have been constructed. -/
theorem CommonGrowth.propagator {g : ℝ → ℝ} {A : ℝ → Mat} {u v : ℝ} {Q : Mat}
    (h : CommonGrowth S g 0 b K) (hs : Selected S 0 b A)
    (ht : ∀ r ∈ Icc 0 b, ∀ P ∈ S r, traceless P)
    (hu : u ∈ Icc 0 b) (hv : v ∈ Icc u b)
    (hg : ∀ r ∈ Icc 0 b, 0 < g r) (hk : 0 ≤ K)
    {Φ : ℝ → Mat} (hΦ : ∀ x, LinearPath A u v (fun t => Φ t x))
    (h₀ : ∀ x, Φ u x = x) (hQ : ∀ x, Φ v (Q x) = x) (hR : ∀ x, Q (Φ v x) = x) :
    opE (Φ v) = opE Q ∧ opE (Φ v) ≤ K * (g v / g u) :=
  (h A hs).propagator (hs.mono fun _ h' hr => hull_traceless (h' hr) (ht _ hr))
    hu hv (hg _ hu) (hg _ ⟨hu.1.trans hv.1,hv.2⟩).le hk hΦ h₀ hQ hR

end GsqgSingular.OldFlow
end
