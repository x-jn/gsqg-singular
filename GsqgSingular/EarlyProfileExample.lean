/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileUpgrade
public import GsqgSingular.EarlyProfileRange

@[expose] public section

/-!
# A nonconstant instance of the regularized profile construction

The terminal trace is an explicit plane bump. There is no prescribed
drift or slow profile, and the coefficient of the active kernel is one.
This is an application of the regularized transport theorem at every
positive cutoff scale. It makes no assertion about blowup.
-/

noncomputable section
open Set
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile
open PV.Convolution (taper taper_smooth taper_one taper_zero taper_mem taper_even)

variable {S α d R : ℝ}

def bump (x : Point) := taper x.1 * taper x.2

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  (taper_smooth.comp contDiff_fst).mul (taper_smooth.comp contDiff_snd)

theorem bump_mem (x : Point) : bump x ∈ Icc 0 1 :=
  ⟨mul_nonneg (taper_mem _).1 (taper_mem _).1,
   (mul_le_of_le_one_left (taper_mem _).1 (taper_mem _).2).trans (taper_mem _).2⟩

theorem bump_even (x : Point) : bump (-x) = bump x := by
  simp only [bump,Prod.fst_neg,Prod.snd_neg,taper_even]

theorem bump_left (x : Point) (h : 1 ≤ |x.1|) : bump x = 0 := by
  rw [bump,taper_zero (t := x.1) (by rw [Real.norm_eq_abs]; exact h),zero_mul]

theorem bump_top (x : Point) (h : 1 ≤ |x.2|) : bump x = 0 := by
  rw [bump,taper_zero (t := x.2) (by rw [Real.norm_eq_abs]; exact h),mul_zero]

theorem bump_compact : HasCompactSupport bump := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point) 1) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (le_of_not_gt fun h => hx (bump_left x h.le))
    (le_of_not_gt fun h => hx (bump_top x h.le))

theorem bump_range : 0 ∈ Set.range bump ∧ 1 ∈ Set.range bump := by
  have h : taper 0 = 1 := taper_one (by norm_num)
  exact ⟨⟨(2,0),bump_left _ (by norm_num)⟩,⟨(0,0),by simp [bump,h]⟩⟩

theorem bump_profile (ha : 1 < α) (hb : α < 2) (hS : 0 ≤ S)
    (hR : 1 ≤ R) (hd : 0 < d) (M : ℝ) :
    ∃ W : Path,
      let v := driftEarly α d M R 0 0 1 0 0 0 W
      Admissible S W ∧ W S = bump ∧ CompactSlab S W ∧ Transport S v W ∧
      (∀ s ∈ Icc 0 S, (∀ x, W s (-x) = W s x) ∧
        0 ∈ Set.range (W s) ∧ 1 ∈ Set.range (W s)) ∧
      ∀ m : ℕ, Spatial S (m+1) W ∧ Spatial S m (rightHandSide v W) := by
  have hv (m : ℕ) : Spatial S m (0 : Velocity) :=
    spatial_iff.mpr (CJets.constant (g := fun _ : Point => (0 : Point)) contDiff_const)
  have hw (m : ℕ) : Spatial S m (0 : Path) :=
    spatial_iff.mpr (CJets.constant (g := fun _ : Point => (0 : ℝ)) contDiff_const)
  have ht : Transport S (affine 0 0 + background α d 1 0 0) 0 := by
    intro s hs x
    simpa using hasDerivWithinAt_const s (Icc 0 S) (0:ℝ)
  obtain ⟨D,hD,hd'⟩ := bump_compact.exists_bound_iteratedFDeriv bump_smooth 1
  let G : ℝ≥0 := ⟨D,hD⟩
  have hG (x : Point) : ‖fderiv ℝ bump x‖ ≤ (G : ℝ) := by
    change ‖fderiv ℝ bump x‖ ≤ D
    simpa only [norm_iteratedFDeriv_one] using hd' 1 le_rfl x
  have hk : slopeBound S 0 0 := by
    intro s _ x
    simp
  have h₁ : ∀ s ∈ Icc 0 S, ∀ x, ‖fderiv ℝ ((0:Path) s) x‖ ≤ ((0:ℝ≥0):ℝ) := by simp
  have h₂ : ∀ s ∈ Icc 0 S, ∀ x, ‖iteratedFDeriv ℝ 2 ((0:Path) s) x‖ ≤ ((0:ℝ≥0):ℝ) := by
    intro s _ x
    change ‖iteratedFDeriv ℝ 2 (fun _ : Point => (0:ℝ)) x‖ ≤ _
    rw [iteratedFDeriv_const_of_ne (by norm_num : (2:ℕ) ≠ 0)]
    simp
  have h₀ : ∀ s ∈ Icc 0 S, ‖(0 : ℝ → ℝ) s‖ ≤ ((0:ℝ≥0):ℝ) := by simp
  have hN : ∀ s ∈ Icc 0 S, ‖(1 : ℝ → ℝ) s‖ ≤ ((1:ℝ≥0):ℝ) := by simp
  have hg (m : ℕ) : ContDiff ℝ (m+1 : ℕ) bump := bump_smooth.of_le (by simp)
  obtain ⟨W,hW,hterm,he,⟨K,hv'⟩,_,hreg,htr,_,_,_,_,hcomp⟩ :=
    early_transport (m := 0) ha hb hS hR hd M continuousOn_const continuousOn_const h₀ h₀
      continuousOn_const hN (hv 1) hk (hv 1) hk (by simp) (by simp) (by simp)
      (hw 2) ht h₁ h₂ (by simp) (by simp) (by simp) (hg 0) hG bump_mem
      bump_even (fun x hx => bump_top x (by linarith)) (fun x hx => bump_left x (by linarith))
  have hB := early_bounds (m := 0) (M := M) ha hb hd hS hR continuousOn_const continuousOn_const
    h₀ h₀ continuousOn_const hN (hv 1) hk (hv 1) hk (hw 2) ht h₁ h₂ (by simp)
    (hg 0) hG bump_mem
  refine ⟨W,hW,hterm,by simpa only [sub_zero] using hcomp,htr,?_,?_⟩
  · intro s hs
    refine ⟨he s hs,?_⟩
    rw [htr.range_eq hreg hv' hs (right_mem_Icc.mpr hS),hterm]
    exact bump_range
  intro m
  have hu := early_upgrade (m := m) ha hb hd hB hW hreg htr hterm continuousOn_const
    continuousOn_const (hv _) (hv _) (hw _) (hg m)
  exact ⟨hu.2.1,hu.2.2.1⟩

end GsqgSingular.EarlyProfile
