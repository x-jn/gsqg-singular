/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldSplice
public import GsqgSingular.WaveClockEquation

@[expose] public section

/-!
# Physical bounds for the joined profile

The energy estimate is imposed only before the clock change. From the
joining time up to the terminal window, the graph bound gives the scalar
error directly. The horizontal derivative is weighted by the instantaneous
frequency, so no final-frequency approximation enters the spatial norm.
-/

noncomputable section
open Set Filter Real
namespace GsqgSingular.OldField
open GraphLevel TimeChange PacketBudget StripTimes
open FirstProfile (column_small supported)

variable {α e a T l c f B D J δ S K : ℝ} {W₀ : Path}
  {v φ lam : ℝ → ℝ} {Z : Event → ℝ} {I : Set ℝ}

theorem branch_smooth (h : Admissible e I (signedDensity φ) Z)
    (hi : UniqueDiffOn ℝ I) {s : ℝ} (hs : s ∈ I)
    (hB : 0 ≤ B) (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hJ : ∃ M, 0 ≤ M ∧ HorizontalBound I e Z s M ∧ |lam s| * M ≤ J) :
    ContDiff ℝ 1 (slice (GraphLevel.W (signedDensity φ) lam Z) s) ∧
      ∀ z : Point, ‖fderiv ℝ (slice (GraphLevel.W (signedDensity φ) lam Z) s) z‖ ≤
        (1+J)*(2*B) := by
  rw [freeze_slice]
  obtain ⟨M,hM,hm,hj⟩ := hJ
  refine ⟨slice_smooth (h.W_C1 hi contDiffOn_const) hs,fun z => ?_⟩
  refine (h.gradient_bound (lam := fun _ => lam s) hi contDiffOn_const hs hB
    (fun y _ => hb y) hM hm z).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hj) (by positivity)

theorem precursor_wave (hc : 0 < c) :
    ∀ᶠ l : ℝ in atTop, ∀ f : ℝ, 0 < f → ∀ s ≤ -FirstScale.duration c f (nextScale l),
      Stretch.wave (nextScale l)⁻¹ f s ≤ epsilon l^2 := by
  filter_upwards [eventually_gt_atTop 0,edge_bounds hc (by linarith : c < (4*c)/2)]
    with l hl h f hf s hs
  have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have he : epsilon l ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hL.le _))
  refine (Stretch.wave_mono (inv_pos.mpr hL) hf hs).trans ?_
  have h₁ : edge c l ≤ epsilon l^2 :=
    h.2.2.2.2.1.trans (pow_le_pow_of_le_one (epsilon_pos l).le he (by decide))
  unfold edge start at h₁
  rw [← last_amplitude hL hf,show (-78:ℝ) = -((78:ℕ):ℝ) by norm_num,negative_nat hL.le,
    FirstScale.growth,div_eq_mul_inv,← inv_pow] at h₁
  exact h₁

theorem before_window (hp : Band.Bump e φ) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hb : ∀ y, |signedDensity φ y| ≤ B)
    (h : Admissible e I (signedDensity φ) Z)
    {s r : ℝ} (hs : s ∈ I) (hr : r ≤ δ^2)
    (z : Point) (hz : ∀ y ∈ bands e, |Z ((s,lam s*z.1),y)| ≤ D*(δ^2+r)) :
    |slice (GraphLevel.W (signedDensity φ) lam Z) s z-strip φ z| ≤ 4*B*D*δ^2 := by
  rw [graph_eq,strip,← zero_column hp h.narrow]
  refine (column_small (u := fun y => Z ((s,lam s*z.1),y)) h.integrable hB
    (by positivity : 0 ≤ D*(δ^2+δ^2)) hb ?_
    (h.integrable_levels hs (lam s*z.1) z.2)).trans_eq (by ring)
  exact fun y hy => (hz _ (supported h hy)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) hD)

/-- The two branches have matching values at the joining time, with no
condition on a time derivative there. The result gives the spatial and
scalar inputs to the moving row comparison. -/
theorem physical_bounds (hp : Band.Bump e φ) (hB : 0 ≤ B)
    (hb : ∀ y, |signedDensity φ y| ≤ B) (hD : 0 ≤ D) (hc : 0 < c) (E M : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {a T f J : ℝ} {v lam : ℝ → ℝ} {W₀ : Path} {Z : Event → ℝ},
      let I := span a T v
      let p := signedDensity φ
      let s := clock T v
      let k := lam ∘ physical a T v
      let τ := FirstScale.duration c f (nextScale l)
      let r := fun t => Stretch.wave (nextScale l)⁻¹ f (s t)
      let W := splice a W₀ p k Z s
      0 < f → 0 ≤ a → a < T → Change a T v → ContinuousOn v (Icc a T) →
      ContinuousOn k I → EarlyProfile.Admissible a W₀ →
      Admissible e I p Z → W₀ a = branch p k Z s a →
      (∀ t ∈ Icc 0 a, EarlyProfile.Margins (W₀ t) ∧ ContDiff ℝ 1 (W₀ t) ∧
        (∀ z, ‖fderiv ℝ (W₀ t) z‖ ≤ M) ∧
        ∀ z : Point, |z.1| ≤ radius α 20 l → |W₀ t z-strip φ z| ≤ E*epsilon l^2) →
      (∀ t ∈ Icc a T, ∃ N, 0 ≤ N ∧ HorizontalBound I e Z (s t) N ∧ |k (s t)| * N ≤ J) →
      (∀ t ∈ Icc a T, s t ≤ -τ → ∀ X : ℝ, |X| ≤ radius α 20 l →
        ∀ y ∈ bands e, |Z ((s t,k (s t)*X),y)| ≤ D*(epsilon l^2+r t)) →
      EarlyProfile.Admissible T W ∧
      Admissible e (Icc a T) p (physicalGraph T v Z) ∧
      EqOn W (slice (GraphLevel.W p lam (physicalGraph T v Z))) (Icc a T) ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 1 (W t)) ∧
      (∀ t ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (W t) z‖ ≤ max M ((1+J)*(2*B))) ∧
      (∀ t ∈ Icc 0 T, ∀ z : Point, |z.2| ≤ 3/4 → W t z = 1) ∧
      (∀ t ∈ Icc 0 T, s t ≤ -τ → ∀ z : Point, |z.1| ≤ radius α 20 l →
        |W t z-strip φ z| ≤ max E (4*B*D)*epsilon l^2) := by
  filter_upwards [precursor_wave hc] with l h
  intro a T f J v lam W₀ Z I p s k τ r W hf ha hat hv hv' hk h₀ hZ ht he hj hz
  have hi : UniqueDiffOn ℝ I := by
    have hu := hv.strict (left_mem_Icc.mpr hat.le) (right_mem_Icc.mpr hat.le) hat
    rw [clock_final] at hu
    exact uniqueDiffOn_Icc hu
  have hs : ContinuousOn s (Icc a T) :=
    fun t hmem => (hv.derivative t hmem).continuousWithinAt
  have hW := splice_admissible hp ha h₀ hZ hi hk hs hv.forward ht
  have hP : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (W t) ∧
      (∀ z, ‖fderiv ℝ (W t) z‖ ≤ max M ((1+J)*(2*B))) ∧
      (∀ z : Point, |z.2| ≤ 3/4 → W t z = 1) ∧
      (s t ≤ -τ → ∀ z : Point, |z.1| ≤ radius α 20 l →
        |W t z-strip φ z| ≤ max E (4*B*D)*epsilon l^2) := by
    intro t hmem
    unfold W
    rcases le_total t a with he'|he'
    · rw [splice_left _ _ _ _ he']
      obtain ⟨hm,hc',hd,hb'⟩ := he _ ⟨hmem.1,he'⟩
      exact ⟨hc',fun z => (hd z).trans (le_max_left _ _),
        fun z hz' => hm.1 z (by linarith),fun _ z hx =>
        (hb' z hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
    have ht' : t ∈ Icc a T := ⟨he',hmem.2⟩
    rw [splice_right ht he']
    obtain ⟨hc',hd⟩ := branch_smooth hZ hi (hv.forward ht') hB hb (hj _ ht')
    have hn := normalized hp hZ.narrow
    refine ⟨hc',fun z => (hd z).trans (le_max_right _ _),fun z hz' =>
      (hZ.W_bounds (lam := k) (hv.forward ht') z.1 z.2 hn.upper hn.mass).2.1 hz',?_⟩
    intro ht'' z hx
    exact (before_window hp hD hB hb hZ (hv.forward ht') (h _ hf _ ht'') z
      (hz _ ht' ht'' _ hx)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  refine ⟨hW,hv.admissible_graph hat hv' hZ,?_,fun t h => (hP t h).1,
    fun t h => (hP t h).2.1,fun t h => (hP t h).2.2.1,fun t h => (hP t h).2.2.2⟩
  intro t ht'
  exact (splice_right ht ht'.1).trans (hv.slice_levels ht' p lam Z).symm

end GsqgSingular.OldField
end
