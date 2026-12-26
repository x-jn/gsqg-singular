/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ClosedUniform

@[expose] public section

/-! # All-time continuity in subcritical Hölder exponents -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.ClosedTrace

open Set Metric Filter MeasureTheory
open StripLimit (closeScalar gradient)
open scoped Topology ENNReal ContDiff
variable {T S t α β γ M : ℝ} {f z : Field} {θ : Path} {u v : Velocity}
  {A B : ℝ → ℝ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

/-- Uniform bounds and continuity in the norm on the whole plane. -/
def Holder (T γ : ℝ) (F : Velocity) : Prop :=
  ContinuousSlices T F ∧
  (∃ C > 0, ∀ t ∈ Icc 0 T, ∀ x y, dist (F t x) (F t y) ≤ C * dist x y ^ γ) ∧
  ∀ s ∈ Icc 0 T, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[Icc 0 T] s, ∀ x y,
    dist (F t x - F s x) (F t y - F s y) ≤ δ * dist x y ^ γ

theorem interpolate (hs : ContinuousSlices T u)
    (hb : ∀ β ∈ Ioo 0 α, ∃ C > 0, ∀ t ∈ Icc 0 T, ∀ x y,
      dist (u t x) (u t y) ≤ C * dist x y ^ β)
    (hg : γ ∈ Ioo 0 α) : Holder T γ u := by
  refine ⟨hs,hb _ hg,fun t ht => ?_⟩
  obtain ⟨β,h,h'⟩ := exists_between hg.2
  obtain ⟨C,_,hC⟩ := hb β ⟨hg.1.trans h,h'⟩
  have : (𝓝[Icc 0 T] t).NeBot := nhdsWithin_neBot_of_mem ht
  exact SmoothTrace.seminorm_limit_filter (C := C) (hs t ht)
    (eventually_mem_nhdsWithin.mono hC) hg.1.le h


theorem close_slices {E : Type*} [NormedAddCommGroup E] {F : ℝ → Point → E}
    (h : ∀ s : ℝ, 0 < s → s < T → ContinuousSlices s F)
    (hc : TendstoUniformly F (F T) (𝓝[<] T)) : ContinuousSlices T F := by
  intro t ht
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  rcases ht.2.eq_or_lt with hT | hT
  · subst t
    obtain ⟨a,ha,hh⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
      (Metric.tendstoUniformly_iff.mp hc ε he)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)] with s hs hs'
    rcases hs.2.eq_or_lt with hst | hst
    · subst s
      intro x
      rw [dist_self]
      exact he
    exact hh ⟨le_of_lt hs',hst⟩
  obtain ⟨b,htb,hb⟩ := exists_between hT
  have hmem : Icc 0 b ∈ 𝓝[Icc 0 T] t := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htb)] with s hs hs'
    exact ⟨hs.1,le_of_lt hs'⟩
  exact (Metric.tendstoUniformly_iff.mp
    (h b (ht.1.trans_lt htb) hb t ⟨ht.1,htb.le⟩) ε he).filter_mono
      (nhdsWithin_le_of_mem hmem)


theorem bound_up_to_end (hT : 0 < T) (hg : γ ∈ Ioo (0:ℝ) 1)
    (hd : ∀ s : ℝ, 0 < s → s < T →
      ContDiffOn ℝ ∞ u.uncurry (Icc 0 s ×ˢ (univ : Set Point)))
    (hp : ∀ t ∈ Ico 0 T, Periodic (u t))
    (hm : ∀ x y, dist (u T x) (u T y) ≤ M * dist x y ^ γ)
    (hs : SmoothTrace.SeminormLimit T γ u (u T)) :
    ∃ C > 0, ∀ t ∈ Icc 0 T, ∀ x y, dist (u t x) (u t y) ≤ C * dist x y ^ γ := by
  obtain ⟨a,ha,h⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp (hs 1 zero_lt_one)
  obtain ⟨s,hs₀,hsT⟩ := exists_between (max_lt hT ha)
  obtain ⟨C,hC,hC'⟩ := regular_holder (hd s (lt_of_le_of_lt (le_max_left _ _) hs₀) hsT)
    (fun t ht => hp t ⟨ht.1,ht.2.trans_lt hsT⟩) hg.1 hg.2.le
  refine ⟨max C (1+M),hC.trans_le (le_max_left _ _),?_⟩
  intro t ht x y
  have hpos := Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) γ
  rcases le_total t s with ht' | ht'
  · exact (hC' t ⟨ht.1,ht'⟩ x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)

  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos)
  rcases ht.2.eq_or_lt with rfl | hlt
  · exact (hm x y).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hpos)
  have h' : dist (u t x - u T x) (u t y - u T y) ≤ 1 * dist x y ^ γ :=
    h ⟨(le_max_right _ _).trans (hs₀.le.trans ht'),hlt⟩ x y
  rw [add_mul]
  have hsum := dist_add_add_le (u t x - u T x) (u T x) (u t y - u T y) (u T y)
  simpa only [sub_add_cancel] using hsum.trans (add_le_add h' (hm x y))

end GsqgSingular.ClosedTrace
