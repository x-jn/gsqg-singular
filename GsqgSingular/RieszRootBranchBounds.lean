/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootBranch

@[expose] public section

/-!
# The branch at zero squared rate is the actual moving neutral threshold
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump density d floorK)

variable {α ε R a k T U u v : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {φ : ℝ → ℝ} {n : ℕ} {f : ℝ → ℝ}

theorem FrequencyBranch.restrict (h : FrequencyBranch ν α a R T u v n f) (hU : U ≤ T) :
    FrequencyBranch ν α a R U u v n f := by
  have hi : Icc 0 U ⊆ Icc 0 T := Icc_subset_Icc_right hU
  exact ⟨h.1.mono hi,h.2.1.mono hi,fun t ht => h.2.2.1 t (hi ht),
    fun t ht r hr => h.2.2.2 t (hi ht) r (hi hr)⟩

theorem closed_bound {g h : ℝ → ℝ} (hT : 0 < T)
    (hg : ContinuousOn g (Icc 0 T)) (hh : ContinuousOn h (Icc 0 T))
    (hi : ∀ t ∈ Ioc 0 T, g t ≤ h t) : ∀ t ∈ Icc 0 T, g t ≤ h t := by
  intro t ht
  rcases ht.1.eq_or_lt with he|he
  · subst t
    have hmem : Ioc 0 T ∈ 𝓝[>] (0:ℝ) :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hT))
    have hw : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 T] 0 :=
      nhdsWithin_le_of_mem (mem_of_superset hmem Ioc_subset_Icc_self)
    exact le_of_tendsto_of_tendsto ((hg 0 ht).tendsto.mono_left hw)
      ((hh 0 ht).tendsto.mono_left hw) (eventually_mem_set.mpr hmem |>.mono hi)
  exact hi t ⟨he,ht.2⟩

theorem moving_neutral (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)] (ha' : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ Icc a R,
      AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) 0 →
      fixedBottom (density φ) α (movingLength n k) k = 0 := by
  have hp := (fixedCost_limit ha).const_mul 2
  have hK := (movingPrice_limit ha R).const_mul 2
  rw [mul_zero] at hp hK
  have hi := on_moving_period s.Rpos ((fixed_images ha hu ha' s.Rpos).and
    (hp.eventually (gt_mem_nhds (half_pos (Band.d_pos s.exponent)))))
  filter_upwards [hi,hK.eventually (gt_mem_nhds (half_pos (Band.floorK_pos s ha'))),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (5*R))]
    with n hl hsmall hn
  intro k hk hr
  have h₀ := ha'.trans_le hk.1
  obtain ⟨H,hf⟩ := hl k ⟨h₀,hk.2⟩
  obtain ⟨M⟩ := movingBlock_exists ha hu s p ha' hn (le_of_lt hsmall) hk
  have hL := (movingLength_facts h₀ (by linarith [hk.2] : 5*k < n)).2.2.2.1
  have hh := H.root_bottom ha hu s p hL ha' hk M hf.le hr
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,neg_zero] at hh
  exact le_antisymm hh.2 hh.1

end GsqgSingular.Riesz
