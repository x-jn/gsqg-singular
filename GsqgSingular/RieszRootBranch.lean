/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootWindow

@[expose] public section

/-!
# Unique bi-Lipschitz frequency selection in the squared rate

The domain includes the neutral endpoint. Both constants are fixed
before the integer is chosen. Uniqueness holds in the indicated compact
frequency window. No exclusion of a second low-frequency root is used.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Bump density kc)

variable {α ε R a k l T u v t r : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {φ : ℝ → ℝ} {n : ℕ}

def FrequencyBranch (ν : Measure ℝ) [IsProbabilityMeasure ν] (α a R T u v : ℝ)
    (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 T) ∧ StrictAntiOn f (Icc 0 T) ∧
  (∀ t ∈ Icc 0 T, f t ∈ Ioo a R ∧
    ∀ k ∈ Icc a R, AtRate ν (periodicWeak ν α (movingLength n k) k) (√t) ↔ k = f t) ∧
  ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 T, t ≤ r →
    u*(f t-f r) ≤ r-t ∧ r-t ≤ v*(f t-f r)

theorem RateOrder.order (h : RateOrder ν α a R T u v n)
    (hu : 0 < u) (ht : t ∈ Icc 0 T) (hr : r ∈ Icc 0 T)
    (htr : t ≤ r) (hk : k ∈ Icc a R) (hl : l ∈ Icc a R)
    (h₁ : AtRate ν (periodicWeak ν α (movingLength n k) k) (√t))
    (h₂ : AtRate ν (periodicWeak ν α (movingLength n l) l) (√r)) :
    l ≤ k ∧ u*(k-l) ≤ r-t ∧ r-t ≤ v*(k-l) := by
  have he : l ≤ k := by
    by_contra! hkl
    have hi := (h hk hl hkl.le (by rw [sq_sqrt ht.1]; exact ht.2) h₁ h₂).1
    rw [sq_sqrt ht.1,sq_sqrt hr.1] at hi
    exact (mul_pos hu (sub_pos.mpr hkl)).not_ge (hi.trans (sub_nonpos.mpr htr))
  have hi := h hl hk he (by rw [sq_sqrt hr.1]; exact hr.2) h₂ h₁
  rw [sq_sqrt ht.1,sq_sqrt hr.1] at hi
  exact ⟨he,hi⟩

theorem RateOrder.branch (h : RateOrder ν α a R T u v n) (hu : 0 < u)
    (he : ∀ t ∈ Icc 0 T, ∃ k ∈ Ioo a R,
      AtRate ν (periodicWeak ν α (movingLength n k) k) (√t)) :
    ∃ f, FrequencyBranch ν α a R T u v n f := by
  classical
  have hp (t : ℝ) : ∃ k : ℝ, t ∈ Icc 0 T → k ∈ Ioo a R ∧
      AtRate ν (periodicWeak ν α (movingLength n k) k) (√t) := by
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨k,hk⟩ := he t ht
      exact ⟨k,fun _ => hk⟩
    exact ⟨a,fun ht' => False.elim (ht ht')⟩
  choose f hf using hp
  have hc {x : ℝ} (hx : x ∈ Icc 0 T) : f x ∈ Icc a R :=
    ⟨(hf x hx).1.1.le,(hf x hx).1.2.le⟩
  have ho (t : ℝ) (ht : t ∈ Icc 0 T) (r : ℝ) (hr : r ∈ Icc 0 T) (htr : t ≤ r) :=
    h.order hu ht hr htr (hc ht) (hc hr) (hf t ht).2 (hf r hr).2
  have hL (t : ℝ) (ht : t ∈ Icc 0 T) (r : ℝ) (hr : r ∈ Icc 0 T) (htr : t ≤ r) :
      |f t-f r| ≤ u⁻¹*|t-r| := by
    obtain ⟨hle,hi,_⟩ := ho t ht r hr htr
    rw [abs_of_nonneg (sub_nonneg.mpr hle),abs_sub_comm t r,abs_of_nonneg
      (sub_nonneg.mpr htr),le_inv_mul_iff₀ hu]
    exact hi
  refine ⟨f,?_,?_,fun t ht => ⟨(hf t ht).1,fun k hk => ?_⟩,
    fun t ht r hr htr => (ho t ht r hr htr).2⟩
  · suffices LipschitzOnWith (u⁻¹).toNNReal f (Icc 0 T) from this.continuousOn
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro t ht r hr
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.coe_toNNReal _ (inv_pos.mpr hu).le]
    rcases le_total t r with htr|htr
    · exact hL t ht r hr htr
    rw [abs_sub_comm,abs_sub_comm t r]
    exact hL r hr t ht htr
  · intro t ht r hr htr
    obtain ⟨hle,_,hh⟩ := ho t ht r hr htr.le
    apply lt_of_le_of_ne hle
    intro hne
    rw [hne,sub_self,mul_zero] at hh
    exact (sub_pos.mpr htr).not_ge hh
  exact ⟨fun h' => le_antisymm (h.order hu ht ht le_rfl (hc ht) hk (hf t ht).2 h').1
    (h.order hu ht ht le_rfl hk (hc ht) h' (hf t ht).2).1,
    fun h' => by rw [h']; exact (hf t ht).2⟩

theorem FrequencyBranch.at_rate {f : ℝ → ℝ} (h : FrequencyBranch ν α a R T u v n f)
    (ht : t ∈ Icc 0 T) :
    AtRate ν (periodicWeak ν α (movingLength n (f t)) (f t)) (√t) :=
  ((h.2.2.1 t ht).2 _ (Ioo_subset_Icc_self (h.2.2.1 t ht).1)).mpr rfl

theorem frequency_branch (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (ha' : 0 < a) (hb : a < kc (density φ) (α-1) 0) :
    ∃ T u v : ℝ, 0 < T ∧ 0 < u ∧ 0 < v ∧
      ∀ᶠ n : ℕ in atTop, ∃ f, FrequencyBranch (density φ) α a R T u v n f := by
  obtain ⟨T,u,v,hT,hu₀,hv,ho⟩ := uniform_rate_order ha hu s p ha'
  obtain ⟨U,hU,he⟩ := rate_window ha hu s p ha' hb
  refine ⟨min T U,u,v,lt_min hT hU,hu₀,hv,?_⟩
  filter_upwards [ho,he] with n hn hn'
  have h : RateOrder (density φ) α a R (min T U) u v n :=
    fun hk hl hkl hμ => hn hk hl hkl (hμ.trans (min_le_left _ _))
  exact h.branch hu₀ fun t ht => hn' t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩

end GsqgSingular.Riesz
