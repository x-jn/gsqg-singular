/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileBounds
public import GsqgSingular.MovingProfileContinuous
public import GsqgSingular.LaterStretch

@[expose] public section

/-!
# The common clock window

The estimates are statements about the same physical times. The
inverse used by LaterStretch starts at zero, even when the clock
estimates have only been made on the late subinterval.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open MovingFrame OldField StripTimes PacketBudget TimeChange LaterStretch

variable {α a T S f Q l L D E t τ c₀ lo hi : ℝ} {v lam B : ℝ → ℝ}
  {W : ℝ → Field}

theorem clock_band (h : Change 0 T v) (ha : a ∈ Icc 0 T)
    (hs : clock T v a ≤ -S) :
    Icc (-S) 0 ⊆ span 0 T v := by
  have hm := h.strict.monotoneOn (left_mem_Icc.mpr h.start) ha ha.1
  exact Icc_subset_Icc_left (hm.trans hs)

theorem physical_late (h : Change 0 T v) (ha : a ∈ Icc 0 T)
    (hs : clock T v a ≤ -S) (ht : t ∈ Icc 0 T) (hr : clock T v t ∈ Icc (-S) 0) :
    t ∈ Icc a T := by
  refine ⟨le_of_not_gt fun hta => ?_,ht.2⟩
  exact (h.strict ht ha hta).not_ge (hs.trans hr.1)

theorem late_times (h : Change 0 T v) (ha : a ∈ Icc 0 T)
    (hs : clock T v a ≤ -S) {s : ℝ} (hr : s ∈ Icc (-S) 0) :
    physical 0 T v s ∈ Icc a T ∧ clock T v (physical 0 T v s) = s := by
  have hm := clock_band h ha hs hr
  have he := h.right hm
  exact ⟨physical_late h ha hs (h.back hm) (by rwa [he]),he⟩

theorem terminal_frequency (h : Change a T v) (hs : 0 ≤ S) (hl : 0 < lo)
    (hf : f ∈ Icc lo hi) (hq : Q^(-(1/2):ℝ) ≤ lo)
    (he : Evolution (clock T v a) Q S f E (lam ∘ physical a T v) B)
    (ht : t ∈ Icc a T) (hr : clock T v t ∈ Icc (-S) 0) :
    lam t ∈ Icc (lo/2) (2*hi) := by
  have hm : clock T v t ∈ span a T v :=
    ⟨by linarith only [hr.1,hs,he.start],hr.2⟩
  have h₁ := he.monotone.1 hm h.zero_mem hr.2
  rw [he.final,Function.comp_apply,h.left ht] at h₁
  have h₂ := he.terminal (clock T v t) ⟨by linarith only [hr.1,hs],hr.2⟩
  rw [Function.comp_apply,h.left ht] at h₂
  have h₃ := (he.pos _ hm).2
  exact ⟨by linarith only [hf.1,h₁,hl],by
    linarith only [h₂,h₃,hq,hf.1,hf.2,le_abs_self (lam t-f)]⟩

theorem terminal_size (h₀ : 0 < c₀) (hτ : 0 ≤ τ) (hl : 0 < lo) (hi : ℝ) :
    ∀ᶠ l : ℝ in atTop, (q l)^(-(1/2):ℝ) ≤ lo ∧
      ∀ f ∈ Icc lo hi, 2*τ*(nextScale l)^40 ≤ FirstScale.duration c₀ f (nextScale l) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_q
  filter_upwards [h.eventually (ge_mem_nhds hl),
    tendsto_next.eventually_ge_atTop (2*τ*hi/c₀),
    tendsto_next.eventually_gt_atTop 0] with l hq hL hp
  refine ⟨hq,?_⟩
  intro f hf
  have hf' := hl.trans_le hf.1
  have hh : 2*τ*f ≤ c₀*nextScale l := by
    linarith only [(div_le_iff₀ h₀).mp hL,mul_le_mul_of_nonneg_left hf.2 (mul_nonneg zero_le_two hτ)]
  rw [FirstScale.duration,FirstScale.growth,div_div_eq_mul_div,le_div_iff₀ hf']
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ nextScale l^40 by positivity)]

def terminalVariation (α l D a T τ : ℝ) (v : ℝ → ℝ) (W : ℝ → Field) : Prop :=
  ∀ t ∈ Icc a T, ∀ w ∈ Icc a T,
    clock T v t ∈ lateRange τ (nextScale l) → clock T v w ∈ lateRange τ (nextScale l) →
    ∀ z, ‖z‖ ≤ radius α 20 l →
    |W t z - W w z| ≤ D*start l*|clock T v t-clock T v w| * (1+|z.1|)

theorem matrix_regular (ha : 1 < α) (hu : α < 2) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a T l τ G : ℝ} {v : ℝ → ℝ} {W : ℝ → Field},
      0 < l → small ≤ radius α 20 l → C ≤ G → Change 0 T v → a ∈ Icc 0 T →
      clock T v a ≤ -(2*τ*(nextScale l)^40) →
      (∀ t ∈ Icc 0 T, Uniform 1 (W t)) → (∀ t ∈ Icc 0 T, Core (W t)) →
      terminalVariation α l D a T τ v W →
      FirstStretch.Regular
        (fun s => center α (radius α 20 l) (W (physical 0 T v s)))
        (lateRange τ (nextScale l)) (G*((nextScale l)⁻¹)^78) := by
  obtain ⟨K,hK,h⟩ := center_weighted ha hu
  refine ⟨1+K*D,by positivity,?_⟩
  intro a T l τ G v W hl hd hG H ha' hs hw hc he
  have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have hg : K*D ≤ G := (le_add_of_nonneg_left zero_le_one).trans hG
  have hg' := (mul_nonneg hK.le hD).trans hg
  have h₀ : start l = ((nextScale l)⁻¹)^78 := by
    simpa only [Nat.cast_ofNat,start] using inv_power hL 78
  refine FirstStretch.Regular.of_bound (by positivity) ?_
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := late_times H ha' hs hx
  obtain ⟨h₃,h₄⟩ := late_times H ha' hs hy
  have he' := he _ h₁ _ h₃ (by rwa [h₂]) (by rwa [h₄])
  rw [h₂,h₄,h₀] at he'
  have hh : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha'.1
  refine (h hd (hw _ (hh h₁)) (hw _ (hh h₃)) (hc _ (hh h₁)) (hc _ (hh h₃))
    (by positivity : 0 ≤ D*((nextScale l)⁻¹)^78*|x-y|) he').trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (by positivity))
    (abs_nonneg _)

theorem matrix_continuousOn (ha : 1 < α) (hu : α < 2) {d : ℝ} (hd : small ≤ d)
    (hw : ∀ t ∈ Icc 0 T, Uniform 1 (W t)) (hc : ∀ t ∈ Icc 0 T, Core (W t))
    (hW : Continuous fun z : Icc (0:ℝ) T × Point => W z.1.val z.2) :
    ContinuousOn (fun t => center α d (W t)) (Icc 0 T) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (center_continuous (W := fun t : Icc (0:ℝ) T => W t) ha hu hd
      (fun t => hw _ t.property) (fun t => hc _ t.property) hW)

end GsqgSingular.MovingProfile
end
