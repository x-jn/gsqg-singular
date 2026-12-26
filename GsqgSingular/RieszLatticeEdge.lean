/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszLatticeBracket
public import GsqgSingular.RieszInterior

@[expose] public section

/-!
# The exact interval of growing integer graph modes

The selected edge is a separator of the integer grid. Its distance from
the line cutoff is at most C δ^(1+α). No assertion on the leading
coefficient of a continuous periodic edge is made here.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Bump Scales Profile density d kc m)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {α R ε b δ L w : ℝ} {φ : ℝ → ℝ}

theorem lattice_bracket (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let b := kc (density φ) (α-1) 0
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π →
      ∀ n : ℕ, 0 < n → Bracket (density φ) α L (δ*n) b (C*δ^(α+1)) := by
  intro b
  have hb : 0 < b := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  have hb' : b < R := Band.kc_lt s p.profile le_rfl
  obtain ⟨C,hC,h₀⟩ := near_lattice ha hu s p (half_pos hb)
  obtain ⟨_,_,_,_,h₁⟩ := interior_rates ha hu s p (half_pos hb) (half_lt_self hb)
  have ht := (imageCost_limit ha).const_mul 2
  rw [mul_zero] at ht
  have hd := Band.d_pos s.exponent
  refine ⟨C,hC,?_⟩
  filter_upwards [h₀,h₁,ht.eventually (gt_mem_nhds hd),eventually_gt_atTop (10*π)]
    with L he hi hc hL
  intro δ hδ hper n hn
  have hw : 0 < C*δ^(α+1) := by positivity
  rcases le_total (δ*n) (b/2) with hl|hl
  · have hlow := hi δ hδ hper (n:ℤ)
    rw [Int.cast_natCast] at hlow
    have hs := (hlow ⟨by positivity,hl⟩).1
    exact ⟨fun _ => simple_growing hs,fun _ => ⟨by linarith only [hw,hb,hl],hs⟩⟩
  rcases le_total (δ*n) R with hr|hr
  · exact he δ hδ hper n ⟨hl,hr⟩
  have hhigh := periodic_high (n:=(n:ℤ)) ha hu s p hL hδ hper (le_of_lt hc)
    (by rw [Int.cast_natCast]; exact hr)
  rw [Int.cast_natCast] at hhigh
  exact ⟨fun h => False.elim (by linarith only [hw,hr,hb',h]),fun hg => (hhigh.stable hd hg).elim⟩

theorem lattice_separate (hδ : 0 < δ) (hw : 0 ≤ w) (hsmall : 2*w ≤ δ)
    (hb : w < b)
    (h : ∀ n : ℕ, 0 < n → Bracket ν α L (δ*n) b w) :
    ∃ c > 0, |c-b| ≤ w ∧ ∀ n : ℕ, 0 < n →
      let P := periodicWeak ν α L (δ*n)
      (Growing ν P ↔ δ*n < c) ∧ (Growing ν P → SimpleGrowth ν P) := by
  by_cases hj : ∃ n : ℕ, 0 < n ∧ b-w ≤ δ*n ∧ Growing ν (periodicWeak ν α L (δ*n))
  · obtain ⟨n,hn,hl,hg⟩ := hj
    have hr := ((h n hn).2 hg).1
    refine ⟨b+w,by linarith,by rw [add_sub_cancel_left,abs_of_nonneg hw],?_⟩
    intro j hpos
    have ht := h j hpos
    refine ⟨⟨fun hg => (ht.2 hg).1,?_⟩,fun hg => (ht.2 hg).2⟩
    intro hk
    rcases lt_trichotomy j n with hlt|rfl|hgt
    · have hs := mul_le_mul_of_nonneg_left
        (show (j:ℝ)+1 ≤ n by exact_mod_cast hlt) hδ.le
      exact ht.1 (by linarith only [hs,hr,hsmall])
    · exact hg
    have hs := mul_le_mul_of_nonneg_left
      (show (n:ℝ)+1 ≤ j by exact_mod_cast hgt) hδ.le
    linarith only [hs,hk,hl,hsmall]
  refine ⟨b-w,sub_pos.mpr hb,by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hw],?_⟩
  intro n hn
  have ht := h n hn
  refine ⟨⟨?_,ht.1⟩,fun hg => (ht.2 hg).2⟩
  exact fun hg => lt_of_not_ge (fun hh => hj ⟨n,hn,hh,hg⟩)

theorem lattice_cutoff (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let b := kc (density φ) (α-1) 0
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π →
      ∃ c > 0, |c-b| ≤ C*δ^(α+1) ∧ ∀ n : ℕ, 0 < n →
        let P := periodicWeak (density φ) α L (δ*n)
        (Growing (density φ) P ↔ δ*n < c) ∧ (Growing (density φ) P → SimpleGrowth (density φ) P) := by
  intro b
  have hb : 0 < b := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  obtain ⟨C,hC,h⟩ := lattice_bracket ha hu s p
  have ht : Tendsto (fun L : ℝ => 2*π/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h₁ := (ht.rpow_const (p:=α+1) (Or.inr (by linarith))).const_mul C
  have h₂ := (ht.rpow_const (p:=α) (Or.inr (by linarith))).const_mul (2*C)
  rw [zero_rpow (by linarith : α+1 ≠ 0),mul_zero] at h₁
  rw [zero_rpow (by linarith : α ≠ 0),mul_zero] at h₂
  refine ⟨C,hC,?_⟩
  filter_upwards [h,h₁.eventually (gt_mem_nhds hb),h₂.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℝ)] with L h' hw hs hL
  intro δ hδ hper
  have he : δ = 2*π/L := (eq_div_iff hL.ne').mpr hper
  change C*(2*π/L)^(α+1) < b at hw
  change 2*C*(2*π/L)^α < 1 at hs
  rw [← he] at hw hs
  apply lattice_separate hδ (by positivity) _ hw (h' δ hδ hper)
  rw [rpow_add hδ,rpow_one,← mul_assoc,← mul_assoc]
  exact mul_le_of_le_one_left hδ.le hs.le

end GsqgSingular.Riesz
