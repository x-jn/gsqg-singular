/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedCompare
public import GsqgSingular.StripLimitZPhysical

@[expose] public section

/-!
# Vorticity windows from the recovered matrix sequence alone

Positivity of the leading projection of each wave replaces an area
estimate on each passive scalar. The passage to the limit uses one
matrix at a time. No infinite sum represents the limit field.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Shear

open MovingFrame Scales FrameChain LayerScale

variable {α b c C D a τ s t B : ℝ} {n i j : ℕ}
  {y : ℕ → Stage b} {Y : ℕ → ℕ → Stage b} {N : ℕ → ℕ} {M : ℝ → Mat}

theorem Increments.total_norm (h : Increments b α a D n y t) (hb : 8 ≤ b) :
    ‖(y n).M t‖ ≤ ‖(y 0).M t‖ + 1 +
      4*D*(∑ i ∈ Finset.range n, |(y i).speed α i t|) := by
  have h₁ (j) (hj : j ≤ n) :
      ‖(y j).M t‖ + tiny b j ≤ ‖(y 0).M t‖ + tiny b 0 +
        4*D*(∑ i ∈ Finset.range j, |(y i).speed α i t|) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₂ := (h j hj).2.2.1
      have h₃ := norm_le_norm_sub_add ((y (j+1)).M t) ((y j).M t)
      rw [Finset.sum_range_succ,abs_of_nonneg (h j hj).1]
      linarith only [h₂,h₃,tiny_half hb j,ih (Nat.le_of_succ_le hj)]
  linarith only [h₁ _ le_rfl,tiny_nonneg b n,tiny_le (by linarith : 0 < b) 0]

def factor (α a C : ℝ) := a * Real.exp (-C)^α/2

theorem factor_pos (α : ℝ) (ha : 0 < a) (C : ℝ) : 0 < factor α a C := by
  unfold factor
  positivity

def upper (b α c C D τ : ℝ) := 2*(C+1 + 4*D*((2:ℝ)^α*
  (2 + ∑' i, H b (i+1)*Real.exp (-(α*c*τ)*L b i))))

theorem upper_pos (α : ℝ) (hC : 0 < C) (hD : 0 < D) : 0 < upper b α c C D τ := by
  have h : 0 ≤ ∑' i, H b (i+1)*Real.exp (-(α*c*τ)*L b i) :=
    tsum_nonneg fun i => (mul_pos (H_pos b _) (Real.exp_pos _)).le
  unfold upper
  positivity

theorem Increments.off (h : Increments b α a D n y (T b-s))
    (hb : 40 ≤ b) (hα : 0 < α) (hc : 0 < c) (hC : 0 < C) (hτ : 0 < τ) (hD : 0 < D)
    (hg : Growth b c B n (lengths y)) (hm : ∀ i ≤ n, (y i).admissible c C τ i)
    (ht : s ∈ Icc 0 (T b)) (hi : τ*window b 40 i ≤ s) :
    ‖(y n).M (T b-s)‖ ≤ upper b α c C D τ * H b i ∧
    curl ((y n).M (T b-s)) ≤ upper b α c C D τ * H b i := by
  have hs : T b-s ∈ Icc 0 (T b) := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have h₀ : ‖(y 0).M (T b-s)‖ ≤ C := by simpa using (hm 0 (Nat.zero_le _)).size _ hs
  have h₁ := h.total_norm (by linarith)
  have h₂ := (le_abs_self _).trans (curl_le ((y n).M (T b-s)))
  have hu (j : ℕ) (hj : j ∈ Finset.range n) :
      |(y j).speed α j (T b-s)| ≤ (2:ℝ)^α * H b (j+1) := by
    have hj' := Finset.mem_range.mp hj
    rw [abs_of_nonneg (h j hj').1]
    exact StripLimit.rate_upper (g := fun _ => lengths y) hα hg hj'.le hs
  have hv (j : ℕ) (hj : j ∈ Finset.range n) (hw : τ * window b 40 j ≤ s) :
      |(y j).speed α j (T b-s)| ≤ (2:ℝ)^α * (H b (j+1) * Real.exp (-(α*c*τ) * L b j)) := by
    have hj' := Finset.mem_range.mp hj
    rw [abs_of_nonneg (h j hj').1]
    exact StripLimit.rate_off hα hτ hg (StripLimit.endStretch_of_stages hm) hj'.le ht hw
  have h₃ := finite_window_sum (f := fun j => (y j).speed α j (T b-s)) hb
    (show 0 < α*c*τ by positivity) hτ.le (show 0 ≤ (2:ℝ)^α by positivity)
    hi (Finset.range n) hu hv
  have hpos := norm_nonneg ((y n).M (T b-s))
  unfold upper
  constructor <;> linarith only [h₀,h₁,h₂,hpos,mul_le_mul_of_nonneg_left h₃ hD.le,
    le_mul_of_one_le_right (show 0 ≤ C+1 by positivity) (one_le_H b i)]

theorem Increments.on (h : Increments b α a D n y (T b-s))
    (hb : 8 ≤ b) (hα : 0 < α) (ha : 0 < a) (hC : 0 < C)
    (hg : Growth b c B n (lengths y)) (hm : ∀ i ≤ n, (y i).admissible c C τ i)
    (ht : s ∈ Icc 0 (T b)) (hi : i < n) (hw : window b 39 i ≤ τ*window b 40 i)
    (hB : 2*C+2 ≤ factor α a C * H b (i+1)) (hs : s ≤ window b 39 i) :
    factor α a C * H b (i+1) ≤ curl ((y n).M (T b-s)) := by
  have ht' : T b-s ∈ Icc 0 (T b) := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have h₀ : ‖(y 0).M (T b-s)‖ ≤ C := by simpa using (hm 0 (Nat.zero_le _)).size _ ht'
  have h₁ : Real.exp (-C)^α * H b (i+1) ≤ (y i).speed α i (T b-s) :=
    StripLimit.rate_on hα hC hg (StripLimit.endStretch_of_stages hm) hi.le ht hw hs
  have h₂ := h.curl_lower hb ha hi h₀
  unfold factor at hB ⊢
  linarith only [hB,h₂,mul_le_mul_of_nonneg_left h₁ ha.le]

theorem order_of_limit {Z : ℝ → ℝ} (hb : 40 ≤ b)
    (hα : 0 < α) (hc : 0 < c) (hC : 0 < C) (hτ : 0 < τ)
    (ha : 0 < a) (hD : 0 < D) (hN : Tendsto N atTop atTop)
    (hg : ∀ n, Growth b c B (N n) (lengths (Y n)))
    (hm : ∀ n, ∀ i ≤ N n, (Y n i).admissible c C τ i)
    (hi : ∀ n, ∀ t ∈ Icc 0 (T b), Increments b α a D (N n) (Y n) t)
    (hz : ∀ s ∈ Ioc 0 (T b), Tendsto (fun n => curl ((Y n (N n)).M (T b-s))) atTop (𝓝 (Z s))) :
    Tendsto (fun s => s * Z s) (𝓝[>] (0:ℝ)) atTop ∧
      liminf (orderRatio Z) (𝓝[>] (0:ℝ)) = 1 ∧ limsup (orderRatio Z) (𝓝[>] (0:ℝ)) = 25/16 := by
  have hb₀ : 0 < b := by linarith
  have hk := factor_pos α ha C
  obtain ⟨m,hm'⟩ := StripLimit.large_enough hb₀ hτ
  obtain ⟨l,hl⟩ := eventually_atTop.mp (((tendsto_H hb₀).const_mul_atTop hk).eventually_ge_atTop
    (2*C+2))
  apply order_from_windows (N := max m l) hb₀ hτ (upper_pos (b := b) (c := c) (τ := τ) α hC hD) hk
  · filter_upwards [Ioo_mem_nhdsGT (T_pos b)] with s hs i hidx hw
    have hs' : s ∈ Icc 0 (T b) := ⟨hs.1.le,hs.2.le⟩
    have ht : T b-s ∈ Icc 0 (T b) := ⟨sub_nonneg.mpr hs'.2,sub_le_self _ hs'.1⟩
    refine ge_of_tendsto (hz s ⟨hs.1,hs.2.le⟩) ?_
    filter_upwards [hN.eventually_ge_atTop (i+1)] with n hn
    exact (hi n _ ht).on (by linarith) hα ha hC (hg n) (hm n) hs' hn
      (hm' _ ((le_max_left _ _).trans hidx))
      (hl _ (((le_max_right _ _).trans hidx).trans (Nat.le_succ _))) hw
  · filter_upwards [Ioo_mem_nhdsGT (T_pos b)] with s hs i _ hw
    have hs' : s ∈ Icc 0 (T b) := ⟨hs.1.le,hs.2.le⟩
    have ht : T b-s ∈ Icc 0 (T b) := ⟨sub_nonneg.mpr hs'.2,sub_le_self _ hs'.1⟩
    exact le_of_tendsto (hz s ⟨hs.1,hs.2.le⟩) (Eventually.of_forall fun n =>
      ((hi n _ ht).off hb hα hc hC hτ hD (hg n) (hm n) hs' hw).2)

end GsqgSingular.Causal.Observed.Shear
