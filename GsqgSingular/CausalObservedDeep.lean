/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedFlux

@[expose] public section

/-!
# Comparison of the observation square with successive generations
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap

open Scales Terminal LayerScale SmoothStability SmoothLimit StripLimit

variable {α b first c C r R A D t P : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

theorem tube_limit (hb : 0 < b) : Tendsto (tube b) atTop (𝓝 0) :=
  (summable_exp_power hb (by norm_num : (0:ℝ) < 9/10)
    (by norm_num : (0:ℝ) < 1/2)).tendsto_atTop_zero

theorem deep_step (hb : 0 < b) (first C : ℝ) :
    ∀ᶠ i : ℕ in atTop, 48 * tube b (i+1) ≤ floorWidth b first C (i+1) := by
  let d := (5/4:ℝ) * (9/10)
  have hd : 0 < d := by unfold d; norm_num
  have h := (((Subexponential.const hb hd (by norm_num : (0:ℝ) < 96)).mul
    (Subexponential.exp_power hb (by unfold d; norm_num : (1:ℝ) < d) C)).div
      (Subexponential.scale_w hb 0 (by unfold d; norm_num)))
  filter_upwards [h.absorb (by norm_num : (0:ℝ) < 1/2)] with i hi
  rw [Real.rpow_one,neg_zero,zero_mul,Real.exp_zero,Nat.add_zero,
    div_mul_eq_mul_div,div_le_iff₀ (w_pos _ _),one_mul] at hi
  rw [floorWidth,le_div_iff₀ (mul_pos zero_lt_two (Real.exp_pos _)),tube,
    L_add,pow_one,← Real.rpow_mul (L_pos _ _).le]
  unfold d at hi
  linarith only [hi]

theorem deep (hb : 0 < b) (hf : 0 < first) (hC : 0 < C) :
    ∀ᶠ i : ℕ in atTop, ∀ j ≤ i, 48 * tube b i ≤ floorWidth b first C j := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (deep_step hb first C)
  filter_upwards [eventually_ge_atTop (k+1),(tube_limit hb).eventually
    (gt_mem_nhds (show 0 < first/48 by positivity))] with i hi hi'
  intro j hj
  cases j with
  | zero =>
    change tube b i < first/48 at hi'
    rw [floorWidth]
    linarith
  | succ j =>
    obtain ⟨l,rfl⟩ : ∃ l, i = l+1 := ⟨i-1,by omega⟩
    have hj' : j ≤ l := by omega
    refine (hk l (by omega)).trans ?_
    rw [floorWidth,floorWidth]
    exact div_le_div₀ (w_pos _ _).le ((w_strictAnti hb).antitone hj')
      (mul_pos zero_lt_two (Real.exp_pos _))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((L_strictMono hb).monotone hj') hC.le)) zero_le_two)

theorem square_plateau (hb : 0 < b) (hf : 0 < first) (hC : 0 < C)
    (hg : ∀ n, Growth b c C n (g n)) :
    ∀ᶠ i : ℕ in atTop, ∀ n, i ≤ n → ∀ j ≤ i, ∀ t ∈ Icc 0 (T b), ∀ x ∈ square (tube b i),
      PV.radius x ≤ ((1/2:ℝ)/2) * width b first (g n) j t := by
  filter_upwards [deep hb hf hC] with i hi
  intro n hin j hj t ht x hx
  have h := (hi j hj).trans (width_ge (hg n) (hj.trans hin) ht)
  linarith only [h,(square_norm (tube_pos b i) hx).2,PV.Convolution.radius_le_twice x]

def old (α : ℝ) (a : Amplitude) (q : Profile) (n i : ℕ) (t : ℝ) (x : Point) : Point :=
  ∑ j ∈ Finset.range (i+1), a n j • Synthesis.velocity α (q n j t) x

theorem old_regular (hu : α ≤ 2) {a : Amplitude} (he : Expansion (T b) a q θ)
    (hi : i ≤ n) (ht : t ∈ Icc 0 (T b)) :
    ContDiff ℝ 1 (old α a q n i t) := by
  unfold old
  apply ContDiff.sum
  intro j hj
  have hq := he.1 n j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi) t ht
  have hV : ContDiff ℝ 1 (Synthesis.velocity α (q n j t)) :=
    (Synthesis.velocity_smooth hu hq).of_le (by simp)
  exact (contDiff_const (c := a n j)).smul hV

theorem tail_velocity (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m) :
    ∃ J > 0, ∀ n i, i ≤ n → ∀ t ∈ Ico 0 (T b), ∀ x,
      ‖u n t x - old α (amplitudes α b first g) q n i t x‖ ≤ J * tube b i := by
  obtain ⟨D,hD,hd⟩ := common_scale hj
  have hv := (velocity_series ha hu hb hf he hg hD hd).1.2
  let G := fun j => pvConstant α * (2 * holderMajorant α b first D (1/2) j)
  have hG : Summable G :=
    ((summable_holderMajorant hb (by norm_num : (0:ℝ) < 1/2) α first D).mul_left 2).mul_left _
  have h₀ : 0 ≤ ∑' j, |G j| := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨(∑' j, |G j|)+1,by positivity,?_⟩
  intro n i hi t ht x
  let s := Finset.range (n+1) \ Finset.range (i+1)
  rw [he.velocity hu.le hs n (Ico_subset_Icc_self ht),old,
    ← Finset.sum_sdiff_eq_sub (Finset.range_mono (Nat.succ_le_succ hi))]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((hG.abs.sum_le_tsum s (fun _ _ => abs_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)) (tube_pos _ _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)
  have hji := not_lt.mp (mt Finset.mem_range.mpr (Finset.mem_sdiff.mp hj).2)
  rw [norm_smul,Real.norm_eq_abs]
  refine (hv n j hjn t ht x).trans ?_
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
  have h₁ : pvConstant α * holderMajorant α b first D 1 (k+1) ≤ G (k+1) * tube b k := by
    unfold G
    rw [holderMajorant,holderMajorant,Real.rpow_one,Real.rpow_one,← tube_eq b k]
    have hp := pvConstant_pos ha
    have hw := w_pos b k
    have hH := H_pos b (k+1)
    have hQ := Q_pos b (k+1)
    have h₂ := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 1/2)
    have h₃ := mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ pvConstant α * 2 * D * (2:ℝ)^α * Q b (k+1)^D * H b (k+1) * w b k by positivity)
    rw [← tube_sq b k] at h₃ ⊢
    linarith only [h₃]
  exact h₁.trans (mul_le_mul (le_abs_self _) (tube_anti hb (by omega : i ≤ k))
    (tube_pos _ _).le (abs_nonneg _))

end GsqgSingular.Causal.Observed.EndMap
