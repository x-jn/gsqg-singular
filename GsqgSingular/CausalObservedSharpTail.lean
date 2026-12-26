/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedDeep
public import GsqgSingular.CausalObservedRadialLift

@[expose] public section

/-!
# A uniform exponential velocity gain from terminal stretching

The crude estimate based on the largest possible width would give
only exp(-L^0.9). The power 1−α in the velocity estimate is negative,
so the ratio to the terminal width controls the size at every time.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap.Sharp

open Scales Terminal LayerScale SmoothStability SmoothLimit StripLimit

variable {α b first c C c' C' r R A D t P : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

def coreRadius (b c : ℝ) (i : ℕ) := Real.exp (-c * L b i)

theorem core_pos (b c : ℝ) (i : ℕ) : 0 < coreRadius b c i := Real.exp_pos _

theorem core_anti (hb : 0 < b) (hc : 0 < c) : Antitone (coreRadius b c) :=
  fun _ _ hij => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    ((L_strictMono hb).monotone hij) (neg_nonpos.mpr hc.le))

theorem core_limit (hb : 0 < b) (hc : 0 < c) :
    Tendsto (coreRadius b c) atTop (𝓝 0) := by
  unfold coreRadius
  simpa only [Function.comp_def,neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_L hb).const_mul_atTop hc)

theorem ratio_cost (ha : 1 < α) (hg : Growth b c C n (g n))
    (hi : i ≤ n) (ht : t ∈ Icc 0 (T b)) :
    (g n i t / g n i (T b)) ^ α * (w b i / g n i t) ≤ (2:ℝ)^α * w b i * coreRadius b c i := by
  have h₁ := hg.pos hi ht
  have h₂ := hg.pos hi (right_mem_Icc.mpr (T_pos _).le)
  have h₃ := div_pos h₁ h₂
  have h₄ := (div_le_iff₀ h₂).mpr (hg.ratio i hi t (T b) ht.1 ht.2 le_rfl)
  have hw := w_pos b i
  have hp : (g n i t / g n i (T b)) ^ α ≤ (2:ℝ)^α * (g n i t / g n i (T b)) := by
    have h := (Real.rpow_le_rpow h₃.le h₄ (sub_nonneg.mpr ha.le)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (sub_le_self α zero_le_one))
    calc
      _ = (g n i t / g n i (T b)) ^ (α-1) * (g n i t / g n i (T b)) := by
        rw [← Real.rpow_add_one h₃.ne',sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right h h₃.le
  have hq : (g n i (T b))⁻¹ ≤ coreRadius b c i := by
    rw [coreRadius,neg_mul,Real.exp_neg]
    exact (inv_le_inv₀ h₂ (Real.exp_pos _)).mpr (hg.terminal i hi).1
  refine (mul_le_mul_of_nonneg_right hp (div_pos hw h₁).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by positivity))
  exact le_of_eq (by field_simp)

theorem cost_gain (ha : 1 < α) (hf : 0 < first) (hD : 0 < D)
    (hg : Growth b c C n (g n)) (hi : i+1 ≤ n) (ht : t ∈ Icc 0 (T b)) :
    cost α 1 (amplitudes α b first g n (i+1)) (width b first (g n) (i+1) t)
      (D * Q b (i+1) ^ D) ≤ holderMajorant α b first D 1 (i+1) * coreRadius b c i := by
  have hT (j) (hj : j < i+1) := hg.pos (hj.le.trans hi) (right_mem_Icc.mpr (T_pos _).le)
  have ht' (j) (hj : j < i+1) := hg.pos (hj.le.trans hi) ht
  have hH := H_pos b (i+1)
  have hQ := Q_pos b (i+1)
  have hw := w_pos b i
  have hp := core_pos b c i
  have h := mul_le_mul_of_nonneg_left (ratio_cost ha hg (Nat.le_of_succ_le hi) ht)
    (show 0 ≤ H b (i+1) * (D * Q b (i+1)^D) by positivity)
  rw [cost,amplitudes,abs_of_pos (amplitude_pos hf hT),LayerScale.clock α hf hT ht',
    LayerScale.rate,width_succ,holderMajorant,Real.rpow_one,Real.rpow_one,Real.rpow_one]
  have h' := h.trans (le_mul_of_one_le_left (by positivity) one_le_two)
  convert h' using 1 <;> ring

theorem tail_gain (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first) (hc : 0 < c)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m) :
    ∃ J > 0, ∀ n i, i ≤ n → ∀ t ∈ Icc 0 (T b), ∀ x,
      ‖u n t x - old α (amplitudes α b first g) q n i t x‖ ≤ J * coreRadius b c i := by
  obtain ⟨D,hD,hd⟩ := common_scale hj
  let G := fun j => pvConstant α * holderMajorant α b first D 1 j
  have hG : Summable G := (summable_holderMajorant hb zero_lt_one α first D).mul_left _
  have h₀ : 0 ≤ ∑' j, |G j| := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨(∑' j, |G j|)+1,by positivity,?_⟩
  intro n i hi t ht x
  let s := Finset.range (n+1) \ Finset.range (i+1)
  rw [he.velocity hu.le hs n ht,old,
    ← Finset.sum_sdiff_eq_sub (Finset.range_mono (Nat.succ_le_succ hi))]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((hG.abs.sum_le_tsum s (fun _ _ => abs_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)) (core_pos _ _ _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)
  have hji := not_lt.mp (mt Finset.mem_range.mpr (Finset.mem_sdiff.mp hj).2)
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
  have hw := (hg n).width hf hjn ht
  have hv := (hd n (k+1) hjn t ht).velocity (he.1 n _ hjn t ht) hw ha hu x
  have hcost := cost_gain ha hf hD (hg n) hjn ht
  have h₁ := velocity_cost α 0 (amplitudes α b first g n (k+1)) (D * Q b (k+1)^D) hw
  rw [sub_zero,Real.rpow_zero,div_one] at h₁
  rw [h₁] at hcost
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (core_anti hb hc (show i ≤ k by omega)) (abs_nonneg (G (k+1))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) (core_pos _ _ _).le)
  unfold G
  have hh := mul_le_mul_of_nonneg_left hcost (pvConstant_pos ha).le
  convert hh using 1 <;> ring

end GsqgSingular.Causal.Observed.EndMap.Sharp
