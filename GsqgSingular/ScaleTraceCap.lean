/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScaleTracePeaks
public import GsqgSingular.ScaleTraceComparison

@[expose] public section

/-!
# A pointwise bound through the last transition

At each large index the children after the very next layer are
summably small. One retains the exponential from the integrated
growth inequality for this next layer until its summable tail starts.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace GsqgSingular.StripLimit.ScaleTrace
open SmoothStability SmoothLimit Terminal Scales LayerScale

variable {α b c C c' C' A τ D : ℝ} {i n : ℕ}

theorem separated (hb : 0 < b) (hA : 0 < A) (hD : 0 < D) :
    ∀ᶠ i in atTop, A * window b 40 (i+1) ≤ D * window b 39 i := by
  filter_upwards [(tendsto_log_L hb).eventually_ge_atTop 40,
    (tendsto_log_L hb).eventually_ge_atTop (log A - log D)] with i hi hi'
  rw [← Real.log_le_log_iff (mul_pos hA (window_pos _ _ _)) (mul_pos hD (window_pos _ _ _)),
    Real.log_mul hA.ne' (window_pos _ _ _).ne',Real.log_mul hD.ne' (window_pos _ _ _).ne',
    log_window,log_window,log_H,log_H,log_L_succ]
  linarith only [hi,hi',mul_le_mul_of_nonneg_right hi (log_L_pos hb i).le]

private theorem rate_near {g : Lengths} (ha : 0 < α) (hD : 0 < D) (hD' : α*c*D = 40)
    (hg : Growth b c' C' n g) (he : EndStretch b c C A n g)
    (hi : i ≤ n) (ht : τ ∈ Icc 0 (T b)) (hτ : τ ≤ A * window b 40 i) :
    rate α b g (i+1) (T b - τ) ≤
      H b (i+1) * exp (-40 * (τ / (D * window b 39 i))) := by
  have h₀ := hg.pos hi (show T b - τ ∈ Icc 0 (T b) from
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
  have h₁ := hg.pos hi (right_mem_Icc.mpr (T_pos _).le)
  have h₂ := (he i hi τ ht hτ).1
  rw [rate]
  refine mul_le_mul_of_nonneg_left ?_ (H_pos _ _).le
  rw [Real.rpow_def_of_pos (div_pos h₀ h₁),Real.log_div h₀.ne' h₁.ne',Real.exp_le_exp,← hD',
    neg_mul,mul_assoc (α*c) D,← mul_div_assoc D τ, mul_div_mul_left _ _ hD.ne']
  linarith only [mul_le_mul_of_nonneg_right h₂ ha.le]

private theorem finite_cap {K B : ℝ} {F G : ℕ → ℝ} (hb : 1 ≤ b)
    (hK : 0 ≤ K) (hG : Summable G) (hG₀ : ∀ j, 0 ≤ G j)
    (hin : i+1 ≤ n) (hh : ∀ j ≤ i, F j ≤ K * H b j)
    (ht : ∀ j, i ≤ j → j+1 ≤ n → F (j+1) ≤ K * G j + (if j = i then B else 0)) :
    ∑ j ∈ Finset.range (n+1), F j ≤ K * (2 + ∑' j, G j) * H b i + B := by
  let P := fun j : ℕ => if j = i+1 then B else 0
  have h₁ : ∑ j ∈ Finset.range (n+1), P j = B := by
    simp [P, Finset.mem_range, Nat.lt_succ_of_le hin]
  apply sub_le_iff_le_add.mp
  rw [← h₁,← Finset.sum_sub_distrib]
  refine finite_head_tail hb hK hG hG₀ ((Nat.le_succ i).trans hin) ?_ ?_
  · intro j hj
    simpa [P,show j ≠ i+1 by omega] using hh j hj
  · intro j hj hj'
    apply sub_le_iff_le_add.mpr
    simpa [P] using ht j hj hj'

variable {first R ρ γ Γ P : ℝ} {g : Rows} {q : Profile} {θ : ℕ → Path}
variable {u : ℕ → Velocity} {f : ℕ → Smooth} {p : Smooth} {φ : ℕ → ℕ}
variable {χ : Path} {v : Velocity}

theorem actual_cap (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hρ : 0 < ρ) (hR : 0 < R) (hγ : 0 < γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n)) (hq : Geometry b first ρ R g q)
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) :
    Cap b (T b) v := by
  have hα := zero_lt_one.trans ha
  have hb₁ : 1 ≤ b := by linarith
  have hb₀ := zero_lt_one.trans_le hb₁
  let D := 40 / (α*γ)
  have hD : 0 < D := div_pos (by norm_num) (mul_pos hα hγ)
  have hD' : α * γ * D = 40 := mul_div_cancel₀ _ (mul_pos hα hγ).ne'
  have hanti := window_antitone (show max 1 40 ≤ b from max_le hb₁ hb)
  let K := plateauConstant α ρ * (2:ℝ) ^ α
  have hp := plateauConstant_pos ha hu hρ
  have hK : 0 < K := mul_pos hp (Real.rpow_pos_of_pos (by norm_num) _)
  let G (j : ℕ) := H b (j+1) * Real.exp (-(α*γ*A)*L b j)
  have hG : Summable G := summable_window_tail hb₀ (mul_pos (mul_pos hα hγ) hA)
  have hG₀ (j) : 0 ≤ G j := (mul_pos (H_pos _ _) (Real.exp_pos _)).le
  let K' := K * (2 + ∑' j, G j)
  have hGsum : 0 ≤ ∑' j, G j := tsum_nonneg hG₀
  have hK' : K ≤ K' := le_mul_of_one_le_right hK.le (by linarith only [hGsum])
  have hK'' : plateauConstant α ρ ≤ K' :=
    (le_mul_of_one_le_right hp.le (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hα.le)).trans hK'
  refine ⟨K',hK.trans_le hK',D,hD,?_⟩
  filter_upwards [separated hb₀ hA hD] with i hi
  intro t ht hτ
  have ht' := Ico_subset_Icc_self ht
  let W := H b (i+1) * exp (-40 * ((T b-t) / (D * window b 39 i)))
  have hW : 0 < W := mul_pos (H_pos _ _) (exp_pos _)
  have htτ : T b - t ∈ Icc 0 (T b) := ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1⟩
  change rotation (v t) 0 ≤ K' * H b i + K' * W
  refine le_of_tendsto (total_limit ha hu hs he hc hm hl ht) ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (i+1))] with n hn
  have hbound (j : ℕ) (hj : j ≤ φ n) :=
    (contribution_bounds ha hu hf hρ hR he hg hq hj ht').2.2
  refine finite_cap (F := fun j => amplitudes α b first g (φ n) j * Z α (q (φ n) j t))
    (B := K' * W) hb₁ hK.le hG hG₀ hn ?_ ?_
  · intro j hj
    have hj' := (hj.trans (Nat.le_succ _)).trans hn
    refine (hbound _ hj').trans ?_
    rw [show K = plateauConstant α ρ * (2:ℝ)^α from rfl, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    cases j with
    | zero =>
      rw [rate,H_zero,mul_one]
      exact Real.one_le_rpow (by norm_num) hα.le
    | succ j =>
      exact rate_upper (g := g) hα (hg (φ n)) ((Nat.le_succ j).trans hj') ht'
  · intro j hj hj'
    refine (hbound _ hj').trans ?_
    by_cases hy : A * window b 40 j ≤ T b-t
    · have hnn : 0 ≤ if j = i then K' * W else 0 := by
        split
        · exact mul_nonneg (hK.trans_le hK').le hW.le
        · exact le_rfl
      refine le_trans ?_ (le_add_of_nonneg_right hnn)
      rw [show K = plateauConstant α ρ * (2:ℝ)^α from rfl,mul_assoc]
      have hrate := rate_off hα hA (hg (φ n)) (hw (φ n)) ((Nat.le_succ j).trans hj') htτ hy
      rw [sub_sub_cancel] at hrate
      exact mul_le_mul_of_nonneg_left hrate hp.le
    · have hji : j = i := by
        by_contra hne
        have hj'' : i+1 ≤ j := by omega
        exact hy ((mul_le_mul_of_nonneg_left (hanti hj'') hA.le).trans (hi.trans hτ))
      subst j
      rw [ite_eq_left rfl]
      have hrate := rate_near hα hD hD' (hg (φ n)) (hw (φ n)) (Nat.le_succ i |>.trans hn)
        htτ (lt_of_not_ge hy).le
      rw [sub_sub_cancel] at hrate
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hK.le (hG₀ _)))
      exact (mul_le_mul_of_nonneg_left hrate hp.le).trans (mul_le_mul_of_nonneg_right hK'' hW.le)

theorem actual_peaks (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hρ : 0 < ρ) (hR : 0 < R)
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n)) (hq : Geometry b first ρ R g q)
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) (hP : 0 < P) :
    Peaks P (fun t => (T b / P) • v (T b / P * t)) := by
  have hb₀ : 0 < b := by linarith
  have hp := div_pos (T_pos b) hP
  have heq := div_mul_cancel₀ (T b) hP.ne'
  have hwin := actual_active ha hu hb₀ hf hρ hR hΓ hA hs he hg hw hq hφ hc hm hl
  have hcap := actual_cap ha hu hb hf hρ hR hγ hA hs he hg hw hq hφ hc hm hl
  exact peaks hb₀ hP (hwin.rescale hp heq) (hcap.rescale hp heq)

end GsqgSingular.StripLimit.ScaleTrace
