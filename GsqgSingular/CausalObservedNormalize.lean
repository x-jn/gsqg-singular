/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedGrowth

@[expose] public section

/-!
# Normalizing the velocity gradient at the origin

First pass the affine inequality to the limit on a fixed smooth slice.
Only then divide by the positive negative-curl functional.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Shear

open MovingFrame Scales FrameChain

variable {α b c C D a τ t K κ δ : ℝ} {n i : ℕ}
  {Y : ℕ → ℕ → Stage b} {N : ℕ → ℕ} {M : ℝ → Mat} {w : ℝ → Point}

def normalized (P : Mat) : Mat := (curl P)⁻¹ • P

theorem norm_div {P : Mat} {f : Point} (hz : 0 < curl P) :
    ‖normalized P-model f‖ * curl P = ‖residual f P‖ := by
  have he : residual f P = curl P • (normalized P-model f) := by
    rw [residual,normalized,_root_.smul_sub,smul_inv_smul₀ hz.ne']
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hz,mul_comm]

theorem pos_of_near {P : Mat} (ha : 0 < a) (ht : t < T b)
    (h : lower a C ≤ curl P*(T b-t)) : 0 < curl P :=
  pos_of_mul_pos_left ((lower_pos ha C).trans_le h) (sub_pos.mpr ht).le

def ratio (D K a C : ℝ) := cost D K a C / lower a C

theorem ratio_pos (hD : 0 < D) (hK : 0 < K) (ha : 0 < a) (hC : 0 < C) :
    0 < ratio D K a C := div_pos (cost_pos hD hK ha hC) (lower_pos ha C)

theorem normalize {P : Mat} {f : Point} {R : ℝ}
    (hD : 0 < D) (hK : 0 < K) (ha : 0 < a) (hC : 0 < C)
    (ht : t < T b) (hz : lower a C ≤ curl P*(T b-t))
    (h : ‖residual f P‖ ≤ cost D K a C*H b i + R*curl P) :
    ‖normalized P-model f‖ ≤ ratio D K a C*(H b i*(T b-t)) + R := by
  have hp := pos_of_near ha ht hz
  have hr := mul_le_mul_of_nonneg_left hz (mul_nonneg (ratio_pos hD hK ha hC).le
    (H_pos b i).le)
  have he : ratio D K a C * H b i * lower a C = cost D K a C*H b i := by
    rw [ratio,mul_right_comm,div_mul_cancel₀ _ (lower_pos ha C).ne']
  rw [he] at hr
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [norm_div hp]
  linarith only [h,hr]

theorem limit_compare (hb : 8 ≤ b)
    (hD : 0 < D) (hK : 0 < K) (ha : 0 < a) (hC : 0 < C)
    (hN : Tendsto N atTop atTop)
    (hm : ∀ n, ∀ j ≤ N n, (Y n j).admissible c C τ j)
    (hs : ∀ n, ∀ t ∈ Icc 0 (T b), Increments b α a D (N n) (Y n) t)
    (hM : ∀ t ∈ Ico 0 (T b), Tendsto (fun n => (Y n (N n)).M t) atTop (𝓝 (M t)))
    (hw : TendstoUniformlyOn (fun n => (Y n (N n)).F.e) w atTop (Icc 0 (T b)))
    (hδ : δ ∈ Icc (0:ℝ) 1) (ht : t ∈ Ico 0 (T b))
    (hz : lower a C ≤ curl (M t)*(T b-t))
    (he : ∀ᶠ n in atTop, Aligned b K δ (N n) i (Y n) t) :
    ‖normalized (M t)-model (w t)‖ ≤ ratio D K a C*(H b i*(T b-t)) +
      loss D K a*(δ*Turn.size b (i+1)) := by
  have ht' : t ∈ Icc 0 (T b) := ⟨ht.1,ht.2.le⟩
  apply normalize hD hK ha hC ht.2 hz
  have h₁ := (continuous_residual.continuousAt.tendsto.comp
    ((hw.tendsto_at ht').prodMk_nhds (hM t ht))).norm
  have h₂ := tendsto_const_nhds (x := cost D K a C*H b i) |>.add
    ((continuous_curl.continuousAt.tendsto.comp (hM t ht)).const_mul
      (loss D K a*(δ*Turn.size b (i+1))))
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards [he,hN.eventually_ge_atTop i] with n hen hni
  exact (hs n _ ht').aligned_compare hb hni hD hK ha hC hδ ht' hen (hm n i hni)

def coefficient (D K a C : ℝ) :=
  ratio D K a C + loss D K a*Real.exp (Turn.exponent^2) +
  4*(4*K*Real.exp (Turn.exponent^2) + 2*C)

theorem coefficient_pos (hD : 0 < D) (hK : 0 < K) (ha : 0 < a) (hC : 0 < C) :
    0 < coefficient D K a C := by
  have := loss_pos hD hK ha
  have := ratio_pos hD hK ha hC
  unfold coefficient
  positivity

theorem upper_rate (hb : 8 ≤ b)
    (hD : 0 < D) (hK : 0 < K) (ha : 0 < a) (hC : 0 < C)
    (hN : Tendsto N atTop atTop)
    (hm : ∀ n, ∀ j ≤ N n, (Y n j).admissible c C τ j)
    (hs : ∀ n, ∀ t ∈ Icc 0 (T b), Increments b α a D (N n) (Y n) t)
    (hM : ∀ t ∈ Ico 0 (T b), Tendsto (fun n => (Y n (N n)).M t) atTop (𝓝 (M t)))
    (hw : TendstoUniformlyOn (fun n => (Y n (N n)).F.e) w atTop (Icc 0 (T b)))
    (hstep : ∀ n, Turn.Steps b K κ (N n) (Y n))
    (hunit : ∀ t ∈ Icc 0 (T b), dot (w t) (w t) = 1)
    (hdrift : ∀ i t, t ∈ Icc 0 (T b) → ∀ s ∈ Icc 0 (T b),
      ‖w t-w s‖ ≤ 4*K*Turn.size b (i+1) + 2*(C*H b i)*|t-s|)
    (hz : ∀ᶠ t in 𝓝[<] (T b), lower a C ≤ curl (M t)*(T b-t)) :
    ∀ᶠ t in 𝓝[<] (T b), 0 < curl (M t) ∧
      ‖normalized (M t)-model (w (T b))‖ ≤ coefficient D K a C * Turn.modulus (T b-t) := by
  have hb₀ : 0 < b := by linarith
  filter_upwards [near_time (b := b) (Real.exp_pos (-(Turn.exponent^2))),hz,
    Turn.rate_eventually hb₀ hK.le hC.le hdrift] with t ht hzt hr
  obtain ⟨ht,hτ⟩ := ht
  have ht' : t ∈ Icc 0 (T b) := ⟨ht.1,ht.2.le⟩
  have ht₀ := sub_pos.mpr ht.2
  have hlog : Turn.exponent^2 ≤ Real.log (T b-t)⁻¹ := by
    rw [Real.log_inv]
    have h := Real.log_le_log ht₀ hτ
    rw [Real.log_exp] at h
    linarith
  obtain ⟨i,h₁,h₂⟩ := Turn.angle_window hb₀ ht₀ hlog
  have hh := limit_compare (i := i) hb hD hK ha hC hN hm hs hM hw
    (right_mem_Icc.mpr zero_le_one) ht hzt
    (Eventually.of_forall fun n => aligned (hstep n) hb hK ht' i)
  rw [one_mul] at hh
  have htri := dist_triangle (normalized (M t)) (model (w t)) (model (w (T b)))
  simp only [dist_eq_norm] at htri
  have hmodel := model_lipschitz (hunit _ ht') (hunit _ (right_mem_Icc.mpr (T_pos b).le))
  refine ⟨pos_of_near ha ht.2 hzt,?_⟩
  unfold coefficient
  linarith only [hh,htri,hmodel,hr,mul_le_mul_of_nonneg_left h₁ (ratio_pos hD hK ha hC).le,
    mul_le_mul_of_nonneg_left h₂ (loss_pos hD hK ha).le]

end GsqgSingular.Causal.Observed.Shear
