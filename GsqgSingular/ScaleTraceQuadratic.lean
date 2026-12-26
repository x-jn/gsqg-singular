/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScaleTraceEnvelope
public import GsqgSingular.ScaleTraceTail

@[expose] public section

/-!
# Positioning the terminal transition to within a constant factor

The integral of the strain over a multiple of the edge window is bounded
by multiples of (log L)². With a small factor the child still dominates
the parent by at least this power. With a large factor the child
is bounded by its parent via the exponential profile in Cap.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace GsqgSingular.StripLimit.ScaleTrace
open SmoothStability SmoothLimit Terminal Scales LayerScale

variable {α b c C c' C' A τ d D : ℝ} {i n : ℕ}

private theorem quadr_lower (hb : 40 ≤ b) (i : ℕ) :
    (log (L b i))^2 * H b i ≤ H b (i+1) * exp (-(log (L b i))^2) := by
  have hb' : 0 < b := by linarith
  have hx := hb.trans (log_L_ge_base hb' i)
  have hp := log_L_pos hb' i
  rw [← Real.log_le_log_iff (mul_pos (pow_pos hp _) (H_pos _ _))
    (mul_pos (H_pos _ _) (exp_pos _)), Real.log_mul (pow_pos hp 2).ne' (H_pos _ _).ne',
    Real.log_mul (H_pos _ _).ne' (exp_pos _).ne', Real.log_pow, Real.log_exp, log_H,
    log_H, log_L_succ]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hx hp.le, hp, Real.log_le_sub_one_of_pos hp]

private theorem rate_edge_lower {g : Lengths} (ha : 0 < α) (hb : 40 ≤ b)
    (hC : 0 < C) (hd' : α*C*d = 1) (hg : Growth b c' C' n g)
    (he : EndStretch b c C A n g) (hi : i ≤ n) (ht : τ ∈ Icc 0 (T b))
    (hw : d * edge b i ≤ A * window b 40 i) (hτ : τ ≤ d * edge b i) :
    (log (L b i))^2 * H b i ≤ rate α b g (i+1) (T b - τ) := by
  have h₀ := hg.pos hi (show T b - τ ∈ Icc 0 (T b) from
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)
  have h₁ := hg.pos hi (right_mem_Icc.mpr (T_pos _).le)
  have h₂ := (he i hi τ ht (hτ.trans hw)).2.trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hτ (window_pos _ _ _).le) hC.le)
  rw [edge,← mul_assoc d,mul_div_cancel_right₀ _ (window_pos _ _ _).ne'] at h₂
  have h₃ : exp (-(C*d)*(log (L b i))^2) ≤ g i (T b - τ) / g i (T b) := by
    rw [← exp_log (div_pos h₀ h₁),Real.log_div h₀.ne' h₁.ne',Real.exp_le_exp]
    linarith only [h₂]
  rw [rate]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (exp_pos _).le h₃ ha.le) (H_pos _ _).le)
  rw [Real.rpow_def_of_pos (exp_pos _),Real.log_exp,
    show -(C*d)*(log (L b i))^2*α = -(α*C*d)*(log (L b i))^2 by ring,
    hd',neg_one_mul]
  exact quadr_lower hb i

variable {first R ρ γ Γ P : ℝ} {g : Rows} {q : Profile} {θ : ℕ → Path}
variable {u : ℕ → Velocity} {f : ℕ → Smooth} {p : Smooth} {φ : ℕ → ℕ}
variable {χ : Path} {v : Velocity}

theorem actual_early (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hρ : 0 < ρ) (hR : 0 < R) (hΓ : 0 < Γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n)) (hq : Geometry b first ρ R g q)
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) :
    Early b (T b) v := by
  have hb₀ : 0 < b := by linarith
  have hα := zero_lt_one.trans ha
  let d := 1 / (α*Γ)
  have hd : 0 < d := div_pos one_pos (mul_pos hα hΓ)
  have hd' : α * Γ * d = 1 := mul_div_cancel₀ _ (mul_pos hα hΓ).ne'
  have hk := areaConstant_pos ha hu hρ hR
  refine ⟨areaConstant α ρ R,hk,d,hd,?_⟩
  filter_upwards [edge_inside hb₀ hA hd,
    (edge_limit hb₀ hd).eventually (Ioo_mem_nhdsGT (T_pos b))] with i hi hwT
  intro t ht
  have ht' : t ∈ Ico 0 (T b) := ⟨(sub_nonneg.mpr hwT.2.le).trans ht.1.le,ht.2⟩
  have ht'' := Ico_subset_Icc_self ht'
  refine ge_of_tendsto (total_limit ha hu hs he hc hm hl ht') ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (i+1))] with n hn
  have ha' (j : ℕ) (hj : j ≤ φ n) :=
    contribution_bounds ha hu hf hρ hR he hg hq hj ht''
  have hτ : T b - t ∈ Icc 0 (T b) := ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht'.1⟩
  have hrate := rate_edge_lower hα hb hΓ hd' (hg (φ n)) (hw (φ n))
    ((Nat.le_succ _).trans hn) hτ hi (by linarith only [ht.1])
  rw [sub_sub_cancel] at hrate
  refine ((mul_le_mul_of_nonneg_left hrate hk.le).trans (ha' _ hn).2.1).trans ?_
  exact Finset.single_le_sum (f := fun j =>
    amplitudes α b first g (φ n) j * Z α (q (φ n) j t)) (fun j hj =>
    (ha' j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

theorem Cap.edge_samples {S : ℝ} (h : Cap b S v) (hb : 0 < b) (hS : 0 < S) :
    EdgeSamples b S v := by
  obtain ⟨K,hK,D,hD,h⟩ := h
  refine ⟨K+K,add_pos hK hK,D,hD,?_⟩
  filter_upwards [h,(edge_limit hb hD).eventually (Ioo_mem_nhdsGT hS),
    (tendsto_log_L hb).eventually_ge_atTop 1] with i hi ht hx
  have hwin : D*window b 39 i ≤ D*edge b i :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (window_pos _ _ _).le
      (one_le_pow₀ hx)) hD.le
  have hs : S - D*edge b i ∈ Ico 0 S :=
    ⟨sub_nonneg.mpr ht.2.le,sub_lt_self _ ht.1⟩
  have hcap := hi _ hs (by rwa [sub_sub_cancel])
  have he : D*edge b i / (D*window b 39 i) = (log (L b i))^2 := by
    rw [mul_div_mul_left _ _ hD.ne',edge,mul_div_cancel_right₀ _ (window_pos _ _ _).ne']
  have hchild : H b (i+1) * exp (-40 * (log (L b i))^2) ≤ H b i := by
    rw [← Real.log_le_log_iff (mul_pos (H_pos _ _) (exp_pos _)) (H_pos _ _),
      Real.log_mul (H_pos _ _).ne' (exp_pos _).ne',log_exp,log_H,log_H,log_L_succ]
    linarith only [sq_nonneg (log (L b i))]
  rw [sub_sub_cancel,he] at hcap
  rw [add_mul]
  exact hcap.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hchild hK.le))

theorem actual_envelope (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hρ : 0 < ρ) (hR : 0 < R)
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n)) (hq : Geometry b first ρ R g q)
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) (hP : 0 < P) :
    ExactEnvelope P (fun t => (T b / P) • v (T b / P * t)) := by
  have hb₀ : 0 < b := by linarith
  have hp := div_pos (T_pos b) hP
  have heq := div_mul_cancel₀ (T b) hP.ne'
  have hwin := actual_active ha hu hb₀ hf hρ hR hΓ hA hs he hg hw hq hφ hc hm hl
  have hearly := actual_early ha hu hb hf hρ hR hΓ hA hs he hg hw hq hφ hc hm hl
  have hcap := actual_cap ha hu hb hf hρ hR hγ hA hs he hg hw hq hφ hc hm hl
  have hsamp := hcap.edge_samples hb₀ (T_pos b)
  exact exact_envelope hb₀ (hwin.rescale hp heq) (hearly.rescale hp heq) (hsamp.rescale hp heq)

theorem actual_extrema (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hρ : 0 < ρ) (hR : 0 < R)
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n)) (hq : Geometry b first ρ R g q)
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) (hP : 0 < P) :
    let w : Velocity := fun t => (T b / P) • v (T b / P * t)
    0 < liminf (normalizedCurl P w) (𝓝[<] P) ∧
      0 < limsup (topCurl P w) (𝓝[<] P) ∧ 0 < limsup (tail P w) atTop := by
  have hb₀ : 0 < b := by linarith
  have hp := div_pos (T_pos b) hP
  have heq := div_mul_cancel₀ (T b) hP.ne'
  have hwin := actual_active ha hu hb₀ hf hρ hR hΓ hA hs he hg hw hq hφ hc hm hl
  have hcap := actual_cap ha hu hb hf hρ hR hγ hA hs he hg hw hq hφ hc hm hl
  have hlower := actual_envelope ha hu hb hf hρ hR hγ hΓ hA hs he hg hw hq hφ hc hm hl hP
  exact ⟨hlower.positive,(peaks hb₀ hP (hwin.rescale hp heq) (hcap.rescale hp heq)).positive,
    (sharp_tail hb₀ hP (hwin.rescale hp heq) (hcap.rescale hp heq)).positive⟩

end GsqgSingular.StripLimit.ScaleTrace
