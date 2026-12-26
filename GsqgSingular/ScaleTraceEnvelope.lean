/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScaleTracePower

@[expose] public section

/-!
# An exact lower envelope for minus curl at the origin

In addition to its secondary logarithmic exponent, the envelope has a
factor log(1/τ). The transition takes place on a window longer than
the activation window by a factor (log Lᵢ)².
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit.ScaleTrace
open Terminal Scales

variable {b S P a τ d : ℝ} {v : Velocity} {i : ℕ}

def edge (b : ℝ) (i : ℕ) := (Real.log (L b i))^2 * window b 39 i

def gauge (τ : ℝ) :=
  Real.log τ⁻¹ * Real.exp ((117/5) * Real.sqrt (Real.log τ⁻¹))

def normalizedCurl (S : ℝ) (v : Velocity) (t : ℝ) :=
  (S-t) * rotation (v t) 0 / gauge (S-t)

def ExactEnvelope (S : ℝ) (v : Velocity) : Prop :=
  ∃ c > 0, ∃ C > 0, (∀ᶠ t in 𝓝[<] S, c ≤ normalizedCurl S v t) ∧
    ∃ᶠ t in 𝓝[<] S, normalizedCurl S v t ≤ C

theorem ExactEnvelope.positive (h : ExactEnvelope S v) :
    0 < liminf (normalizedCurl S v) (𝓝[<] S) := by
  obtain ⟨c,hc,C,_,hl,hu⟩ := h
  rw [liminf_eq]
  refine hc.trans_le (le_csSup ⟨C,?_⟩ hl)
  intro x hx
  change ∀ᶠ t in 𝓝[<] S, x ≤ normalizedCurl S v t at hx
  obtain ⟨t,ht,hx'⟩ := (hu.and_eventually hx).exists
  exact hx'.trans ht

theorem edge_pos (hb : 0 < b) (i : ℕ) : 0 < edge b i :=
  mul_pos (pow_pos (log_L_pos hb i) _) (window_pos _ _ _)

theorem edge_inside (hb : 0 < b) {A : ℝ} (hA : 0 < A) (hd : 0 < d) :
    ∀ᶠ i in atTop, d * edge b i ≤ A * window b 40 i := by
  have h := (Subexponential.scale_Q hb zero_lt_one 0).2
  have ht : Tendsto (fun i => (Real.log (L b i))^2 / L b i) atTop (𝓝 0) := by
    simpa only [Nat.add_zero,log_Q,Real.rpow_one] using h
  filter_upwards [ht.eventually (gt_mem_nhds (div_pos hA hd))] with i hi
  have hx : d * (Real.log (L b i))^2 ≤ A * L b i := by
    have h' := (div_lt_div_iff₀ (L_pos b i) hd).mp hi
    rw [mul_comm d]
    exact h'.le
  rw [edge,forty_eq,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (window_pos _ _ _).le

theorem edge_limit (hb : 0 < b) (hd : 0 < d) :
    Tendsto (fun i => d * edge b i) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i => mul_pos hd (edge_pos hb i)⟩
  exact squeeze_zero' (Eventually.of_forall fun i => (mul_pos hd (edge_pos hb i)).le)
    (edge_inside hb one_pos hd)
    (tendsto_nhdsWithin_iff.mp (tendsto_scaled_window hb one_pos 40)).1

theorem gauge_pos (ht : 0 < τ) (ht' : τ < 1) : 0 < gauge τ :=
  mul_pos (Real.log_pos ((one_lt_inv₀ ht).mpr ht')) (Real.exp_pos _)

private theorem gauge_upper (hb : 0 < b) (hd : 0 < d)
    (hτ : d * window b 39 i ≤ τ) (hi : -Real.log d ≤ 39 * Real.log (L b i)) :
    gauge τ ≤ 25/9 * (edge b i * H b i) := by
  have h₁ : Real.log τ⁻¹ ≤ (25/9) * (Real.log (L b i))^2 := by
    have h := Real.log_le_log (mul_pos hd (window_pos _ _ _)) hτ
    rw [Real.log_mul hd.ne' (window_pos _ _ _).ne', log_window, log_H] at h
    rw [Real.log_inv]
    linarith only [hi,h,sq_nonneg b]
  have h₂ : Real.sqrt (Real.log τ⁻¹) ≤ (5/3) * Real.log (L b i) :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (log_L_pos hb i).le,h₁.trans_eq (by ring)⟩
  have h₃ : Real.exp ((117/5) * Real.sqrt (Real.log τ⁻¹)) ≤ L b i ^ (39:ℝ) := by
    rw [Real.rpow_def_of_pos (L_pos _ _),Real.exp_le_exp]
    linarith only [h₂]
  refine (mul_le_mul h₁ h₃ (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [edge,window,mul_assoc _ (_ / _) (H b i),div_mul_cancel₀ _ (H_pos _ _).ne',mul_assoc]

private theorem gauge_lower (hb : 0 < b) (hd : 0 < d) :
    ∀ᶠ i in atTop, Real.exp (-936) * (edge b i * H b i) ≤ gauge (d * edge b i) := by
  filter_upwards [(tendsto_log_L hb).eventually_ge_atTop 60,
    (tendsto_log_L hb).eventually_ge_atTop (Real.log d + (25/9)*b^2 + 1600)] with i hi hi'
  let x := Real.log (L b i)
  let y := Real.log (d * edge b i)⁻¹
  have hx : 0 < x := log_L_pos hb _
  have h₁ : ((5/3)*x-40)^2 ≤ y := by
    unfold y
    rw [Real.log_inv,Real.log_mul hd.ne' (edge_pos hb i).ne',edge,
      Real.log_mul (pow_pos (log_L_pos hb i) 2).ne' (window_pos _ _ _).ne',
      Real.log_pow, log_window, log_H]
    unfold x
    push_cast
    linarith only [hi,hi',Real.log_le_sub_one_of_pos (log_L_pos hb i)]
  have h₂ : x ≤ (5/3)*x-40 := by unfold x; linarith only [hi]
  have h₃ := (Real.le_sqrt' (hx.trans_le h₂)).mpr h₁
  have h₄ : x^2 ≤ y := (pow_le_pow_left₀ hx.le h₂ 2).trans h₁
  have h₅ : Real.exp (-936) * L b i ^ (39:ℝ) ≤ Real.exp ((117/5) * Real.sqrt y) := by
    rw [Real.rpow_def_of_pos (L_pos _ _),← Real.exp_add, Real.exp_le_exp]
    unfold x at h₃
    linarith only [h₃]
  refine le_trans ?_ (mul_le_mul h₄ h₅
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (L_pos _ _) _)).le ((sq_nonneg _).trans h₄))
  rw [edge,window,mul_assoc _ (_ / _) (H b i),div_mul_cancel₀ _ (H_pos _ _).ne']
  unfold x
  exact le_of_eq (by ring)

/-- The next layer is still at least quadratic in log L above the
preceding height on a sufficiently small multiple of the edge window. -/
def Early (b S : ℝ) (v : Velocity) : Prop :=
  ∃ c > 0, ∃ d > 0, ∀ᶠ i in atTop, ∀ t ∈ Ioo (S-d*edge b i) S,
    c * ((Real.log (L b i))^2 * H b i) ≤ rotation (v t) 0

def EdgeSamples (b S : ℝ) (v : Velocity) : Prop :=
  ∃ C > 0, ∃ D > 0, ∀ᶠ i in atTop, rotation (v (S-D*edge b i)) 0 ≤ C * H b i

theorem Early.rescale (h : Early b S v) (hp : 0 < a) (he : a*P = S) :
    Early b P (fun t => a • v (a*t)) := by
  obtain ⟨c,hc,d,hd,h⟩ := h
  refine ⟨a*c,mul_pos hp hc,d/a,div_pos hd hp,?_⟩
  filter_upwards [h] with i hi
  intro t ht
  have h₁ := mul_lt_mul_of_pos_left ht.1 hp
  rw [mul_sub,he,← mul_assoc a, mul_div_cancel₀ _ hp.ne'] at h₁
  have h' := hi (a*t) ⟨h₁,(mul_lt_mul_of_pos_left ht.2 hp).trans_eq he⟩
  have hs : rotation (a • v (a*t)) 0 = a * rotation (v (a*t)) 0 := by
    rw [rotation,rotation,fderiv_const_smul_field,mul_sub]
    rfl
  change a*c*((Real.log (L b i))^2 * H b i) ≤ rotation (a • v (a*t)) 0
  rw [hs,mul_assoc]
  exact mul_le_mul_of_nonneg_left h' hp.le

theorem EdgeSamples.rescale (h : EdgeSamples b S v) (hp : 0 < a) (he : a*P = S) :
    EdgeSamples b P (fun t => a • v (a*t)) := by
  obtain ⟨c,hc,d,hd,h⟩ := h
  refine ⟨a*c,mul_pos hp hc,d/a,div_pos hd hp,?_⟩
  filter_upwards [h] with i hi
  rw [mul_sub,he,← mul_assoc a,mul_div_cancel₀ _ hp.ne',mul_assoc a c]
  have hs (u : Point → Point) : rotation (a • u) 0 = a * rotation u 0 := by
    rw [rotation,rotation,fderiv_const_smul_field,mul_sub]
    rfl
  rw [hs]
  exact mul_le_mul_of_nonneg_left hi hp.le

private theorem lower_envelope (hb : 0 < b) (ha : Active b S v) (he : Early b S v) :
    ∃ c > 0, ∀ᶠ t in 𝓝[<] S, c ≤ normalizedCurl S v t := by
  obtain ⟨c,hc,d,hd,h⟩ := ha
  obtain ⟨k,hk,e,hε,h'⟩ := he
  let D := d/2
  have hD : 0 < D := half_pos hd
  let M := min (e*c) (D*k)
  have hM : 0 < M := lt_min (mul_pos hε hc) (mul_pos hD hk)
  have hlog := ((tendsto_log_L hb).const_mul_atTop (by norm_num : (0:ℝ) < 39)).eventually_ge_atTop
    (-Real.log D)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (h'.and hlog))
  have ht := (tendsto_nhdsWithin_iff.mp (tendsto_scaled_window hb hD 39)).1
  refine ⟨M / (25/9), div_pos hM (by norm_num),?_⟩
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self S (mul_pos hD (window_pos b 39 N))),
    Ioo_mem_nhdsLT (sub_lt_self S one_pos)] with t ht' hsmall
  have ht₀ := sub_pos.mpr ht'.2
  have ht₁ : S-t < 1 := by linarith only [hsmall.1]
  obtain ⟨i,hi,hlo,hhi⟩ := window_crossing (N := N) ht ht₀
    (show S-t < D*window b 39 N by linarith only [ht'.1])
  have hj := hi.trans (Nat.le_succ i)
  have hg := gauge_upper hb hD hlo (hN _ hj).2.2
  rw [normalizedCurl,le_div_iff₀ (gauge_pos ht₀ ht₁)]
  refine (mul_le_mul_of_nonneg_left hg (div_pos hM (by norm_num)).le).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by norm_num : (25:ℝ)/9 ≠ 0)]
  have hwin := mul_pos (edge_pos hb (i+1)) (H_pos b (i+1))
  by_cases hcase : e * edge b (i+1) ≤ S-t
  · have hhi' : S - d * window b 39 i < t := by
      have hp : D * window b 39 i < d * window b 39 i :=
        mul_lt_mul_of_pos_right (half_lt_self hd) (window_pos _ _ _)
      linarith only [hhi,hp]
    have hv := (hN i hi).1 t ⟨hhi',ht'.2⟩
    refine (mul_le_mul_of_nonneg_right (show M ≤ e*c from min_le_left _ _) hwin.le).trans ?_
    refine le_trans ?_ (mul_le_mul hcase hv (mul_pos hc (H_pos _ _)).le ht₀.le)
    exact le_of_eq (by ring)
  · have hv := (hN _ hj).2.1 t ⟨by linarith only [hcase],ht'.2⟩
    refine (mul_le_mul_of_nonneg_right (show M ≤ D*k from min_le_right _ _) hwin.le).trans ?_
    refine le_trans ?_ (mul_le_mul hlo hv
      (mul_nonneg hk.le (mul_nonneg (sq_nonneg _) (H_pos _ _).le)) ht₀.le)
    rw [edge]
    exact le_of_eq (by ring)

private theorem upper_envelope (hb : 0 < b) (h : EdgeSamples b S v) :
    ∃ C > 0, ∃ᶠ t in 𝓝[<] S, normalizedCurl S v t ≤ C := by
  obtain ⟨C,hC,D,hD,h⟩ := h
  have h₀ := edge_limit hb hD
  have ht : Tendsto (fun i => S - D*edge b i) atTop (𝓝[<] S) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i =>
      sub_lt_self _ (mul_pos hD (edge_pos hb i))⟩
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := S)).sub (tendsto_nhdsWithin_iff.mp h₀).1
  let K := (D*C) / Real.exp (-936)
  have hK : 0 < K := div_pos (mul_pos hD hC) (Real.exp_pos _)
  refine ⟨K,hK,ht.frequently (Eventually.frequently ?_)⟩
  filter_upwards [h,gauge_lower hb hD,h₀.eventually (Ioo_mem_nhdsGT one_pos)] with i hi hg hi'
  rw [normalizedCurl,sub_sub_cancel,div_le_iff₀ (gauge_pos hi'.1 hi'.2)]
  refine (mul_le_mul_of_nonneg_left hi hi'.1.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hK.le)
  rw [← mul_assoc K,show K = (D*C) / Real.exp (-936) from rfl,
    div_mul_cancel₀ _ (Real.exp_pos _).ne']
  exact le_of_eq (by ring)

theorem exact_envelope (hb : 0 < b) (ha : Active b S v) (he : Early b S v)
    (hu : EdgeSamples b S v) : ExactEnvelope S v := by
  obtain ⟨c,hc,hl⟩ := lower_envelope hb ha he
  obtain ⟨C,hC,hu'⟩ := upper_envelope hb hu
  exact ⟨c,hc,C,hC,hl,hu'⟩

end GsqgSingular.StripLimit.ScaleTrace
