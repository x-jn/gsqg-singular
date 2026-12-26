/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScaleTraceRates

@[expose] public section

/-!
# The secondary lower logarithmic order

The lower windows have power 39. For the upper estimate it suffices to
use power 39 + δ for each fixed 0 < δ ≤ 1, taking the limit in the
generation before letting δ decrease. The constants may depend on δ.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit.ScaleTrace
open Terminal Scales

variable {b S P a c d m : ℝ} {v : Velocity}

def secondary (S : ℝ) (v : Velocity) (t : ℝ) : ℝ :=
  Real.log ((S-t)*rotation (v t) 0) / Real.sqrt (Real.log (S-t)⁻¹)

def sample (b m d c : ℝ) (i : ℕ) : ℝ :=
  Real.log ((d*window b m i) * (c*H b i)) / Real.sqrt (Real.log (d*window b m i)⁻¹)

theorem tendsto_sample (hb : 0 < b) (hd : 0 < d) (hc : 0 < c) (m : ℝ) :
    Tendsto (sample b m d c) atTop (𝓝 (m*(3/5))) := by
  have hx := tendsto_log_L hb
  have hxx : Tendsto (fun i => (Real.log (L b i))^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hx
  have hH : Tendsto (fun i => Real.log (H b i) / (Real.log (L b i))^2) atTop (𝓝 (25/9)) := by
    have h₁ := (tendsto_const_nhds (x := (25:ℝ)/9)).sub
      ((tendsto_const_nhds (x := (25:ℝ)/9 * b^2)).div_atTop hxx)
    rw [sub_zero] at h₁
    refine h₁.congr' (Eventually.of_forall fun i => ?_)
    have hn := (log_L_pos hb i).ne'
    dsimp only
    rw [log_H]
    field_simp
  have hD : Tendsto (fun i => Real.sqrt (Real.log (d*window b m i)⁻¹) / Real.log (L b i))
      atTop (𝓝 (5/3)) := by
    have ht := ((tendsto_log_window_ratio hb hd m).mul hH).sqrt
    have he : Real.sqrt (25/9) = 5/3 := by
      rw [show (25:ℝ)/9 = (5/3)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [one_mul, he] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    rw [div_mul_div_cancel₀ (log_H_pos hb hi).ne',
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (log_L_pos hb i).le]
  have hN : Tendsto (fun i => Real.log ((d*window b m i) * (c*H b i)) /
      Real.log (L b i)) atTop (𝓝 m) := by
    have ht := (tendsto_const_nhds (x := m)).add
      ((tendsto_const_nhds (x := Real.log d + Real.log c)).div_atTop hx)
    rw [add_zero] at ht
    refine ht.congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [Real.log_mul (mul_pos hd (window_pos _ _ _)).ne' (mul_pos hc (H_pos _ _)).ne',
      Real.log_mul hd.ne' (window_pos _ _ _).ne', Real.log_mul hc.ne' (H_pos _ _).ne',
      log_window]
    have hn := (log_L_pos hb i).ne'
    field_simp
    ring
  have ht := hN.div hD (by norm_num)
  rw [show m / (5/3) = m*(3/5) by ring] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  rw [Pi.div_apply, sample, div_div_div_cancel_right₀ (log_L_pos hb i).ne']

theorem Active.lower (h : Active b S v) (hb : 0 < b) {r : ℝ} (hr : 0 < r)
    (hr' : r < 117/5) : ∀ᶠ t in 𝓝[<] S, r ≤ secondary S v t := by
  obtain ⟨c,hc,d,hd,h⟩ := h
  let x : ℕ → ℝ := fun i => (d/2)*window b 39 i
  have hx (i) : 0 < x i := mul_pos (half_pos hd) (window_pos _ _ _)
  have hs := (tendsto_sample hb (half_pos hd) hc 39).eventually
    (lt_mem_nhds (show r < (39:ℝ)*(3/5) by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and hs)
  have ht := (tendsto_nhdsWithin_iff.mp (tendsto_scaled_window hb (half_pos hd) 39)).1
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self S (hx N)),Ioo_mem_nhdsLT (sub_lt_self S one_pos)]
    with t ht' hsmall
  have ht₀ := sub_pos.mpr ht'.2
  have ht₁ : S-t < 1 := by linarith only [hsmall.1]
  obtain ⟨i,hi,hlo,hhi⟩ := window_crossing (x := x) (N := N) ht ht₀ (by linarith only [ht'.1])
  have hhi' : S - d * window b 39 i < t := by
    have hp : x i < d * window b 39 i :=
      mul_lt_mul_of_pos_right (half_lt_self hd) (window_pos _ _ _)
    linarith only [hhi,hp]
  have hv := (hN i hi).1 t ⟨hhi',ht'.2⟩
  have hlog : 0 < Real.log (S-t)⁻¹ := Real.log_pos ((one_lt_inv₀ ht₀).mpr ht₁)
  have hcmp : Real.log (S-t)⁻¹ ≤ Real.log (x (i+1))⁻¹ :=
    Real.log_le_log (inv_pos.mpr ht₀) (inv_anti₀ (hx _) hlo)
  have hs' : r < sample b 39 (d/2) c (i+1) :=
    (hN _ (hi.trans (Nat.le_succ _))).2
  change r < Real.log (x (i+1) * (c*H b (i+1))) / Real.sqrt (Real.log (x (i+1))⁻¹) at hs'
  rw [secondary, le_div_iff₀ (Real.sqrt_pos.mpr hlog)]
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcmp) hr.le).trans ?_
  refine ((lt_div_iff₀ (Real.sqrt_pos.mpr (hlog.trans_le hcmp))).mp hs').le.trans ?_
  exact Real.log_le_log (mul_pos (hx _) (mul_pos hc (H_pos _ _)))
    (mul_le_mul hlo hv (mul_pos hc (H_pos _ _)).le ht₀.le)

/-- A family of upper samples, with constants allowed to depend on δ. -/
def UpperSamples (b S : ℝ) (v : Velocity) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ c > 0, ∃ d > 0, ∀ᶠ i in atTop,
    rotation (v (S - d*window b (39+δ) i)) 0 ≤ c * H b i

theorem UpperSamples.rescale (h : UpperSamples b S v) (hp : 0 < a) (he : a*P = S) :
    UpperSamples b P (fun t => a • v (a*t)) := by
  intro δ hδ hδ'
  obtain ⟨c,hc,d,hd,h⟩ := h δ hδ hδ'
  refine ⟨a*c,mul_pos hp hc,d/a,div_pos hd hp,?_⟩
  filter_upwards [h] with i hi
  change rotation (a • v (a*(P-d/a*window b (39+δ) i))) 0 ≤ a*c*H b i
  rw [mul_sub,he,← mul_assoc a,mul_div_cancel₀ _ hp.ne',mul_assoc a c]
  have hs (u : Point → Point) : rotation (a • u) 0 = a * rotation u 0 := by
    rw [rotation,rotation,fderiv_const_smul_field,mul_sub]
    rfl
  rw [hs]
  exact mul_le_mul_of_nonneg_left hi hp.le

theorem UpperSamples.upper (h : UpperSamples b S v) (hb : 0 < b)
    (ho : PhysicalOrders S v) {r : ℝ} (hr : ∀ᶠ t in 𝓝[<] S, r ≤ secondary S v t) :
    r ≤ 117/5 := by
  by_contra! hr'
  let δ : ℝ := min 1 (r - 117/5)
  have hδ : 0 < δ := lt_min one_pos (sub_pos.mpr hr')
  have hδ' : (39+δ)*(3/5) < r := by
    have hle : δ ≤ r-117/5 := min_le_right _ _
    linarith
  obtain ⟨c,hc,d,hd,h⟩ := h δ hδ (min_le_left _ _)
  let x := fun i => d*window b (39+δ) i
  have hx (i) : 0 < x i := mul_pos hd (window_pos _ _ _)
  have ht : Tendsto (fun i => S - x i) atTop (𝓝[<] S) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i => sub_lt_self _ (hx i)⟩
    have ht' := (tendsto_nhdsWithin_iff.mp (tendsto_scaled_window hb hd (39+δ))).1
    simpa only [sub_zero] using (tendsto_const_nhds (x := S)).sub ht'
  have hs := (tendsto_sample hb hd hc (39+δ)).eventually (gt_mem_nhds hδ')
  have hp := (ho.1.comp ht).eventually_gt_atTop 0
  obtain ⟨i,hi,hq,hs',hp'⟩ := (h.and ((ht.eventually hr).and (hs.and hp))).exists
  change r ≤ secondary S v (S-x i) at hq
  change 0 < (S - (S-x i))*rotation (v (S-x i)) 0 at hp'
  rw [sub_sub_cancel] at hp'
  rw [secondary,sub_sub_cancel] at hq
  have hle : secondary S v (S-x i) ≤ sample b (39+δ) d c i := by
    rw [secondary,sub_sub_cancel,sample]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hp' (mul_le_mul_of_nonneg_left hi (hx i).le)) (Real.sqrt_nonneg _)
  rw [secondary,sub_sub_cancel] at hle
  exact (not_lt_of_ge (hq.trans hle)) hs'

theorem secondary_order (hb : 0 < b) (ho : PhysicalOrders S v)
    (hl : Active b S v) (hu : UpperSamples b S v) :
    liminf (secondary S v) (𝓝[<] S) = 117/5 := by
  let E := {r : ℝ | ∀ᶠ t in 𝓝[<] S, r ≤ secondary S v t}
  have hbnd : ∀ r ∈ E, r ≤ 117/5 := fun _ h => hu.upper hb ho h
  have hmem : (1:ℝ) ∈ E := hl.lower hb one_pos (by norm_num)
  change sSup E = 117/5
  refine le_antisymm (csSup_le ⟨1,hmem⟩ hbnd) ?_
  by_contra! hlt
  obtain ⟨x,hx,hx'⟩ := exists_between hlt
  have hx₀ := (zero_lt_one.trans_le (le_csSup (show BddAbove E from ⟨_,hbnd⟩) hmem)).trans hx
  have hxE : x ∈ E := hl.lower hb hx₀ hx'
  exact (not_lt_of_ge (le_csSup (show BddAbove E from ⟨_,hbnd⟩) hxE)) hx

end GsqgSingular.StripLimit.ScaleTrace
