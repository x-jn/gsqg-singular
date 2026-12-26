/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszTranslation

@[expose] public section

/-!
# Transform of a translated difference at horizontal frequency zero

The vertical transform of the kernel itself is not taken at zero
horizontal frequency. Instead, a limit of integrable differences gives
the multiplier for every vertical frequency, including the origin.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {q k η : ℝ}

theorem wave_add (η x h : ℝ) : wave η (x+h) = wave η x * wave η h := by
  rw [wave,wave,wave,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem wave_sub (η x h : ℝ) : wave η x = wave η h * wave η (x-h) := by
  rw [← wave_add,add_sub_cancel]

theorem block_tendsto (hq : q ∈ Ioo (0:ℝ) 1) (v : ℝ) :
    Tendsto (fun k => block q k v) (𝓝 (0:ℝ)) (𝓝 (block q 0 v)) := by
  by_cases hv : v = 0
  · simp [block,Band.G,hv]
  have hp : Tendsto (fun k : ℝ => |k| ^ q * Band.L q 1 0) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun k : ℝ => |k| ^ q * Band.L q 1 0) 0 :=
      (continuous_abs.continuousAt.rpow_const (Or.inr hq.1.le)).mul continuousAt_const
    simpa [ContinuousAt,zero_rpow hq.1.ne'] using hc
  have hl : Tendsto (fun k => Band.L q |k| |v|) (𝓝 (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero (fun k => Band.L_nonneg hq _ _) (fun k => ?_) hp
    rw [← Band.L_at_zero hq (abs_nonneg k)]
    exact Band.L_anti hq _ le_rfl (abs_nonneg _)
  simpa [block,Band.G,hv] using hl.const_sub (Band.base q |v|)

private theorem decreasing_difference (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) {x y : ℝ}
    (hx : x ≠ 0) (hxy : |x| ≤ |y|) :
    ‖block q k x - block q k y‖ ≤ ‖block q 0 x - block q 0 y‖ := by
  have hx' := abs_pos.mpr hx
  have hy' := hx'.trans_le hxy
  unfold block
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (Band.G_anti hq |k| hx' hxy)),
    Real.norm_of_nonneg (sub_nonneg.mpr (Band.G_anti hq |(0:ℝ)| hx' hxy))]
  simp only [Band.G,ite_eq_right hx'.ne',ite_eq_right hy'.ne',abs_zero,Band.L_zero]
  linarith only [Band.L_anti hq |k| hx'.le hxy]

theorem diffBlock_domination (hq : q ∈ Ioo (0:ℝ) 1) (k h : ℝ) :
    ∀ᵐ v, ‖diffBlock q k h v‖ ≤ ‖diffBlock q 0 h v‖ := by
  filter_upwards [volume.ae_ne h,volume.ae_ne (0:ℝ)] with v hv hv'
  unfold diffBlock
  rcases le_total |v-h| |v| with hh | hh
  · exact decreasing_difference hq _ (sub_ne_zero.mpr hv) hh
  · rw [norm_sub_rev,norm_sub_rev (block q 0 _)]
    exact decreasing_difference hq _ hv' hh

/-- The plane symbol, in coordinates q = α - 1, with the explicit
zero-mode convention. -/
def multiplier (q k η : ℝ) : ℝ :=
  if k = 0 ∧ η = 0 then 0 else (k^2+η^2)^(-((1-q)/2))

theorem multiplier_mode (α : ℝ) (p : Mode) :
    multiplier (α-1) p.1 p.2 = symbol α p := by
  have hp : ((p.1:ℝ) = 0 ∧ (p.2:ℝ) = 0) ↔ p = 0 := by
    simp only [Int.cast_eq_zero]
    exact ⟨fun h => Prod.ext h.1 h.2, by rintro rfl; exact ⟨rfl,rfl⟩⟩
  simp only [multiplier,symbol,hp,show -((1-(α-1))/2) = -1+α/2 by ring]

theorem block_transform (hq : q ∈ Ioo (0:ℝ) 1) (hk : k ≠ 0) (η : ℝ) :
    (∫ v, wave η v * (block q k v:ℂ)) = (multiplier q k η:ℂ) := by
  rw [multiplier,ite_eq_right (fun e => hk e.1)]
  simpa only [block,add_sub_cancel_right,show -1+(q+1)/2 = -((1-q)/2) by ring] using
    vertical (α:=q+1) (by linarith only [hq.1]) (by linarith only [hq.2]) hk η

theorem block_transform_integrable (hq : q ∈ Ioo (0:ℝ) 1) (hk : k ≠ 0) (η : ℝ) :
    Integrable (fun v => wave η v * (block q k v:ℂ)) := by
  simpa only [block,add_sub_cancel_right] using
    vertical_integrable (α:=q+1) (by linarith only [hq.1]) (by linarith only [hq.2]) hk η

theorem block_translate (hq : q ∈ Ioo (0:ℝ) 1) (hk : k ≠ 0) (η h : ℝ) :
    Integrable (fun v => wave η v * (block q k (v-h):ℂ)) ∧
    (∫ v, wave η v * (block q k (v-h):ℂ)) = wave η h * (multiplier q k η:ℂ) := by
  let F := fun v => wave η v * (block q k v:ℂ)
  have he : (fun v => wave η v * (block q k (v-h):ℂ)) = fun v => wave η h * F (v-h) := by
    ext1 v
    rw [wave_sub η v h,mul_assoc]
  rw [he,integral_const_mul,integral_sub_right_eq_self F]
  exact ⟨((block_transform_integrable hq hk η).comp_sub_right h).const_mul _,by
    rw [show (∫ x, F x) = _ from block_transform hq hk η]⟩

private theorem diffBlock_transform_regular (hq : q ∈ Ioo (0:ℝ) 1) (hk : k ≠ 0) (η h : ℝ) :
    (∫ v, wave η v * (diffBlock q k h v:ℂ)) = (wave η h - 1) * (multiplier q k η:ℂ) := by
  simp only [diffBlock,Complex.ofReal_sub,mul_sub]
  rw [integral_sub (block_translate hq hk η h).1 (block_transform_integrable hq hk η),
    (block_translate hq hk η h).2,block_transform hq hk,sub_mul,one_mul]

private theorem diffBlock_symbol_tendsto (q η h : ℝ) :
    Tendsto (fun k => (wave η h - 1) * (multiplier q k η:ℂ)) (𝓝 (0:ℝ))
      (𝓝 ((wave η h - 1) * (multiplier q 0 η:ℂ))) := by
  by_cases he : η = 0
  · simp [he,wave]
  have hc : ContinuousAt (fun k : ℝ => (k^2+η^2)^(-((1-q)/2))) 0 := by
    exact (by fun_prop : ContinuousAt (fun k : ℝ => k^2+η^2) 0).rpow_const
      (Or.inl (by simpa using (sq_pos_of_ne_zero he).ne'))
  simpa [multiplier,he] using
    (hc.tendsto.ofReal.const_mul (wave η h - 1))

/-- The joint zero mode really is zero by cancellation, without any
interpretation of a divergent integral as zero. -/
theorem diffBlock_transform (hq : q ∈ Ioo (0:ℝ) 1) (η h : ℝ) :
    (∫ v, wave η v * (diffBlock q 0 h v:ℂ)) =
      (wave η h - 1) * (multiplier q 0 η:ℂ) := by
  let F := fun k v => wave η v * (diffBlock q k h v:ℂ)
  have hi : Tendsto (fun k => ∫ v, F k v) (𝓝[>] (0:ℝ)) (𝓝 (∫ v, F 0 v)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => ‖diffBlock q 0 h v‖) ?_ ?_ (diffBlock_integrable hq h).1.norm ?_
    · refine Eventually.of_forall fun k => ?_
      have hm : Measurable (diffBlock q k h) :=
        ((block_measurable hq k).comp (measurable_id.sub measurable_const)).sub (block_measurable hq k)
      unfold F wave
      fun_prop
    · refine Eventually.of_forall fun k => ?_
      filter_upwards [diffBlock_domination hq k h] with v hv
      simpa only [F,norm_mul,wave_norm,one_mul,Complex.norm_real] using hv
    · exact Eventually.of_forall fun v =>
        (((block_tendsto hq (v-h)).sub (block_tendsto hq v)).ofReal.const_mul
          (wave η v)).mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique hi
  refine ((diffBlock_symbol_tendsto q η h).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (diffBlock_transform_regular hq (mem_Ioi.mp hk).ne' η h).symm

end GsqgSingular.Riesz
