/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileFreeStretch
public import GsqgSingular.FirstProfileTorus
public import GsqgSingular.Rescale
public import GsqgSingular.DatumScale
public import GsqgSingular.Conservation

@[expose] public section

/-!
# Normalization of the unforced first strip to the unit interval

The time and amplitude factors cancel in the terminal flow map.
The initial cells are so thin that even after this normalization
the gradients on the full time interval tend to zero.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter TorusFlow Scales FirstScale Synthesis MeasureTheory
open scoped Real Topology

variable {α S δ f b M γ : ℝ} {q : Field} {g θ : Path} {u : Velocity}
  {v : FrameChain.WaveBounds} {J : ℕ → ℝ}

theorem to_unit (h : Solves α q S θ u) :
    Solves α (S • q) 1 (fun t => S • θ (S*t)) (fun t => S • u (S*t)) := by
  simpa only [div_self h.positive.ne'] using Rescale.solves h.positive h

theorem unit_maps (hS : 0 < S) : MapsTo (fun r => S*r) (Icc 0 1) (Icc 0 S) := by
  simpa only [div_self hS.ne'] using Rescale.maps_interval hS S

theorem terminal_flow (h : Solves α q S θ u) :
    ⇑(TorusFlow.flow (of_solves (to_unit h)) (start (of_solves (to_unit h)))
      ⟨1,right_mem_Icc.mpr zero_le_one⟩) =
    ⇑(TorusFlow.flow (of_solves h) (start (of_solves h))
      ⟨S,right_mem_Icc.mpr h.positive.le⟩) := by
  funext x
  let X := tracePath (of_solves h) (start (of_solves h)) x
  let Y := tracePath (of_solves (to_unit h)) (start (of_solves (to_unit h))) x
  have hX : Trajectory 1 (fun t => S • u (S*t)) (fun t => X (S*t)) := by
    intro t ht
    have ht' : HasDerivWithinAt (fun r => S*r) S (Icc 0 1) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul S).hasDerivWithinAt
    exact (trace_solves (of_solves h) (start (of_solves h)) x _
      (unit_maps h.positive ht)).scomp t ht' (unit_maps h.positive)
  have he : Y 0 = X (S*0) := by
    rw [mul_zero]
    exact (TorusFlow.trace_start (of_solves (to_unit h)) (start (of_solves (to_unit h))) x).trans
      (TorusFlow.trace_start (of_solves h) (start (of_solves h)) x).symm
  have hy : Y 1 = X (S*1) := trajectory_unique (of_solves (to_unit h))
    (left_mem_Icc.mpr zero_le_one)
    (trace_solves (of_solves (to_unit h)) (start (of_solves (to_unit h))) x)
    hX he (right_mem_Icc.mpr zero_le_one)
  rw [mul_one] at hy
  exact hy

theorem terminal_stretch (h : Solves α q S θ u) :
    horizontalLength (to_unit h) ⟨1,right_mem_Icc.mpr zero_le_one⟩ =
    horizontalLength h ⟨S,right_mem_Icc.mpr h.positive.le⟩ := by
  unfold horizontalLength
  rw [terminal_flow h]

theorem State.centered_gradient (hδ : 0 < δ)
    (H : State α b δ f γ M v J 0 g) {t : ℝ} (ht : t ∈ Icc 0 (T b)) (x : Point) :
    ‖fderiv ℝ (centeredPath α δ g t) x‖ ≤ δ^(α-1) * M := by
  have hd : 0 < δ^α := Real.rpow_pos_of_pos hδ α
  unfold centeredPath
  rw [fderiv_sub_const,fderiv_const_smul_field,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.first_derivative ht x)
    (Real.rpow_pos_of_pos hδ (α-1)).le)
  rw [← mul_assoc,Real.rpow_sub_one hδ.ne',div_mul_cancel₀ _ hδ.ne']

theorem State.centered_size (hδ : 0 < δ) (H : State α b δ f γ M v J 0 g)
    {t : ℝ} (ht : t ∈ Icc 0 (T b)) (x : Point) :
    |centeredPath α δ g t x| ≤ δ^α := by
  let d := δ^α
  have hd : 0 < d := Real.rpow_pos_of_pos hδ _
  have hr (r : ℝ) (hr : r ∈ Icc 0 (T b)) (x : Point) : (d • g r) x ∈ Icc 0 d :=
    ⟨mul_nonneg hd.le (H.range r hr x).1,
      mul_le_of_le_one_right hd.le (H.range r hr x).2⟩
  have h₀ := left_mem_Icc.mpr (T_pos b).le
  have hfi : IntegrableOn (d • g 0) cell :=
    (GlobalEnergy.smul_reg (H.regular 0 h₀) d).1.continuous.continuousOn.integrableOn_compact
      (show IsCompact cell from isCompact_Icc)
  have hci : IntegrableOn (fun _ : Point => d) cell :=
    (continuous_const (y := d)).continuousOn.integrableOn_compact
      (show IsCompact cell from isCompact_Icc)
  have hpos : 0 ≤ mean (d • g 0) := mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (integral_nonneg (fun y => (hr 0 h₀ y).1))
  have hc : mean (fun _ => d) = d := by
    apply Complex.ofReal_injective
    rw [← FourierUnique.fourier_zero,fourier_constant_zero]
  have hle : mean (d • g 0) ≤ d :=
    (show mean (d • g 0) ≤ mean (fun _ => d) from
      mul_le_mul_of_nonneg_left (integral_mono hfi hci (fun y => (hr 0 h₀ y).2))
        (inv_nonneg.mpr (sq_nonneg _))).trans_eq hc
  change |(d • g t) x - mean (d • g 0)| ≤ d
  exact abs_le.mpr ⟨by linarith only [hle,(hr t ht x).1],
    by linarith only [hpos,(hr t ht x).2]⟩


theorem period_small (ha : 1 < α) {H : ℝ} (hf : 0 < f) (hh : f ≤ H)
    (hl : 1 ≤ L b 0) :
    T b * (width α (L b 0) f)^(α-1) ≤ H^(α-1) / L b 0 := by
  have hp := L_pos b 0
  have hn : (0:ℝ) ≤ periodLoss α := by unfold periodLoss; positivity
  have hh' := hf.trans_le hh
  have he : L b 0 ^ 41 ≤ L b 0 ^ (3 * periodLoss α + 500) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num; linarith)
  have hq : (width α (L b 0) f)^(α-1) ≤ H^(α-1) / L b 0 ^ 41 :=
    (reciprocal_period_q ha hp hf hh).trans
      (div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hh' _).le (pow_pos hp _) he)
  refine (mul_le_mul_of_nonneg_left hq (T_pos b).le).trans_eq ?_
  rw [T]
  field_simp

theorem State.unit_small (ha : 1 < α) {H : ℝ}
    (hf : 0 < f) (hh : f ≤ H) (hδ : 0 < δ) (hd : δ ≤ 1)
    (he : δ = width α (L b 0) f) (hl : 1 ≤ L b 0) (hM : 0 ≤ M)
    (Q : State α b δ f γ M v J 0 g) {t : ℝ} (ht : t ∈ Icc 0 1) (x : Point) :
    |(T b • centeredPath α δ g (T b*t)) x| +
      ‖fderiv ℝ (T b • centeredPath α δ g (T b*t)) x‖ ≤
      H^(α-1) * (1+M) / L b 0 := by
  have hp := T_pos b
  have hs := unit_maps hp ht
  have h₀ : |centeredPath α δ g (T b*t) x| ≤ δ^(α-1) :=
    (Q.centered_size hδ hs x).trans
      (Real.rpow_le_rpow_of_exponent_ge hδ hd (by linarith))
  have h₁ := Q.centered_gradient hδ hs x
  have hv : T b * δ^(α-1) ≤ H^(α-1) / L b 0 := by
    rw [he]
    exact period_small ha hf hh hl
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hp,fderiv_const_smul_field,
    Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hp,← mul_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) hp.le).trans ?_
  calc
    _ = T b * δ^(α-1) * (1+M) := by ring
    _ ≤ H^(α-1) / L b 0 * (1+M) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by ring

end GsqgSingular.FirstProfile
