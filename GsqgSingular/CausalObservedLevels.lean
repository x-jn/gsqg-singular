/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedSpatial

@[expose] public section

/-!
# Lower spatial distribution from the terminal circulation
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real
namespace GsqgSingular.Causal.Observed.EndMap

open Scales Terminal

variable {b P p E K r l A D : ℝ} {v : Velocity} {V : Point → Point}
  {i : ℕ} {Z : Field}

theorem large_area (hr : 0 < r) (hp : 6*r ≤ π) (hl : 1 ≤ l)
    (hz : Measurable Z) (hb : ∀ x ∈ square r, |Z x| ≤ 2*r⁻¹)
    (h : 4*l*r^2 ≤ ∫ x in square r, Z x) :
    r^3 ≤ volume.real {x ∈ cell | 2*l < Z x} := by
  let F := {x ∈ cell | 2*l < Z x}
  have hF : MeasurableSet F := measurableSet_Icc.inter (measurableSet_lt measurable_const hz)
  have hF' : volume F ≠ ⊤ := measure_ne_top_of_subset
    (show F ⊆ cell from fun _ h => h.1) isCompact_Icc.measure_ne_top
  let g := F.indicator (fun _ => 2*r⁻¹)
  have hg : Integrable g := (integrableOn_const (C := 2*r⁻¹) hF').integrable_indicator hF
  have hg' (x) : 0 ≤ g x := indicator_nonneg (fun _ _ => by positivity) _
  have hi : IntegrableOn Z (square r) := by
    refine (integrableOn_const (C := 2*r⁻¹) (square_compact r).measure_ne_top).mono'
      hz.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (square_compact r).measurableSet] with x hx
    exact hb x hx
  have hc : IntegrableOn (fun _ => 2*l) (square r) :=
    integrableOn_const (square_compact r).measure_ne_top
  have hm : (∫ x in square r, Z x) ≤
      ∫ x in square r, (2*l + g x) := by
    refine setIntegral_mono_on hi (hc.add hg.integrableOn) (square_compact r).measurableSet ?_
    intro x hx
    rcases le_or_gt (Z x) (2*l) with he|he
    · exact he.trans (le_add_of_nonneg_right (hg' x))
    have hxF : x ∈ F := ⟨square_cell hr hp hx,he⟩
    have he' : g x = 2*r⁻¹ := indicator_of_mem hxF _
    rw [he']
    exact ((le_abs_self _).trans (hb x hx)).trans (le_add_of_nonneg_left (by linarith))
  rw [integral_add hc hg.integrableOn,setIntegral_const,square_area hr,smul_eq_mul] at hm
  have hg'' := setIntegral_le_integral (s := square r) hg (Eventually.of_forall hg')
  rw [show g = F.indicator (fun _ => 2*r⁻¹) from rfl,
    integral_indicator_const (μ := volume) _ hF,smul_eq_mul] at hg''
  have h₀ : r^2 ≤ volume.real F * r⁻¹ := by
    have hp := le_mul_of_one_le_left (sq_nonneg r) hl
    unfold g at hm
    linarith only [h,hm,hg'',hp]
  rw [← div_eq_mul_inv,le_div_iff₀ hr] at h₀
  exact (pow_succ r 2).le.trans h₀

theorem control_below (hb : 0 < b) (hA : 0 < A) (D : ℝ) :
    ∀ᶠ i in atTop, control b A D i ≤ (tube b i)⁻¹ := by
  have hp : (0:ℝ) < 9/10 := by norm_num
  have h := ((Subexponential.const hb hp hA).mul
    ((Subexponential.scale_Q hb hp 1).rpow D)).eventually_le
      (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [h] with i hi
  rw [tube,neg_mul,Real.exp_neg,inv_inv]
  exact hi

theorem cube_bound (hl : 1 ≤ Real.log l)
    (hi : 1 ≤ i) (h : H b i ≤ l^2) :
    Real.exp (-Real.exp (4 * √(Real.log l))) ≤ tube b (i+1)^3 := by
  have hlog := Real.log_le_log (Q_pos _ _) ((Q_le_H b hi).trans h)
  rw [log_Q,Real.log_pow,Nat.cast_ofNat] at hlog
  have hv : 1 ≤ √(Real.log l) := Real.one_le_sqrt.mpr hl
  have hsmall : Real.log (L b i) ≤ 2 * √(Real.log l) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hl)]
    linarith
  have hL : L b (i+1) ^ (9/10:ℝ) ≤ Real.exp (3 * √(Real.log l)) := by
    rw [Real.rpow_def_of_pos (L_pos _ _),log_L_succ,Real.exp_le_exp]
    linarith
  have he := Real.add_one_le_exp (√(Real.log l))
  have ha : (3/2:ℝ) * (L b (i+1) ^ (9/10:ℝ)) ≤ Real.exp (4 * √(Real.log l)) := by
    rw [show 4 * √(Real.log l) = √(Real.log l) + 3 * √(Real.log l) by ring,Real.exp_add]
    exact mul_le_mul (by linarith) hL (Real.rpow_nonneg (L_pos _ _).le _) (Real.exp_pos _).le
  rw [tube,← Real.exp_natCast_mul,Real.exp_le_exp,Nat.cast_ofNat]
  linarith only [ha]

theorem lower_distribution (hb : 0 < b) (h : Envelope b P v)
    (hP : 0 < P) (hv : TendstoUniformly v (v P) (𝓝[<] P)) (hz : Lower b P v) :
    ∀ᶠ l : ℝ in atTop, Real.exp (-Real.exp (4 * √(Real.log l))) ≤
      volume.real {x ∈ cell | 2*l < rotation (v P) x} := by
  obtain ⟨A,hA,D,_,hc⟩ := closed_cost h hP hv
  obtain ⟨κ,hκ,hm⟩ := hz
  let K := max 1 (4/κ)
  have h₁ : 1 ≤ K := le_max_left _ _
  have h₂ : 4 ≤ K * κ := (div_le_iff₀ hκ).mp (le_max_right _ _)
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (hc.and (hm.and ((control_below hb hA D).and ((tube_limit hb).eventually
      (gt_mem_nhds (show 0 < π/6 by positivity))))))
  filter_upwards [eventually_ge_atTop (H b (k+1)),eventually_ge_atTop K,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with l hl hK hlog
  have hl' := (one_le_H b (k+1)).trans hl
  have hp := zero_lt_one.trans_le hl'
  have hlK := le_mul_of_one_le_left hp.le h₁
  obtain ⟨i,hi,hil⟩ := Turn.height_crossing hb (hl'.trans hlK)
  have hki : k+1 ≤ i := by
    by_contra! hlt
    exact hil.not_ge (((H_strictMono hb).monotone hlt).trans (hl.trans hlK))
  have hπ : 6 * tube b (i+1) ≤ π := by
    linarith only [show tube b (i+1) < π/6 from (hk (i+1) (by omega)).2.2.2]
  obtain ⟨hc',hm',hu,_⟩ := hk (i+1) (by omega)
  refine (cube_bound hlog (by omega : 1 ≤ i)
    (hi.trans ((mul_le_mul_of_nonneg_right hK hp.le).trans_eq (sq _).symm))).trans ?_
  refine large_area (tube_pos _ _) hπ hl'
    (Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ (v P))) ?_ ?_
  · intro x hx
    exact (square_bound hA (hc' P (right_mem_Icc.mpr hP.le)) hπ hx).trans
      (mul_le_mul_of_nonneg_left hu zero_le_two)
  refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans hm'
  linarith only [mul_le_mul_of_nonneg_right h₂ hp.le,mul_le_mul_of_nonneg_left hil.le hκ.le]

end GsqgSingular.Causal.Observed.EndMap
