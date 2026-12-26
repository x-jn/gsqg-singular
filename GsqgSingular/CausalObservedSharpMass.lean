/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedSharpLower
public import GsqgSingular.CausalObservedTails

@[expose] public section

/-!
# A lower tail from circulation and the global second moment
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap.Sharp

open Scales Terminal LayerScale SmoothStability SmoothLimit StripLimit

variable {α b first c C c' C' r R A D t P : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

variable {l p₀ κ : ℝ} {Z : Field}

theorem large_area (hr : 0 < r) (hp : 6*r ≤ π) (hl : 1 ≤ l)
    (hz : Measurable Z) (hi : IntegrableOn Z cell)
    (hi₂ : IntegrableOn (fun x => Z x^2) cell)
    (hb : (∫ x in cell, Z x^2) ≤ r⁻¹)
    (h : 4*l*r^2 ≤ ∫ x in square r, Z x) :
    r^5 ≤ volume.real {x ∈ cell | 2*l < Z x} := by
  let F := {x ∈ cell | 2*l < Z x}
  have hF : MeasurableSet F := measurableSet_Icc.inter (measurableSet_lt measurable_const hz)
  have hF' : volume F ≠ ⊤ := measure_ne_top_of_subset
    (show F ⊆ cell from fun _ h => h.1) isCompact_Icc.measure_ne_top
  let g := F.indicator (fun _ => (r^3)⁻¹)
  have hg : Integrable g := (integrableOn_const (C := (r^3)⁻¹) hF').integrable_indicator hF
  have hg' (x) : 0 ≤ g x := indicator_nonneg (fun _ _ => by positivity) _
  have hs : square r ⊆ cell := fun _ hx => square_cell hr hp hx
  have hc : IntegrableOn (fun _ => 2*l) (square r) :=
    integrableOn_const (square_compact r).measure_ne_top
  have hc' := (hi₂.mono_set hs).const_mul (r^3)
  have hr₃ : 0 < r^3 := by positivity
  have hm : (∫ x in square r, Z x) ≤
      ∫ x in square r, (2*l + r^3 * Z x ^ 2 + g x) := by
    refine setIntegral_mono_on (hi.mono_set hs) ((hc.add hc').add hg.integrableOn)
      (square_compact r).measurableSet ?_
    intro x hx
    rcases le_or_gt (Z x) (2*l) with he|he
    · exact he.trans ((le_add_of_nonneg_right (mul_nonneg hr₃.le (sq_nonneg _))).trans
        (le_add_of_nonneg_right (hg' x)))
    have hxF : x ∈ F := ⟨hs hx,he⟩
    have he' : g x = (r^3)⁻¹ := indicator_of_mem hxF _
    have hy : Z x ≤ r^3 * Z x ^ 2 + (r^3)⁻¹ := by
      rw [← mul_le_mul_iff_right₀ hr₃,mul_add,mul_inv_cancel₀ hr₃.ne']
      linarith only [sq_nonneg (r^3 * Z x - 1),sq_nonneg (r^3 * Z x)]
    rw [he']
    linarith only [hy,hl]
  have hh : IntegrableOn (fun x => 2*l + r^3 * Z x ^ 2) (square r) := hc.add hc'
  rw [integral_add hh hg.integrableOn,integral_add hc hc',setIntegral_const,
    square_area hr,smul_eq_mul,integral_const_mul] at hm
  have heu := setIntegral_le_integral (s := square r) hg (Eventually.of_forall hg')
  rw [show g = F.indicator (fun _ => (r^3)⁻¹) from rfl,
    integral_indicator_const (μ := volume) _ hF,smul_eq_mul] at heu
  have h₁ : r^3 * (∫ x in square r, Z x ^ 2) ≤ r^2 := by
    have harea := setIntegral_mono_set hi₂ (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => hs hx)
    exact (mul_le_mul_of_nonneg_left (harea.trans hb) hr₃.le).trans_eq (by field_simp)
  have h₂ : r^2 ≤ volume.real F * (r^3)⁻¹ := by
    have hp' := le_mul_of_one_le_left (sq_nonneg r) hl
    unfold g at hm
    linarith only [h,hm,heu,hp',h₁]
  rw [← div_eq_mul_inv,le_div_iff₀ hr₃] at h₂
  exact (show r^5 = r^2 * r^3 by ring).le.trans h₂

def Mass (b : ℝ) (Z : Field) : Prop :=
  ∃ D > 0, ∃ κ > 0, ∀ᶠ i in atTop, ∀ l : ℝ, 1 ≤ l → l ≤ κ * H b (i+1) →
    Real.exp (-D * L b i) ≤ volume.real {x ∈ cell | 2*l < Z x}

theorem Lower.mass (h : Lower b P v) (hb : 0 < b)
    (hi : ∀ p : ℝ, 0 < p → IntegrableOn (fun x => |rotation (v P) x| ^ p) cell) :
    Mass b (rotation (v P)) := by
  obtain ⟨C,hC,κ,hκ,h⟩ := h
  have hz : Measurable (rotation (v P)) :=
    Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ (v P))
  have hzi : IntegrableOn (rotation (v P)) cell := by
    exact (hi 1 zero_lt_one).mono' hz.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp only [Real.rpow_one,Real.norm_eq_abs,le_refl])
  have hzi₂ : IntegrableOn (fun x => rotation (v P) x ^ 2) cell := by
    simpa only [Real.rpow_two,sq_abs] using hi 2 zero_lt_two
  have ht : Tendsto (fun i => (coreRadius b C i)⁻¹) atTop atTop := by
    simpa only [coreRadius,neg_mul,Real.exp_neg,inv_inv,Function.comp_def] using
      Real.tendsto_exp_atTop.comp ((tendsto_L hb).const_mul_atTop hC)
  refine ⟨5*C,by positivity,κ/4,by positivity,?_⟩
  filter_upwards [h,ht.eventually_ge_atTop (∫ x in cell, rotation (v P) x ^ 2),
    (core_limit hb hC).eventually (gt_mem_nhds (show 0 < π/6 by positivity))]
    with i hi h₂ hr
  intro l hl hl'
  have hπ : 6*coreRadius b C i ≤ π := by linarith only [show coreRadius b C i < π/6 from hr]
  have he : Real.exp (-(5*C) * L b i) = coreRadius b C i ^ 5 := by
    rw [coreRadius,← Real.exp_natCast_mul,Nat.cast_ofNat]
    congr 1
    ring
  rw [he]
  apply large_area (core_pos _ _ _) hπ hl hz hzi hzi₂ h₂
  exact (mul_le_mul_of_nonneg_right (by linarith only [hl'] : 4*l ≤ κ * H b (i+1))
    (sq_nonneg _)).trans hi

theorem Mass.tails (h : Mass b Z) (hb : 0 < b) :
    ∃ C > 0, (∀ᶠ l : ℝ in atTop, tailLevel C (3/5) l ≤
      volume.real {x ∈ cell | 2*l < Z x}) ∧
      ∃ᶠ l : ℝ in atTop, tailLevel C (12/25) l ≤ volume.real {x ∈ cell | 2*l < Z x} := by
  obtain ⟨D,hD,κ,hκ,h⟩ := h
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  let C := D*Real.exp (offset b κ)
  have hc {d l : ℝ} {i : ℕ} (hi : Real.log (L b i) ≤ offset b κ + d * √(Real.log l)) :
      tailLevel C d l ≤ Real.exp (-D * L b i) := by
    have hj := (Real.log_le_iff_le_exp (L_pos _ _)).mp hi
    rw [Real.exp_add] at hj
    rw [tailLevel,Real.exp_le_exp]
    unfold C
    linarith only [mul_le_mul_of_nonneg_left hj hD.le]
  refine ⟨C,by unfold C; positivity,?_,?_⟩
  · filter_upwards [eventually_ge_atTop (κ * H b k),eventually_ge_atTop 1] with l hl hl'
    have h₀ := (le_div_iff₀' hκ).mpr hl
    obtain ⟨i,hi,hi'⟩ := Turn.height_crossing hb ((one_le_H b k).trans h₀)
    have hki : k ≤ i := by
      by_contra! hlt
      exact hi'.not_ge (((H_strictMono hb).monotone hlt).trans h₀)
    exact (hc (log_scale_bound hκ hl' ((le_div_iff₀' hκ).mp hi))).trans
      (hk i hki _ hl' ((div_lt_iff₀' hκ).mp hi').le)
  rw [Filter.Frequently]
  intro he
  have ht := ((tendsto_H hb).const_mul_atTop hκ).comp (tendsto_add_atTop_nat 1)
  obtain ⟨i,hi,hlo,hu⟩ := ((eventually_ge_atTop k).and
    ((ht.eventually_ge_atTop 1).and (ht.eventually he))).exists
  apply hu
  refine (hc (i := i) ?_).trans (hk i hi _ hlo le_rfl)
  have hh := log_scale_bound hκ hlo (le_refl (κ * H b (i+1)))
  rw [log_L_succ] at hh
  have hn : 0 ≤ offset b κ := Real.sqrt_nonneg _
  linarith only [hh,hn]

end GsqgSingular.Causal.Observed.EndMap.Sharp
