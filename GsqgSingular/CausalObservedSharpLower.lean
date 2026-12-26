/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedSharpSquare
public import GsqgSingular.CausalObservedSpatial

@[expose] public section

/-!
# Signed terminal averages on exponentially small observation squares
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap.Sharp

open Scales Terminal LayerScale SmoothStability SmoothLimit StripLimit

variable {α b first c C c' C' r R A D t P : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

open StrictPeak

def Lower (b S : ℝ) (v : Velocity) : Prop :=
  ∃ C > 0, ∃ κ > 0, ∀ᶠ i : ℕ in atTop,
    κ * H b (i+1) * coreRadius b C i ^ 2 ≤
      ∫ x in square (coreRadius b C i), rotation (v S) x

theorem Lower.scale {a S : ℝ} (ha : 0 < a) (he : a*P = S) (h : Lower b S v) :
    Lower b P (fun t => a • v (a*t)) := by
  obtain ⟨C,hC,κ,hκ,h⟩ := h
  refine ⟨C,hC,a*κ,mul_pos ha hκ,?_⟩
  filter_upwards [h] with i hi
  have hh : rotation (a • v (a*P)) = fun y => a * rotation (v S) y := by
    rw [he]
    funext y
    unfold rotation
    rw [fderiv_const_smul_field]
    exact Shear.curl_smul a _
  rw [hh,integral_const_mul,mul_assoc a,mul_assoc a]
  exact mul_le_mul_of_nonneg_left hi ha.le

theorem square_bound (hA : 0 < A) {w : Point → Point}
    (h : LocalCost b A D i w) (hr : tube b i ≤ r) (hp : 6*r ≤ π)
    {x : Point} (hx : x ∈ square r) :
    |rotation w x| ≤ 2 * control b A D i := by
  have hr' := (tube_pos b i).trans_le hr
  exact (Shear.curl_le (fderiv ℝ w x)).trans (mul_le_mul_of_nonneg_left
    (h.gradient hA x (square_cell hr' hp hx)
      ((mul_le_mul_of_nonneg_left hr (by norm_num)).trans (square_norm hr' hx).1)) zero_le_two)

theorem square_pass {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {F : ι → Point → Point} {V : Point → Point} {Z : ℝ}
    (hA : 0 < A) (hr : tube b i ≤ r) (hp : 6*r ≤ π)
    (hcost : ∀ᶠ n in l, LocalCost b A D i (F n))
    (hl : ∀ x ∈ square r, Tendsto (fun n => fderiv ℝ (F n) x) l (𝓝 (fderiv ℝ V x)))
    (hz : ∀ᶠ n in l, Z ≤ ∫ x in square r, rotation (F n) x) :
    Z ≤ ∫ x in square r, rotation V x := by
  refine ge_of_tendsto ?_ hz
  have hs := (square_compact r).measurableSet
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun n => rotation (F n)) (f := rotation V)
    (fun _ => 2 * control b A D i) ?_ ?_
    (integrableOn_const (square_compact _).measure_ne_top) ?_
  · exact Eventually.of_forall fun n =>
      (Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ (F n))).aestronglyMeasurable
  · filter_upwards [hcost] with n hn
    filter_upwards [ae_restrict_mem hs] with x hx
    exact square_bound hA hn hr hp hx
  filter_upwards [ae_restrict_mem hs] with x hx
  exact Shear.continuous_curl.continuousAt.tendsto.comp (hl x hx)

variable {z : Field} {M : ℝ} {B F : ℝ → ℝ}

theorem lower (ha : 1 < α) (hu : α < 2) (hb : 1 ≤ b) (hf : 0 < first)
    (hC : 0 < C) (hc' : 0 < c') (hC' : 0 < C') (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c' C' n (g n)) (hw : ∀ n, EndStretch b c C A n (g n))
    (hq : Geometry b first (1/2) 3 g q)
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hcl : Sparse b q) (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (o : Outcome α (T b) (center p.val) χ v z M B F)
    (henv : Envelope b (T b) v) (hcurv : Curvature (T b) v) : Lower b (T b) v := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨κ,hκ,hr⟩ := average_row ha hu hb' hf hC hc' hC' hA hs he hg hw hq hj
  obtain ⟨U,hU,D,_,hd⟩ := finite_cost ha hu hb hf hc' hs he hg hj hcl
  obtain ⟨V,hV,E,_,he'⟩ := henv
  have hR : 0 < C'+1 := by positivity
  refine ⟨C'+1,hR,κ,hκ,?_⟩
  filter_upwards [hr,(tendsto_add_atTop_nat 1).eventually hd,
    (tendsto_add_atTop_nat 1).eventually he',large_radius hb' hc' (C'+1),
    (core_limit hb' hR).eventually (gt_mem_nhds (show 0 < π/6 by positivity))]
    with i hi hdi hei hl hπ
  have hp : 6 * coreRadius b (C'+1) i ≤ π := by
    linarith only [show coreRadius b (C'+1) i < π/6 from hπ]
  have ht : ∀ᶠ t in 𝓝[<] (T b), t ∈ Ico 0 (T b) := Ico_mem_nhdsLT (T_pos b)
  refine square_pass (F := v) (l := 𝓝[<] (T b)) (D := E) hV hl.2 hp
    (ht.mono hei) ?_ ?_
  · exact fun x hx => (hcurv.at_point (T_pos b) o.velocity.2.2.2.2.2.2.1
      (fun _ ht' => (velocity_regular o ht').differentiable one_ne_zero)
      (square_off (core_pos _ _ _) hp hx)).2
  filter_upwards [ht,hi] with t ht' hit
  exact square_pass (F := fun n => u (φ n) t) (l := atTop) (D := D) hU hl.2 hp
    (Eventually.of_forall fun n => hdi (φ n) _ (Ico_subset_Icc_self ht'))
    (fun x _ => gradient_limit ha hu.le hs hc o.maximal o.blowup.2.2.1 ht' x)
    ((hφ.tendsto_atTop.eventually_ge_atTop (i+1)).mono fun n hn => hit _ hn)

theorem samples (hb : 0 < b)
    {f₀ : Field} (o : Outcome α P f₀ χ v z M B F)
    (hc : Curvature P v) (he : Envelope b P v) (hl : Lower b P v) :
    ∃ C > 0, ∃ K > 0, ∀ᶠ i in atTop, ∃ x ∈ square (coreRadius b C i),
      K * H b (i+1) * ‖x‖ < dist (v P x) (v P 0) := by
  have hP := o.blowup.2.1
  have hv := o.velocity.2.2.2.2.2.2.1
  obtain ⟨C,hC,κ,hκ,h⟩ := hl
  obtain ⟨U,hU,D,_,hD⟩ := closed_cost he hP hv
  refine ⟨C,hC,κ/48,by positivity,?_⟩
  filter_upwards [h,(tendsto_add_atTop_nat 1).eventually hD,large_radius hb zero_lt_one C,
    (core_limit hb hC).eventually (gt_mem_nhds (show 0 < π/6 by positivity))]
    with i hi hcost hlarge hr
  have ht := core_pos b C i
  have hp : 6*coreRadius b C i ≤ π := by linarith only [show coreRadius b C i < π/6 from hr]
  have hf (x) (hx : x ∈ square (coreRadius b C i)) : DifferentiableAt ℝ (v P) x :=
    (hc.at_point hP hv (fun _ ht => (velocity_regular o ht).differentiable one_ne_zero)
      (square_off ht hp hx)).1
  have hi' : IntegrableOn (rotation (v P)) (square (coreRadius b C i)) := by
    refine (integrableOn_const (C := 2*control b U D (i+1)) (square_compact _).measure_ne_top).mono'
      (Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ (v P))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (square_compact (coreRadius b C i)).measurableSet] with x hx
    exact square_bound hU (hcost P (right_mem_Icc.mpr hP.le)) hlarge.2 hp hx
  have h0 : v P 0 = 0 := by
    have h₀ := (o.symmetry _ (right_mem_Icc.mpr hP.le)).2 (0 : Point)
    rw [neg_zero] at h₀
    exact (self_eq_neg.mp h₀)
  by_contra! Hx
  have hh (x) (hx : x ∈ square (coreRadius b C i)) :
      ‖v P x‖ ≤ κ/48 * H b (i+1) * (6*coreRadius b C i) := by
    have hy := Hx x hx
    rw [h0,dist_zero_right] at hy
    exact hy.trans (mul_le_mul_of_nonneg_left (square_norm ht hx).2
      (mul_nonneg (by positivity) (H_pos _ _).le))
  have hl' := local_circulation ht (o.velocity.face_continuous hP) hf hi' hh
  linarith only [hi,(abs_le.mp hl').2,
    mul_pos (mul_pos hκ (H_pos b (i+1))) (sq_pos_of_pos ht)]

end GsqgSingular.Causal.Observed.EndMap.Sharp
