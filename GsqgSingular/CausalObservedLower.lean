/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedCirculation
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# The lower circulation estimate for the same terminal velocity

The spatial majorant for this step is allowed to depend on the
fixed observation square. The order of limits is first the number
of layers, then time, and finally the square index.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap

open Scales Terminal LayerScale SmoothStability SmoothLimit StripLimit

variable {α b first c C c' C' r R A D t P : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

theorem square_bound (hA : 0 < A) {w : Point → Point}
    (h : LocalCost b A D i w) (hp : 6 * tube b i ≤ π)
    {x : Point} (hx : x ∈ square (tube b i)) :
    |rotation w x| ≤ 2 * control b A D i := by
  have hr := (square_norm (tube_pos _ _) hx).1
  rw [← projection_norm (square_cell (tube_pos _ _) hp hx)] at hr
  refine (Shear.curl_le (fderiv ℝ w x)).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  apply norm_fderiv_le_of_lip' ℝ (control_pos b hA D i).le
  filter_upwards [closedBall_mem_nhds x (tube_pos b i)] with y hy
  simpa only [dist_eq_norm] using h x hr y hy x (mem_closedBall_self (tube_pos b i).le)

theorem square_pass {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {F : ι → Point → Point} {V : Point → Point} {Z : ℝ}
    (hA : 0 < A) (hp : 6 * tube b i ≤ π)
    (hcost : ∀ᶠ n in l, LocalCost b A D i (F n))
    (hl : ∀ x ∈ square (tube b i),
      Tendsto (fun n => fderiv ℝ (F n) x) l (𝓝 (fderiv ℝ V x)))
    (hz : ∀ᶠ n in l, Z ≤ ∫ x in square (tube b i), rotation (F n) x) :
    Z ≤ ∫ x in square (tube b i), rotation V x := by
  refine ge_of_tendsto ?_ hz
  have hs := (square_compact (tube b i)).measurableSet
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun n => rotation (F n)) (f := rotation V)
    (fun _ => 2 * control b A D i) ?_ ?_
    (integrableOn_const (square_compact _).measure_ne_top) ?_
  · exact Eventually.of_forall fun n =>
      (Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ (F n))).aestronglyMeasurable
  · filter_upwards [hcost] with n hn
    filter_upwards [ae_restrict_mem hs] with x hx
    exact square_bound hA hn hp hx
  filter_upwards [ae_restrict_mem hs] with x hx
  exact Shear.continuous_curl.continuousAt.tendsto.comp (hl x hx)

theorem lower (ha : 1 < α) (hu : α < 2) (hb : 1 ≤ b) (hf : 0 < first)
    (hC : 0 < C) (hc' : 0 < c') (hC' : 0 < C') (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c' C' n (g n)) (hw : ∀ n, EndStretch b c C A n (g n))
    (hq : Geometry b first (1/2) 3 g q)
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hcl : Sparse b q) (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b))
    (henv : Envelope b (T b) v) (hcurv : Curvature (T b) v)
    (hv : TendstoUniformly v (v (T b)) (𝓝[<] (T b))) : Lower b (T b) v := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨κ,hκ,hr⟩ := average_finite ha hu hb' hf hC hC' hA hs he hg hw hq hj
  obtain ⟨U,hU,D,_,hd⟩ := finite_cost ha hu hb hf hc' hs he hg hj hcl
  obtain ⟨V,hV,E,_,he'⟩ := henv
  have hD (t) (ht : t ∈ Ico 0 (T b)) : Differentiable ℝ (v t) := by
    obtain ⟨S,hts,hst⟩ := exists_between ht.2
    have hp := ht.1.trans_lt hts
    have hsol := hm.solves S hp
      (((ENNReal.ofReal_lt_ofReal_iff (T_pos b)).mpr hst).trans_eq hl.symm)
    exact (EnergyUnique.velocity_slice hsol ⟨ht.1,hts.le⟩).differentiable one_ne_zero
  refine ⟨κ,hκ,?_⟩
  filter_upwards [hr,hd,he',(tube_limit hb').eventually
    (gt_mem_nhds (show 0 < π/6 by positivity))] with i hi hdi hei hπ
  have hp : 6 * tube b i ≤ π := by linarith only [show tube b i < π/6 from hπ]
  have ht : ∀ᶠ t in 𝓝[<] (T b), t ∈ Ico 0 (T b) := Ico_mem_nhdsLT (T_pos b)
  refine square_pass (F := v) (l := 𝓝[<] (T b)) (D := E) hV hp
    (ht.mono hei) ?_ ?_
  · exact fun x hx => (hcurv.at_point (T_pos b) hv hD
      (square_off (tube_pos b i) hp hx)).2
  filter_upwards [ht,hi] with t ht' hit
  exact square_pass (F := fun n => u (φ n) t) (l := atTop) (D := D) hU hp
    (Eventually.of_forall fun n => hdi (φ n) _ (Ico_subset_Icc_self ht'))
    (fun x _ => gradient_limit ha hu.le hs hc hm hl ht' x)
    ((hφ.tendsto_atTop.eventually_ge_atTop i).mono fun n hn => hit _ hn)

end GsqgSingular.Causal.Observed.EndMap
