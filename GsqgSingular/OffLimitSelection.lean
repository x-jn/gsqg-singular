/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitScaled
public import GsqgSingular.OffExtract
public import GsqgSingular.CausalObservedModelsClose

@[expose] public section

/-! # Uniform approximation of a single singular orbit by smooth closed solutions -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

open SmoothStability SmoothLimit StripLimit Scales
open Causal.Observed.Diagonal

set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

private theorem mean_limit {g : ℕ → Smooth} {p : Smooth} (hg : Tendsto g atTop (𝓝 p)) :
    Tendsto (fun n => mean (g n).val) atTop (𝓝 (mean p.val)) := by
  have h : TendstoUniformly (fun n => (g n).val) p.val atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp ((continuous_onCell.tendsto p).comp hg) ε hε]
      with n hn x
    obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell x
    rw [p.regular.2 y k,(g n).regular.2 y k,dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (f := onCell (g n)) (g := onCell p) ⟨y,hy⟩).trans_lt hn
  have h₀ := SmoothTrace.fourier_uniform h p.regular.1.continuous
    (Eventually.of_forall fun n => (g n).regular.1.continuous) 0
  simpa only [Function.comp_def,FourierUnique.fourier_zero,Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp h₀

private def centered (p : Smooth) : Smooth :=
  ⟨center p.val,(centered_datum p.regular).regular⟩

private theorem centered_limit {g : ℕ → Smooth} {p : Smooth} (hg : Tendsto g atTop (𝓝 p)) :
    Tendsto (centered ∘ g) atTop (𝓝 (centered p)) := by
  apply tendsto_iff_jet.mpr
  intro w
  cases w with
  | nil =>
    have h : Continuous (ContinuousMap.const cell : ℝ → C(cell, ℝ)) := ContinuousMap.continuous_const'
    exact ((continuous_onCell.tendsto p).comp hg).sub
      ((h.tendsto (mean p.val)).comp (mean_limit hg))
  | cons b w =>
    have he (f : Smooth) : Spatial.diff b (centered f) = Spatial.diff b f := by
      refine Spatial.ext (funext fun y => ?_)
      change fderiv ℝ (fun x => f.val x - mean f.val) y (Spatial.dir b) =
        fderiv ℝ f.val y (Spatial.dir b)
      rw [fderiv_sub_const]
    simp only [Function.comp_apply,Spatial.jet_cons,he]
    simpa only [Spatial.jet_cons] using tendsto_iff_jet.mp hg (b :: w)

private theorem recenter_uniform {F : ℕ → Path} {G : Path} {S c : ℝ} {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 c))
    (h : TendstoUniformlyOn (fun n (z : ℝ × Point) => F n z.1 z.2 - c) G.uncurry atTop
      (Icc 0 S ×ˢ (univ : Set Point))) :
    TendstoUniformlyOn (fun n (z : ℝ × Point) => F n z.1 z.2 - d n) G.uncurry atTop
      (Icc 0 S ×ˢ (univ : Set Point)) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hd (ε/2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp h (ε/2) (half_pos hε)] with n hn h' z hz
  have he : dist (F n z.1 z.2 - c) (F n z.1 z.2 - d n) = dist (d n) c := by
    rw [Real.dist_eq,Real.dist_eq,sub_sub_sub_cancel_left]
  exact (dist_triangle _ (F n z.1 z.2 - c) _).trans_lt
    ((add_lt_add (h' z hz) (he.trans_lt hn)).trans_eq (add_halves ε))

/-- Each approximant has its own mean removed and solves the exact unforced
equation through the terminal time of the limiting solution. Convergence
in all spatial orders is asserted on compacta off the period lattice. -/
def SmoothApproximation (α S : ℝ) : Prop :=
  ∃ (p : Smooth) (χ : Path) (v : Velocity) (z : Field) (M : ℝ) (A B : ℝ → ℝ)
    (g : ℕ → Smooth) (F : ℕ → Path) (V : ℕ → Velocity),
    StrictPeak.Outcome α S p.val χ v z M A B ∧
    SpatiallySmooth S (closeScalar S χ z) ∧ VectorSmooth S v ∧
    Tendsto g atTop (𝓝 p) ∧
    (∀ n, Datum (g n).val ∧ Solves α (g n).val S (F n) (V n)) ∧
    TendstoUniformlyOn (fun n => (F n).uncurry) (closeScalar S χ z).uncurry atTop
      (Icc 0 S ×ˢ (univ : Set Point)) ∧
    TendstoUniformlyOn (fun n => (V n).uncurry) v.uncurry atTop
      (Icc 0 S ×ˢ (univ : Set Point)) ∧
    ∀ K : Set Point, IsCompact K → K ⊆ (range lattice)ᶜ → ∀ m : ℕ,
      TendstoUniformlyOn (fun n (w : ℝ × Point) => iteratedFDeriv ℝ m (F n w.1) w.2)
        (fun w : ℝ × Point => iteratedFDeriv ℝ m (closeScalar S χ z w.1) w.2)
        atTop (Icc 0 S ×ˢ K) ∧
      TendstoUniformlyOn (fun n (w : ℝ × Point) => iteratedFDeriv ℝ m (V n w.1) w.2)
        (fun w : ℝ × Point => iteratedFDeriv ℝ m (v w.1) w.2)
        atTop (Icc 0 S ×ˢ K)

/-- Retain the subsequence in the strict maximum argument. No new
subsequence is needed for the compact set, the derivative order or the
choice of scalar versus velocity. -/
theorem selected_solutions {α b : ℝ} (ha : 1 < α) (hu : α < 2) (h : Selected α b) :
    SmoothApproximation α (T b) := by
  obtain ⟨first,c,C,K,x,hstart,C',τ,θ,u,q,y,hb,hf,hc,hC,hC',ht,
    hs,he,hg,hw,hq,hj₄,hj,hcluster,hrec,_,hlim,hflow⟩ := h
  have hb' : 0 < b := lt_of_lt_of_le (by norm_num) hb
  obtain ⟨p,φ,χ,v,z,M,A,B,hφ,hp,_,o⟩ := StrictPeak.of_singular ha hu.le hb' hf hstart hlim
  have hpre := hrec.prefix_bounds ha hu hb hf hc hC' hs he hg hj₄ hcluster.2.1
  have hjets := hpre.local_estimates ha hu hs he hcluster.1
  obtain ⟨hscalar,hvector⟩ := OffCenter.extract ha hu hs hjets hφ hp o
  obtain ⟨h₀,h₁,h₂⟩ := hjets.fields
  have hclosed := scaled_rows ha hu hb' hf hs he hg hj hφ hp o h₀ h₁ h₂
  let g := (fun n => FiniteHistory.datum n (x n)) ∘ φ
  let G := closeScalar (T b) χ z
  have hcenter := recenter_uniform (F := θ ∘ φ) (G := G) (mean_limit hp) hclosed.1
  refine ⟨centered p,χ,v,z,M,A,B,centered ∘ g,fun n t y => θ (φ n) t y - mean (g n).val,u ∘ φ,
    o,hscalar,hvector,centered_limit hp,fun n => ⟨centered_datum (g n).regular,
      Shift.solves_sub_const (hs (φ n)) (mean (g n).val)⟩,
    hcenter,hclosed.2.1,?_⟩
  intro K hK hk m
  refine ⟨?_,(hclosed.2.2 K hK hk m).2⟩
  cases m with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ Point ℝ).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn
      (hcenter.mono (Set.prod_mono_right (subset_univ K)))
  | succ m =>
    simpa only [iteratedFDeriv_sub_const (Nat.succ_pos m)] using
      (hclosed.2.2 K hK hk (m+1)).1

end GsqgSingular.OffCenter
