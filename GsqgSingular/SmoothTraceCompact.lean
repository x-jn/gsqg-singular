/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SmoothTopology

@[expose] public section

/-!
# Uniform traces from spatial Hölder bounds and convergence of each mode

Every ultrafilter limit of the bounded fields is uniform on the periodic
lift by compactness of the cell. Fourier uniqueness makes all such limits
agree. This gives a trace without assuming convergence of a Fourier series
of the terminal field.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
namespace GsqgSingular.SmoothTrace

variable {X : Type*} {L : Filter X} {F : X → Field} {f : Field} {C β M : ℝ}

theorem envelope_bound (hf : Continuous f) (h : ∀ x ∈ cell, ‖f x‖ ≤ M) :
    Decay.envelope 0 f ≤ M := by
  have hi : (∫ x in cell, ‖f x‖) ≤ ∫ _ in cell, M :=
    setIntegral_mono_on (hf.norm.continuousOn.integrableOn_compact
      (show IsCompact cell from isCompact_Icc))
      (continuousOn_const.integrableOn_compact (show IsCompact cell from isCompact_Icc))
      (show MeasurableSet cell from measurableSet_Icc) h
  have hv : volume.real cell = (2 * π) ^ 2 := by
    rw [measureReal_def, cell, Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (sub_nonneg.mpr (neg_le_self Real.pi_pos.le))]
    ring
  rw [Decay.envelope]
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
  rw [setIntegral_const, hv, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

theorem fourier_uniform (h : TendstoUniformly F f L) (hf : Continuous f)
    (hc : ∀ᶠ i in L, Continuous (F i)) (k : Mode) :
    Tendsto (fun i => fourier (F i) k) L (𝓝 (fourier f k)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hc, Metric.tendstoUniformly_iff.mp h (ε/2) (half_pos hε)] with i hi he
  rw [dist_eq_norm, ← Parseval.fourier_sub hi hf]
  refine lt_of_le_of_lt ((Decay.norm_fourier_le _ _).trans
    (envelope_bound (hi.sub hf) ?_)) (half_lt_self hε)
  intro x _
  exact ((dist_eq_norm (F i x) (f x)).symm.trans_le
    ((dist_comm _ _).trans_le (he x).le))

private theorem holder_small (hβ : 0 < β) (C : ℝ) (x : Point) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, C * dist y x ^ β < ε := by
  have h : Continuous (fun y : Point => C * dist y x ^ β) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const fun _ => Or.inr hβ.le)
  exact h.continuousAt.eventually (gt_mem_nhds
    (by simpa only [dist_self, Real.zero_rpow hβ.ne', mul_zero] using hε :
      C * dist x x ^ β < ε))

theorem continuous_of_holder (hβ : 0 < β)
    (h : ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ β) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff'.mpr fun ε hε => ?_
  exact (holder_small hβ C x hε).mono fun y hy => (h y x).trans_lt hy

private theorem uniform_cell [L.NeBot] (hβ : 0 < β)
    (h : ∀ᶠ i in L, ∀ x y, dist (F i x) (F i y) ≤ C * dist x y ^ β)
    (hf : ∀ x, Tendsto (fun i => F i x) L (𝓝 (f x))) : TendstoUniformlyOn F f L cell := by
  have hb (x y : Point) : dist (f x) (f y) ≤ C * dist x y ^ β :=
    le_of_tendsto ((hf x).dist (hf y)) (h.mono fun _ hi => hi x y)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let P (A : Set Point) := ∀ᶠ i in L, ∀ y ∈ A, dist (f y) (F i y) < ε
  have hp : 0 < ε / 3 := by positivity
  apply (show IsCompact cell from isCompact_Icc).induction_on (p := P)
  · exact Eventually.of_forall fun _ _ hy => (notMem_empty _ hy).elim
  · exact fun _ _ hst hA => hA.mono fun _ hi y hy => hi y (hst hy)
  · intro a b ha hb'
    exact (ha.and hb').mono fun _ hi y hy => hy.elim (hi.1 y) (hi.2 y)
  · intro x _
    refine ⟨{y | C * dist y x ^ β < ε / 3},
      mem_nhdsWithin_of_mem_nhds (holder_small hβ C x hp), ?_⟩
    filter_upwards [h, Metric.tendsto_nhds.mp (hf x) _ hp] with i hi he
    intro y hy
    change C * dist y x ^ β < ε / 3 at hy
    have h₁ := (hb y x).trans_lt hy
    have h₂ := ((dist_comm _ _).trans_le (hi y x)).trans_lt hy
    rw [dist_comm] at he
    linarith only [h₁, h₂, he, dist_triangle (f y) (f x) (F i y),
      dist_triangle (f x) (F i x) (F i y)]

private theorem ultra_limit {U : Ultrafilter X} (hβ : 0 < β)
    (h : ∀ᶠ i in (U : Filter X), Periodic (F i) ∧ (∀ x, ‖F i x‖ ≤ M) ∧
      ∀ x y, dist (F i x) (F i y) ≤ C * dist x y ^ β) :
    ∃ f : Field, Continuous f ∧ Periodic f ∧ TendstoUniformly F f (U : Filter X) := by
  have hp (x : Point) : ∃ y, Tendsto (fun i => F i x) (U : Filter X) (𝓝 y) := by
    let e : X → ℝ := fun i => F i x
    have hmem : (Ultrafilter.map e U : Filter ℝ) ≤ 𝓟 (Metric.closedBall 0 M) := by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      exact h.mono fun i hi => by
        simpa only [mem_preimage, e, Metric.mem_closedBall, dist_zero_right] using hi.2.1 x
    obtain ⟨y, _, hy⟩ := (isCompact_closedBall (0:ℝ) M).ultrafilter_le_nhds _ hmem
    exact ⟨y, hy⟩
  choose f hf using hp
  have hper : Periodic f := by
    intro x k
    exact tendsto_nhds_unique (hf (x + lattice k))
      ((hf x).congr' (h.mono fun _ hi => (hi.1 x k).symm))
  have hh (x y : Point) : dist (f x) (f y) ≤ C * dist x y ^ β :=
    le_of_tendsto ((hf x).dist (hf y)) (h.mono fun _ hi => hi.2.2 x y)
  refine ⟨f, continuous_of_holder hβ hh, hper, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  have hcell := uniform_cell hβ (h.mono fun _ hi => hi.2.2) hf
  filter_upwards [h, Metric.tendstoUniformlyOn_iff.mp hcell ε hε] with i hi he
  intro x
  obtain ⟨y, hy, k, rfl⟩ := Quotient.exists_cell x
  rw [hi.1 y k, hper y k]
  exact he y hy

/-- Any family bounded in a positive Hölder norm, with limits of all
Fourier coefficients, has a unique uniform limit on the entire plane. -/
theorem uniform_of_fourier [L.NeBot] (hβ : 0 < β)
    (hc : ∀ᶠ i in L, Continuous (F i))
    (h : ∀ᶠ i in L, Periodic (F i) ∧ (∀ x, ‖F i x‖ ≤ M) ∧
      ∀ x y, dist (F i x) (F i y) ≤ C * dist x y ^ β)
    (hk : ∀ k, ∃ z, Tendsto (fun i => fourier (F i) k) L (𝓝 z)) :
    ∃ f : Field, Continuous f ∧ Periodic f ∧ TendstoUniformly F f L := by
  let V := Ultrafilter.of L
  have hv : (V : Filter X) ≤ L := Ultrafilter.of_le L
  obtain ⟨f, hf, pf, hF⟩ := ultra_limit hβ (h.filter_mono hv)
  refine ⟨f, hf, pf, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  refine Filter.mem_iff_ultrafilter.mpr fun U hu => ?_
  obtain ⟨g, hg, pg, hG⟩ := ultra_limit hβ (h.filter_mono hu)
  have he : g = f := by
    refine FourierUnique.fourier_injective hg hf pg pf fun k => ?_
    obtain ⟨z, hz⟩ := hk k
    exact (tendsto_nhds_unique (fourier_uniform hG hg (hc.filter_mono hu) k)
      (hz.mono_left hu)).trans ((tendsto_nhds_unique
        (fourier_uniform hF hf (hc.filter_mono hv) k) (hz.mono_left hv)).symm)
  rw [he] at hG
  exact Metric.tendstoUniformly_iff.mp hG _ hε

end GsqgSingular.SmoothTrace
