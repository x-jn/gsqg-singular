/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitUniform

@[expose] public section

/-! # Uniform convergence of the spatial derivatives of the velocity -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

set_option maxHeartbeats 1200000

theorem uniform_vector_slab {T : ℝ} {V : ℕ → Velocity} {v : Velocity} (hT : 0 < T)
    (hV : ∀ n, ContDiffOn ℝ ∞ (V n).uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    (hc : ContinuousOn v.uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    (hp : TendstoUniformlyOn (fun n => (V n).uncurry) v.uncurry atTop
      (Icc 0 T ×ˢ (univ : Set Point)))
    (hb₁ : LocalBounds T (fun n t x => (V n t x).1))
    (hb₂ : LocalBounds T (fun n t x => (V n t x).2))
    {K : Set Point} (hK : IsCompact K) (hk : K ⊆ (range lattice)ᶜ) (m : ℕ) :
    TendstoUniformlyOn (fun n (z : ℝ × Point) => iteratedFDeriv ℝ m (V n z.1) z.2)
      (fun z : ℝ × Point => iteratedFDeriv ℝ m (v z.1) z.2)
      atTop (Icc 0 T ×ˢ K) := by
  have h₁ := uniform_slab (F := fun n t x => (V n t x).1) (f := fun t x => (v t x).1) hT (fun n => (hV n).fst)
    hc.fst (uniformContinuous_fst.comp_tendstoUniformlyOn hp) hb₁ hK hk m
  have h₂ := uniform_slab (F := fun n t x => (V n t x).2) (f := fun t x => (v t x).2) hT (fun n => (hV n).snd)
    hc.snd (uniformContinuous_snd.comp_tendstoUniformlyOn hp) hb₂ hK hk m
  have hσ (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (V n t) :=
    (hV n).comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
      (fun _ => ⟨ht,trivial⟩)
  have hs : VectorSmooth T v := SpatiallySmooth.pair
    (terminal_smooth hT (fun n t ht => (hσ n t (Ico_subset_Icc_self ht)).fst) hc.fst
      (fun t ht x => (hp.tendsto_at (show (t,x) ∈ Icc 0 T ×ˢ (univ : Set Point)
        from ⟨Ico_subset_Icc_self ht,trivial⟩)).fst_nhds) hb₁)
    (terminal_smooth hT (fun n t ht => (hσ n t (Ico_subset_Icc_self ht)).snd) hc.snd
      (fun t ht x => (hp.tendsto_at (show (t,x) ∈ Icc 0 T ×ˢ (univ : Set Point)
        from ⟨Ico_subset_Icc_self ht,trivial⟩)).snd_nhds) hb₂)
  let D := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin m => Point) ℝ ℝ
  have he (w : Point → Point) (x : Point) (hw : ContDiffAt ℝ ∞ w x) :
      iteratedFDeriv ℝ m w x = D (iteratedFDeriv ℝ m (fun y => (w y).1) x,
        iteratedFDeriv ℝ m (fun y => (w y).2) x) :=
    iteratedFDeriv_prodMk (f := fun y => (w y).1) (g := fun y => (w y).2)
      (i := m) hw.fst hw.snd (by simp)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h₁ ε hε,
    Metric.tendstoUniformlyOn_iff.mp h₂ ε hε] with n hn₁ hn₂ z hz
  rw [he _ _ (hs.1 z.1 hz.1 z.2 (hk hz.2)),
      he _ _ (hσ n z.1 hz.1).contDiffAt,D.isometry.dist_eq]
  exact max_lt (hn₁ z hz) (hn₂ z hz)

end GsqgSingular.OffCenter
