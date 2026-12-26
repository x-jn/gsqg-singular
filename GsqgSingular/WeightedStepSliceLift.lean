/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSliceReal
public import GsqgSingular.Horizontal.GraphContinuous

@[expose] public section

/-!
# Raising the vertical order and estimating all horizontal derivatives

A lift changes the vertical coordinate space, with no change of
the physical graph. Differences are estimated with the moments of
the lifted coefficients.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Horizontal.VerticalJet
open Horizontal (value value_sub)
open Horizontal.Capped (Grid phase)
open scoped ContDiff ComplexConjugate Topology

variable {ε K x y α : ℝ} {φ : ℝ → ℝ} {M m a b : ℕ} {G : Grid}
    {A A' : ℤ → Jet (domain ε) M}
    {B B' : ℤ → Jet (domain ε) m}
    (w : StripProfile α ε φ)

theorem CutAt.sub (h : CutAt G K A) (h' : CutAt G K A') :
    CutAt G K (A-A') := by
  intro j hj
  rw [Pi.sub_apply,h j hj,h' j hj,sub_zero]

theorem CutAt.mixed_sub (h : CutAt G K A) (h' : CutAt G K A') (a b : ℕ) (x y : ℝ) :
    mixedSlice G (A-A') a b x y =
      mixedSlice G A a b x y - mixedSlice G A' a b x y := by
  rw [(h.sub h').mixed_sum,h.mixed_sum,h'.mixed_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply,value_sub,Pi.sub_apply,mul_sub]

theorem CutAt.lift (h : CutAt G K A)
    (he : ∀ j, w.embed m (B j) = w.embed M (A j)) :
    CutAt G K B := by
  intro j hj
  apply w.embed_injective m
  rw [he,h j hj,map_zero,map_zero]

theorem slice_lift (G : Grid) (he : ∀ j, w.embed m (B j) = w.embed M (A j)) :
    slice G B = slice G A := by
  funext x y
  exact tsum_congr fun j => by rw [w.embed_value_eq (he j)]

def partialSlice (G : Grid) (A : ℤ → Jet (domain ε) M) (a b : ℕ) (x y : ℝ) : ℝ :=
  iteratedDerivWithin b (fun v => iteratedDeriv a (fun u => (slice G A u v).re) x)
    (domain ε) y

theorem CutAt.partial_eq (h : CutAt G K A)
    (he : ∀ j, w.embed m (B j) = w.embed M (A j))
    (a : ℕ) (hb : b ≤ m) (x : ℝ) (hy : y ∈ domain ε) :
    partialSlice G A a b x y = (mixedSlice G B a b x y).re := by
  unfold partialSlice
  rw [← slice_lift w G he]
  exact (h.lift w he).real_iterated w.width w.thin a hb x hy

theorem CutAt.partial_le (h : CutAt G K A)
    (he : ∀ j, w.embed m (B j) = w.embed M (A j))
    (a : ℕ) (hb : b ≤ m) (x : ℝ) (hy : y ∈ domain ε) :
    |partialSlice G A a b x y| ≤ ∑' j, (1+|G.freq j|)^a * ‖B j‖ := by
  rw [h.partial_eq w he a hb x hy]
  exact (Complex.abs_re_le_norm _).trans ((h.lift w he).bound _ _ _ _)

theorem CutAt.partial_distance (h : CutAt G K A) (h' : CutAt G K A')
    (he : ∀ j, w.embed m (B j) = w.embed M (A j))
    (he' : ∀ j, w.embed m (B' j) = w.embed M (A' j))
    (a : ℕ) (hb : b ≤ m) (x : ℝ) (hy : y ∈ domain ε) :
    dist (partialSlice G A a b x y) (partialSlice G A' a b x y) ≤
      ∑' j, (1+|G.freq j|)^a * ‖B' j - B j‖ := by
  rw [dist_comm,Real.dist_eq,h.partial_eq w he a hb x hy,h'.partial_eq w he' a hb x hy,
    ← Complex.sub_re,← (h'.lift w he').mixed_sub (h.lift w he)]
  exact (Complex.abs_re_le_norm _).trans
    (((h'.lift w he').sub (h.lift w he)).bound _ _ _ _)

theorem CutAt.partial_limit {I : Type*} {l : Filter I}
    {F : I → ℤ → Jet (domain ε) M} {P : I → ℤ → Jet (domain ε) m}
    (h : CutAt G K A) (h' : ∀ i, CutAt G K (F i))
    (he : ∀ j, w.embed m (B j) = w.embed M (A j))
    (he' : ∀ i j, w.embed m (P i j) = w.embed M (F i j))
    (hb : b ≤ m)
    (ht : Tendsto (fun i => ∑' j, (1+|G.freq j|)^a * ‖P i j - B j‖) l (𝓝 0)) :
    TendstoUniformlyOn (fun i (z : ℝ × ℝ) => partialSlice G (F i) a b z.1 z.2)
      (fun z => partialSlice G A a b z.1 z.2) l (univ ×ˢ domain ε) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with i hi
  exact fun z hz => (h.partial_distance w (h' i) he (he' i) a hb z.1 hz.2).trans_lt hi

end GsqgSingular.WeightedStep

