/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedSharpOrder

@[expose] public section

/-!
# Sharp one-point order on the same limiting trajectory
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

def Strong (b S : ℝ) (v : Velocity) : Prop := Upper b S v ∧ Lower b S v

theorem Strong.scale {a S : ℝ} (h : Strong b S v) (ha : 0 < a) (he : a*P = S) :
    Strong b P (fun t => a • v (a*t)) := ⟨h.1.scale ha he,h.2.scale ha he⟩

variable {M : ℝ} {B F : ℝ → ℝ} {f₀ z : Field}

theorem Strong.order (h : Strong b P v) (hb : 0 < b)
    (o : Outcome α P f₀ χ v z M B F) (hc : Curvature P v) (he : Envelope b P v) :
    Order P v := Sharp.order hb o hc he h.1 h.2

/-- The row estimate is exactly the output supplied by radial_of_recovered
with a common R before the choice of row length. All limits below use the
specified subsequence and the same maximal pair. -/
theorem sharp_of_prepared (ha : 1 < α) (hu : α < 2) (hb : 1 ≤ b) (hf : 0 < first)
    (hC : 0 < C) (hc' : 0 < c') (hC' : 0 < C') (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c' C' n (g n)) (hw : ∀ n, EndStretch b c C A n (g n))
    (hq : Geometry b first (1/2) 3 g q)
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hcl : Sparse b q) (hrad : ∃ R > 0, ∀ n, RadialOn α b first R n (g n) (q n))
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (o : Outcome α (T b) (center p.val) χ v z M B F)
    (henv : Envelope b (T b) v) (hcurv : Curvature (T b) v) : Strong b (T b) v :=
  ⟨upper ha hu hb hf hc' hs he hg hj hrad hφ hc o.maximal o.blowup.2.2.1
      o.velocity.2.2.2.2.2.2.1,
    lower ha hu hb hf hC hc' hC' hA hs he hg hw hq hj hcl hφ hc o henv hcurv⟩

end GsqgSingular.Causal.Observed.EndMap.Sharp
