/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateTrial
public import GsqgSingular.YoungStripLateAllowance

@[expose] public section

/-!
# The time-dependent norm of the moving exterior graph
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped Filter
open PacketBudget (cap)
open PreparedYoung (packetGrid)
open scoped Topology ComplexConjugate Real

namespace Late

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {W : Weights Y} {ε α C H l D T : ℝ} {m : ℕ}
    {a : X → Path} {τ : X → Y → Icc 0 T} {L U : X → Y → ℝ}

abbrev plain (W : Weights Y) (ε C H l : ℝ) (m : ℕ) :
    Graph W ε C H l m →L[ℂ] Graph (uniform W) ε C H l m :=
  (normalize (packetGrid H l) (ENNReal.ofReal (cap C l)) W).map (domain ε) m

abbrev priced (W : Weights Y) (ε C H l : ℝ) (m : ℕ) :
    Graph (uniform W) ε C H l m →L[ℂ] Graph W ε C H l m :=
  (restore (packetGrid H l) (ENNReal.ofReal (cap C l)) W).map (domain ε) m

abbrev timeWeight (W : Weights Y) (ε C H l : ℝ) (m : ℕ) (σ : C(Y,ℂ)) :
    Graph W ε C H l m →L[ℂ] Graph W ε C H l m :=
  (clock (packetGrid H l) (ENNReal.ofReal (cap C l)) W (domain ε) m σ).map

def rescale (W : Weights Y)
    (g : X → Graph (uniform W) ε C H l m → Graph (uniform W) ε C H l m)
    (z : X) (u : Graph W ε C H l m) :=
  priced W ε C H l m (g z (plain W ε C H l m u))

namespace Estimates

variable {g : X → Graph (uniform W) ε C H l m → Graph (uniform W) ε C H l m}
    (h : Estimates (uniform W) ε α C H l D m a τ L U g)
    {u v : Graph W ε C H l m}
    (hu : ‖plain W ε C H l m u‖ ≤ 1/32) (hv : ‖plain W ε C H l m v‖ ≤ 1/32)

include h hu
theorem rescale_analytic (z : X) :
    AnalyticAt ℂ (rescale W g z) u :=
  (priced W ε C H l m).analyticAt _ |>.comp
    ((h.1 z _ hu).1.comp ((plain W ε C H l m).analyticAt u))

theorem rescale_size {b : ℝ} (hb : 0 < b) (hw : ∀ t, b ≤ W.w t) (z : X) :
    ‖rescale W g z u‖ ≤ b⁻¹ * D :=
  (restore_bound hb hw _).trans (mul_le_mul_of_nonneg_left (h.1 z _ hu).2
    (inv_nonneg.mpr hb.le))

include hv in
theorem rescale_lipschitz (z : X) :
    ‖rescale W g z u - rescale W g z v‖ ≤ D * ‖u-v‖ := by
  have h₁ := (h.2.1 z _ _ hu hv).2 (reciprocal W.w W.w_pos)
  unfold rescale priced
  rw [← map_sub,restore_norm]
  refine h₁.trans_eq ?_
  rw [← map_sub,← restore_norm,restore_normalize]

include hv in
theorem rescale_weighted (z : X) (σ : C(Y,ℂ)) :
    let M := timeWeight W ε C H l m σ
    ‖M (rescale W g z u - rescale W g z v)‖ ≤ D * ‖M (u-v)‖ := by
  intro M
  have h₁ := (h.2.1 z _ _ hu hv).2 (reciprocal W.w W.w_pos * σ)
  unfold rescale priced
  dsimp only [M,timeWeight]
  rw [← map_sub,restore_clock_norm]
  refine h₁.trans_eq ?_
  rw [← map_sub,← restore_clock_norm,restore_normalize]


omit hu in
theorem rescale_param_uniform {b : ℝ} (hb : 0 < b) (hw : ∀ t, b ≤ W.w t)
    (z : X) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ z' in 𝓝 z, ∀ u : Graph W ε C H l m, ‖plain W ε C H l m u‖ ≤ 1/32 →
      ‖rescale W g z' u - rescale W g z u‖ < d := by
  filter_upwards [h.2.2.1 z _ (mul_pos hb hd)] with z' hz' u h₀
  unfold rescale
  rw [← map_sub]
  exact (restore_bound hb hw _).trans_lt ((inv_mul_lt_iff₀ hb).mpr (hz' _ h₀))

omit hu in
theorem rescale_continuous {v : X → Graph W ε C H l m} (hv : Continuous v)
    (h₀ : ∀ z, ‖plain W ε C H l m (v z)‖ ≤ 1/32) :
    Continuous fun z => rescale W g z (v z) :=
  (priced W ε C H l m).continuous.comp
    (h.2.2.2.1 _ ((plain W ε C H l m).continuous.comp hv) h₀)

theorem rescale_symmetric (z : X) (t : Y) (y : domain ε)
    (ho : ∀ j, atom u t (flip y) (-j) = -atom u t y j) (j : ℤ) :
    atom (rescale W g z u) t (flip y) (-j) = atom (rescale W g z u) t y j := by
  have hs := h.2.2.2.2.1 z _ hu t y
  simp only [plain,normalize_atom] at hs
  unfold rescale priced plain
  rw [restore_atom,restore_atom]
  exact hs ho j

theorem rescale_hermitian (z : X) (t : Y) (y : domain ε)
    (ho : ∀ j, atom u t y (-j) = conj (atom u t y j)) (j : ℤ) :
    atom (rescale W g z u) t y (-j) = conj (atom (rescale W g z u) t y j) := by
  have hs := h.2.2.2.2.2 z _ hu t y
  simp only [plain,normalize_atom] at hs
  unfold rescale priced plain
  rw [restore_atom,restore_atom]
  exact (hs ho).1 j

theorem rescale_physical (z : X) (t : Y) (y : domain ε)
    (ho : ∀ j, atom u t y (-j) = conj (atom u t y j))
    {x : ℝ} (hx : |x| ≤ π*(packetGrid H l).N) :
    let E := eval (packetGrid H l) (ENNReal.ofReal (cap C l)) W m x t y
    E (rescale W g z u) =
      ((U z t * PreparedYoung.potential α (PacketBudget.radius α 20 l) (a z (τ z t))
        (x/L z t,y.val+(E u).re):ℝ):ℂ) := by
  have hs := h.2.2.2.2.2 z _ hu t y
  simp only [plain,normalize_atom] at hs
  have he := (hs ho).2 x hx
  dsimp only at he ⊢
  rw [normalize_eval] at he
  unfold rescale priced plain
  rw [restore_eval]
  exact he

end Estimates
end Late
end GsqgSingular.YoungStrip

