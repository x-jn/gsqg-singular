/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateStage
public import GsqgSingular.YoungStripLateWeighted
public import GsqgSingular.LateGraphClock

@[expose] public section

/-!
# Exterior forcing in the propagator norm of the actual moving graph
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
open PreparedYoung (spanBox packetGrid)
open PacketBudget (cap)
open StripTimes (q)
open scoped ComplexConjugate Real Topology

namespace Late

variable {X : Type*} [TopologicalSpace X] {P : LateGraph.Moving}
    {ε α C H l D T : ℝ} {m : ℕ} {a : X → Path}
    {τ : X → P.Time → Icc 0 T} {L U : X → P.Time → ℝ}

theorem embed_mem (P : LateGraph.Moving) (h : P.Q = q l) (s : P.Time) :
    s.val ∈ spanBox l := by
  change s.val ∈ Icc (-(q l ^ 2)) 0
  rw [← h]
  exact ⟨P.start.trans s.property.1,s.property.2⟩

def embed (P : LateGraph.Moving) (h : P.Q = q l) : C(P.Time,spanBox l) :=
  ⟨fun s => ⟨s,embed_mem P h s⟩,continuous_subtypeVal.subtype_mk _⟩

theorem moving_lower (P : LateGraph.Moving) (t : P.Time) : P.re ≤ P.W.w t :=
  P.r_mono (le_max_right _ _)

theorem moving_upper (P : LateGraph.Moving) (t : P.Time) : P.W.w t ≤ P.r₀ :=
  Propagator.amplitude_le P.rpos.le P.growth
    (max_le t.property.2 (neg_nonpos.mpr P.Spos.le))

theorem moving_plain {u : Graph P.W ε C H l m} (hu : P.r₀ * ‖u‖ ≤ 1/32) :
    ‖plain P.W ε C H l m u‖ ≤ 1/32 :=
  (normalize_bound P.rpos.le (moving_upper P) u).trans hu

/-- Only the absolute size pays the inverse minimum time allowance.
The increment keeps its original coefficient for every time multiplier. -/
def MovingEstimates (P : LateGraph.Moving) (ε α C H l D : ℝ) (m : ℕ) (a : X → Path)
    (τ : X → P.Time → Icc 0 T) (L U : X → P.Time → ℝ)
    (g : X → Graph P.W ε C H l m → Graph P.W ε C H l m) : Prop :=
  let G := packetGrid H l
  let K := ENNReal.ofReal (cap C l)
  (∀ z u, ‖plain P.W ε C H l m u‖ ≤ 1/32 → AnalyticAt ℂ (g z) u ∧ ‖g z u‖ ≤ P.re⁻¹ * D) ∧
  (∀ z u v, ‖plain P.W ε C H l m u‖ ≤ 1/32 → ‖plain P.W ε C H l m v‖ ≤ 1/32 →
    ‖g z u - g z v‖ ≤ D * ‖u-v‖ ∧
    ∀ σ : C(P.Time,ℂ), let M := (clock G K P.W (domain ε) m σ).map
      ‖M (g z u - g z v)‖ ≤ D * ‖M (u-v)‖) ∧
  (∀ z, ∀ d > 0, ∀ᶠ z' in 𝓝 z, ∀ u, ‖plain P.W ε C H l m u‖ ≤ 1/32 → ‖g z' u - g z u‖ < d) ∧
  (∀ v, Continuous v → (∀ z, ‖plain P.W ε C H l m (v z)‖ ≤ 1/32) → Continuous fun z => g z (v z)) ∧
  (∀ z u, ‖plain P.W ε C H l m u‖ ≤ 1/32 → ∀ t y, (∀ j, atom u t (flip y) (-j) = -atom u t y j) →
    ∀ j, atom (g z u) t (flip y) (-j) = atom (g z u) t y j) ∧
  (∀ z u, ‖plain P.W ε C H l m u‖ ≤ 1/32 → ∀ t y, (∀ j, atom u t y (-j) = conj (atom u t y j)) →
    (∀ j, atom (g z u) t y (-j) = conj (atom (g z u) t y j)) ∧
    ∀ x, |x| ≤ π*G.N → let E := eval G K P.W m x t y
      E (g z u) = ((U z t * PreparedYoung.potential α (PacketBudget.radius α 20 l)
        (a z (τ z t)) (x/L z t,y.val+(E u).re):ℝ):ℂ))


theorem Estimates.moving
    {g : X → Graph (uniform P.W) ε C H l m → Graph (uniform P.W) ε C H l m}
    (h : Estimates (uniform P.W) ε α C H l D m a τ L U g) :
    MovingEstimates P ε α C H l D m a τ L U (rescale P.W g) := by
  refine ⟨fun z u hu => ⟨h.rescale_analytic hu z,
      h.rescale_size hu P.re_pos (moving_lower P) z⟩,
    fun z u v hu hv => ⟨h.rescale_lipschitz hu hv z,
      h.rescale_weighted hu hv z⟩,?_,
    fun v hv h₀ => h.rescale_continuous hv (fun z => (h₀ z)),
    fun z u hu t y ho => h.rescale_symmetric hu z t y ho,
    fun z u hu t y ho => ⟨h.rescale_hermitian hu z t y ho,
      fun _ hx => h.rescale_physical hu z t y ho hx⟩⟩
  intro z d hd
  filter_upwards [h.rescale_param_uniform P.re_pos (moving_lower P) z hd] with w hw u hu
  exact hw u hu

/-- Specialize an assignment on the extended interval to the physical
window selected by the linear problem. -/
theorem moving_of_common {f : ℝ} {σ : X → spanBox l → Icc 0 T}
    {A B : X → spanBox l → ℝ}
    (h : ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
          (ι : C(Y,spanBox l)) (W : Weights Y), (∀ r, W.w r = 1) → (∀ r, W.ω r ≤ 1) →
          (∀ r, W.ρ r ≤ f/16) → ∃ g,
            Estimates W ε α C H l D m a (restrict ι σ) (restrict ι A) (restrict ι B) g)
    (hq : P.Q = q l) (hf : P.f ≤ f) :
    let ι := embed P hq
    ∃ g, MovingEstimates P ε α C H l D m a
      (restrict ι σ) (restrict ι A) (restrict ι B) g := by
  let _ : Nonempty P.Time := ⟨⟨P.a,left_mem_Icc.mpr P.interval⟩⟩
  have hρ : ∀ r, (uniform P.W).ρ r ≤ f/16 := fun r =>
    (P.radius_bounds r).2.trans (div_le_div_of_nonneg_right hf (by norm_num))
  obtain ⟨g,hg⟩ := h P.Time (embed P hq) (uniform P.W) (fun _ => rfl) (fun _ => le_rfl) hρ
  exact ⟨rescale P.W g,hg.moving (P:=P)⟩

end Late
end GsqgSingular.YoungStrip

