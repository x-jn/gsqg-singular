/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLatePhysical
public import GsqgSingular.PreparedYoungTrial

@[expose] public section

/-!
# The compact exterior graph under moving frequencies and clocks
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped Filter MeasureTheory
open StripTimes (q q_pos)
open PacketBudget (radius cap forcing)
open PreparedYoung (packetGrid Source viewed Room LateAt sourceMass DataBound mesh)
open scoped Topology ComplexConjugate Real

namespace Late

variable {Y X : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {W : Weights Y} {m : ℕ} {ε α lo ρ C A c H l T : ℝ}
    {a : X → Path} {τ : X → Y → Icc 0 T} {L U : X → Y → ℝ}

/-- The two scalar factors are λ and ν⁻¹, respectively. -/
structure Clocks (lo ρ A l : ℝ) (τ : X → Y → Icc 0 T) (L U : X → Y → ℝ) : Prop where
  time : Continuous (Function.uncurry τ)
  freq : Continuous (Function.uncurry L)
  speed : Continuous (Function.uncurry U)
  bounds : ∀ z t, LateAt lo ρ A l (L z t) (U z t)

omit [CompactSpace Y] in
theorem Clocks.temporal (Q : Clocks lo ρ A l τ L U) (hs : TrialYoung.UniformL1 T a) (z : X) :
    Temporal (viewed a τ z) (L z) (U z) := by
  have ht : Continuous (τ z) := Q.time.comp (continuous_const.prodMk continuous_id)
  have hL : Continuous (L z) := Q.freq.comp (continuous_const.prodMk continuous_id)
  have hU : Continuous (U z) := Q.speed.comp (continuous_const.prodMk continuous_id)
  intro t η hη
  have h : ∀ᶠ s in 𝓝 t, PreparedYoung.size (a z (τ z s) - a z (τ z t)) < η :=
    (ht.tendsto t).eventually (hs.2.1 z (τ z t) η hη)
  filter_upwards [h,Metric.continuousAt_iff'.mp (hL.continuousAt (x:=t)) η hη,
    Metric.continuousAt_iff'.mp (hU.continuousAt (x:=t)) η hη] with s hs h₁ h₂
  rw [Real.dist_eq] at h₁ h₂
  exact ⟨hs.le,h₁.le,h₂.le⟩

omit [CompactSpace Y] in
theorem Clocks.bounded (Q : Clocks lo ρ A l τ L U) (hs : Source c l T a) (z : X) (t : Y) :
    DataBound (q l ^ 2) lo ρ (sourceMass c l + q l ^ A)
      (viewed a τ z t) (L z t) (U z t) := by
  have hx : 0 ≤ sourceMass c l := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hq := Real.rpow_pos_of_pos (q_pos l) A
  have hM : q l ^ A ≤ sourceMass c l + q l ^ A := le_add_of_nonneg_left hx
  obtain ⟨hb,hc⟩ := (hs.2 z _ (τ z t).property).2.2
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Q.bounds z t
  exact ⟨hs.1.1 z _ (τ z t).property,hb,hc.trans (le_add_of_nonneg_right hq.le),
    h₁,h₂,h₃.trans hM,h₄,h₅.trans hM⟩

/-- Scale and graph parameters fixed before the trial is selected. -/
structure Step (W : Weights Y) (ε α lo ρ C A c l : ℝ) (m : ℕ) : Prop where
  thin : 0 < ε
  upper : ε ≤ 1/10
  lower : 1 < α
  singular : α < 2
  positive : 0 < lo
  radii : ρ ∈ Icc 0 (q l)
  room : Room α lo C A c l m
  time : ∀ t, W.w t = 1
  scale : ∀ t, W.ω t ≤ 1
  allowance : ∀ t, W.ρ t ≤ ρ

abbrev Graph (W : Weights Y) (ε C H l : ℝ) (m : ℕ) :=
  Space (packetGrid H l) (ENNReal.ofReal (cap C l)) W (domain ε) m

namespace Step

variable [Nonempty Y] (P : Step W ε α lo ρ C A c l m)
    (Q : Clocks lo ρ A l τ L U) (hs : Source c l T a) (H : ℝ)

include P
omit [CompactSpace Y] [Nonempty Y] in
theorem window : Window W ε α (radius α 20 l) lo ρ (cap C l) (q l^2) :=
  ⟨P.thin,P.upper,P.lower,P.singular,P.room.2.1,P.positive,P.radii.1,sq_nonneg _,
    P.room.2.2.2.2.1 ρ P.radii,sq_nonneg _,P.time,P.scale,P.allowance⟩

include Q hs
theorem input (z : X) :
    Input (packetGrid H l) (ENNReal.ofReal (cap C l)) W ε m
      (modes α (radius α 20 l) (packetGrid H l) (viewed a τ z) (L z) (U z))
      (PreparedYoung.budget α (radius α 20 l) (cap C l) ρ (packetGrid H l) m
        (viewed a τ z) (L z) (U z)) :=
  P.window.input (Q.bounded hs z) (Q.temporal hs.1 z) (packetGrid H l) m

def apply (z : X) : Graph W ε C H l m → Graph W ε C H l m := (P.input Q hs H z).compose

variable {u v : Graph W ε C H l m}

theorem analytic (z : X) (hu : ‖u‖ ≤ 1/32) : AnalyticAt ℂ (P.apply Q hs H z) u :=
  (P.input Q hs H z).analyticAt hu

theorem size (z : X) (hu : ‖u‖ ≤ 1/32) :
    ‖P.apply Q hs H z u‖ ≤ constant m * forcing c l :=
  ((P.input Q hs H z).size hu).trans (mul_le_mul_of_nonneg_left
    (hs.lattice (τ:=τ) P.lower P.singular P.positive P.room P.radii Q.bounds H z).2.2
    (constant_pos m).le)

theorem weighted (z : X) (σ : C(Y,ℂ)) (hu : ‖u‖ ≤ 1/32) (hv : ‖v‖ ≤ 1/32) :
    let M := (clock (packetGrid H l) (ENNReal.ofReal (cap C l)) W (domain ε) m σ).map
    ‖M (P.apply Q hs H z u - P.apply Q hs H z v)‖ ≤ constant m * forcing c l * ‖M (u-v)‖ :=
  ((P.input Q hs H z).weighted σ hu hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (hs.lattice (τ:=τ) P.lower P.singular P.positive P.room P.radii Q.bounds H z).2.2
      (constant_pos m).le) (norm_nonneg _))

theorem lipschitz (z : X) (hu : ‖u‖ ≤ 1/32) (hv : ‖v‖ ≤ 1/32) :
    ‖P.apply Q hs H z u - P.apply Q hs H z v‖ ≤ constant m * forcing c l * ‖u-v‖ :=
  ((P.input Q hs H z).lipschitz hu hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (hs.lattice (τ:=τ) P.lower P.singular P.positive P.room P.radii Q.bounds H z).2.2
      (constant_pos m).le) (norm_nonneg _))


theorem param (z w : X) (hu : ‖u‖ ≤ 1/32) :
    ‖P.apply Q hs H z u - P.apply Q hs H w u‖ ≤
      constant m * ∑' j, PreparedYoung.distance α (radius α 20 l) (cap C l) ρ
        (packetGrid H l) m (viewed a τ z) (viewed a τ w) (L z) (L w) (U z) (U w) j :=
  (P.input Q hs H z).param (P.input Q hs H w)
    (P.window.distance_bound (Q.bounded hs z) (Q.bounded hs w) _ _) hu

theorem param_uniform (z : X) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ w in 𝓝 z, ∀ u : Graph W ε C H l m, ‖u‖ ≤ 1/32 →
      ‖P.apply Q hs H w u - P.apply Q hs H z u‖ < d := by
  have ht := hs.continuity P.lower P.singular P.positive P.room P.radii
    Q.time Q.freq Q.speed Q.bounds H z
  have hc := constant_pos m
  filter_upwards [ht.eventually (gt_mem_nhds (div_pos hd hc))] with w hw u hu
  refine (P.param Q hs H w z hu).trans_lt ?_
  rw [mul_comm]
  exact (lt_div_iff₀ hc).mp hw

theorem continuous {v : X → Graph W ε C H l m} (hv : Continuous v)
    (h : ∀ z, ‖v z‖ ≤ 1/32) :
    Continuous (fun z => P.apply Q hs H z (v z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  have h₁ := (P.analytic Q hs H z (h z)).continuousAt.comp (hv.continuousAt (x := z))
  rw [Metric.continuousAt_iff'] at h₁ ⊢
  intro d hd
  filter_upwards [P.param_uniform Q hs H z (half_pos hd),h₁ _ (half_pos hd)] with w hw he
  rw [dist_eq_norm] at he ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P.apply Q hs H z (v w)) _).trans_lt
    ((add_lt_add (hw (v w) (h w)) he).trans_eq (add_halves d))

theorem hermitian (z : X) (hu : ‖u‖ ≤ 1/32) (t : Y) (y : domain ε)
    (ho : ∀ j, atom u t y (-j) = conj (atom u t y j)) (j : ℤ) :
    atom (P.apply Q hs H z u) t y (-j) = conj (atom (P.apply Q hs H z u) t y j) :=
  P.window.atom_hermitian (P.input Q hs H z) hu t y ho (hs.2 z _ (τ z t).property).2.1 j

theorem symmetric (z : X) (hu : ‖u‖ ≤ 1/32) (t : Y) (y : domain ε)
    (ho : ∀ j, atom u t (flip y) (-j) = -atom u t y j) (j : ℤ) :
    atom (P.apply Q hs H z u) t (flip y) (-j) = atom (P.apply Q hs H z u) t y j :=
  Window.atom_symmetric (P.input Q hs H z) hu t y ho (hs.2 z _ (τ z t).property).2.1
    (hs.2 z _ (τ z t).property).1 j

end Step


def Fits (α A H l : ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam → lam ≤ q l ^ A →
    radius α 20 l + q l ^ 2 ≤ π / mesh (packetGrid H l) lam

theorem fits (ha : 1 < α) (hb : α < 2) (hH : 0 ≤ H) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, Fits α A H l := by
  filter_upwards [PreparedYoung.packet_period hH α,
    PacketBudget.radius_large (zero_lt_one.trans ha) hb (by norm_num : (1:ℝ) ≤ 20)
      zero_lt_one A,
    PacketBudget.radius_large (zero_lt_one.trans ha) hb (by norm_num : (1:ℝ) ≤ 20)
      zero_lt_one 2,
    PacketBudget.box_growth zero_lt_one α,eventually_ge_atTop 0] with l hp hL hq hg hl
  intro lam h₀ hm
  rw [one_mul] at hL hg
  rw [one_mul,Real.rpow_two] at hq
  have hr := PacketBudget.box_large ha l
  have hu : lam ≤ Real.exp ((2*H+1)*l) := by
    refine (((hm.trans hL).trans hr).trans hg).trans (Real.exp_monotone ?_)
    nlinarith only [mul_nonneg hH hl]
  have he := hp lam h₀ hu
  rw [mul_div_assoc] at he
  linarith only [he,hr,hq]

namespace Step

variable [Nonempty Y] (P : Step W ε α lo ρ C A c l m)
    (Q : Clocks lo ρ A l τ L U) (hs : Source c l T a) {u : Graph W ε C H l m}

include P Q hs
theorem physical (hp : Fits α A H l) (z : X) (hu : ‖u‖ ≤ 1/32) (t : Y) (y : domain ε)
    (ho : ∀ j, atom u t y (-j) = conj (atom u t y j)) {x : ℝ}
    (hx : |x| ≤ π*(packetGrid H l).N) :
    let E := eval (packetGrid H l) (ENNReal.ofReal (cap C l)) W m x t y
    E (P.apply Q hs H z u) =
      ((U z t * PreparedYoung.potential α (radius α 20 l) (a z (τ z t))
        (x/L z t,y.val+(E u).re):ℝ):ℂ) := by
  have h₀ := P.positive.trans_le (Q.bounds z t).1
  obtain ⟨_,hf,hh,_⟩ := hs.2 z _ (τ z t).property
  exact P.window.eval_cell (P.input Q hs H z) hu t y (eval_hermitian u t y ho x)
    h₀ (hs.1.1 z _ (τ z t).property) hf hh (hp _ h₀ (Q.bounds z t).2.2.1) hx

end Step
end Late
end GsqgSingular.YoungStrip

