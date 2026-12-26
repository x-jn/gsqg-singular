/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphPrepared
public import GsqgSingular.SlowGraphProfile

@[expose] public section

/-!
# The prescribed slow graph, at fixed vertical and horizontal orders

The input is a continuous path in the admissible exterior class. Its
coefficients are evaluated at the actual time-dependent spacing. All
lattice modes occur in the response. The order for the scalar estimate
is allowed to be one less than the order used for the graph.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set Filter
open scoped ENNReal ContDiff Topology
namespace GsqgSingular.SlowGraph
open Causal StripTimes PacketBudget Horizontal.Capped Horizontal.VerticalJet

variable {α A ε H B l T R b lo hi : ℝ} {a m n : ℕ} {P : Profile α ε m}

namespace Strip

variable (S : Strip T H l)

abbrev Space (α ε A : ℝ) (hl : 1 ≤ l) (m : ℕ) :=
  (S.clock α A hl).Paths (PreparedOld.grid H l) (domain ε) m

def forcing (A : ℝ) (X : C(Time T, PreparedOld.Input α B l)) (t : Time T) :=
  PreparedOld.stream A H (S.frequency t) (X t)

def selected (P : Profile α ε m) (A : ℝ) (X : C(Time T, PreparedOld.Input α B l))
    {hl : 1 ≤ l} (u : S.Space α ε A hl m) : Prop :=
  Clock.Selected (P.physical (radius α 20 l)) P.φ (TimeChange.freq S.f T S.F.g)
    (S.speedPath α) S.shearPath (S.forcing A X) (sizeScale l) u

def conclusion (P : Profile α ε m) (A R b : ℝ) (X : C(Time T, PreparedOld.Input α B l))
    {hl : 1 ≤ l} (u : S.Space α ε A hl m) : Prop :=
  Clock.Conclusion (P.physical (radius α 20 l)) P.φ (TimeChange.freq S.f T S.F.g)
    (S.speedPath α) S.shearPath (S.forcing A X) (sizeScale l) R b u

def profile (P : Profile α ε m) (A : ℝ) {hl : 1 ≤ l} (u : S.Space α ε A hl m) :=
  GraphLevel.scalarPath (GraphLevel.signedDensity P.φ) (TimeChange.freq S.f T S.F.g)
    (Clock.graphPath u)

def close (P : Profile α ε m) (A : ℝ) (n : ℕ)
    {hl : 1 ≤ l} (u : S.Space α ε A hl m) : Prop :=
  ∀ t : Time T,
    let v := S.profile P A u t - fun z => Band.b P.φ z.2
    ContDiff ℝ n v ∧ ∀ k ≤ n, ∀ z, ‖iteratedFDeriv ℝ k v z‖ ≤ epsilon l ^ 2

theorem pointwise {P : Profile α ε m} {hl : 1 ≤ l} {u : S.Space α ε A hl m}
    (h : S.close P A n u) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Point) :
    |S.profile P A u t z - Band.b P.φ z.2| ≤ epsilon l ^ 2 := by
  have he := (h ⟨t,ht⟩).2 0 (Nat.zero_le _) z
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at he
  exact he

end Strip

namespace Prepared

variable (h : Prepared P A H B lo hi R a l)
    (S : Strip T H l) (hlo : lo ≤ S.f) (hhi : S.f ≤ hi)
    (X : C(Time T, PreparedOld.Input α B l))

def solution : S.Space α ε A h.large m := (h.budget S hlo hhi X).solution

theorem selected : S.selected P A X (h.solution S hlo hhi X) :=
  (h.budget S hlo hhi X).selected (P.kernel_spec h.cutoff)
    ((h.fieldPath S hhi X).models m P.small S.shearPath) (fun _ => rfl)

theorem unique {u : S.Space α ε A h.large m} (hu : S.selected P A X u) :
    u = h.solution S hlo hhi X :=
  (h.budget S hlo hhi X).selected_unique (P.kernel_spec h.cutoff)
    ((h.fieldPath S hhi X).models m P.small S.shearPath)
    (lam := TimeChange.freq S.f T S.F.g) (fun _ => rfl) hu

theorem conclusion {R' : ℝ} (hR : R' ≤ R) (hb : b ≤ a) :
    S.conclusion P A R' b X (h.solution S hlo hhi X) := by
  have h₁ := h.toReady.reserve S hlo
  have h₂ : (S.clock α A h.large).Reserve R' a :=
    fun t => (add_le_add_left hR _).trans (h₁ t)
  exact (h.budget S hlo hhi X).conclusion (P.kernel_spec h.cutoff)
    ((h.fieldPath S hhi X).models m P.small S.shearPath)
    (lam := TimeChange.freq S.f T S.F.g) (fun _ => rfl) P.bump h.toReady.size_le
    ((h.fieldPath S hhi X).force_mean m P.small S.shearPath) h₂ hb

include hlo in
theorem moment_order (hR : 0 ≤ R) (hm : m ≤ a) :
    (S.clock α A h.large).Reserve 0 m := by
  intro t
  have hx : (m:ℝ) ≤ (a:ℝ) := by exact_mod_cast hm
  have hy := mul_le_mul_of_nonneg_right hx ((S.clock α A h.large).pos t).le
  exact (add_le_add hR hy).trans (h.toReady.reserve S hlo t)

theorem limit : Tendsto
    (fun i => (Clock.iterate (P.kernel (radius α 20 l)) (Clock.complexify (S.speedPath α))
      ((h.fieldPath S hhi X).rows m P.small S.shearPath))^[i] 0) atTop
    (𝓝 (h.solution S hlo hhi X)) :=
  (h.budget S hlo hhi X).limit

theorem same_order {P' : Profile α ε n} {R' : ℝ} {a' : ℕ}
    (h' : Prepared P' A H B lo hi R' a' l) (hn : n ≤ m)
    (hφ : P.φ = P'.φ) (hρ : P.ρ = P'.ρ) :
    Clock.restrictOrder hn (h.solution S hlo hhi X) = h'.solution S hlo hhi X := by
  have hk : Clock.Kernel (P'.kernel (radius α 20 l)) (P.physical (radius α 20 l))
      (GraphLevel.signedDensity P.φ) := by
    unfold Profile.physical
    rw [hφ,hρ]
    exact P'.kernel_spec h'.cutoff
  exact (h.budget S hlo hhi X).compatible (h'.budget S hlo hhi X) hn
    (P.kernel_spec h.cutoff) hk ((h.fieldPath S hhi X).models m P.small S.shearPath)
      ((h'.fieldPath S hhi X).models n P'.small S.shearPath)

end Prepared

theorem close_small (K : ℝ) (m : ℕ) : ∀ᶠ l in atTop,
    2^m * sizeScale l ≤ 1 ∧ K * (2^m * sizeScale l) ≤ epsilon l ^ 2 := by
  filter_upwards [tendsto_q.eventually_ge_atTop (2^m),
    tendsto_q.eventually_ge_atTop (K*2^m),size_small 1,
    (epsilon_little_o 1 (show (0:ℝ) < 1 by norm_num)).def one_pos] with l h₁ h₂ h₃ h₄
  have he := epsilon_pos l
  have hq := q_pos l
  rw [pow_one] at h₃
  rw [Real.rpow_one,Real.rpow_one,Real.norm_of_nonneg (by positivity),
    norm_one,one_mul] at h₄
  refine ⟨(mul_le_mul_of_nonneg_right h₁ (size_pos l).le).trans (h₃.trans (by norm_num)),?_⟩
  have h := (mul_le_mul_of_nonneg_right h₂ he.le).trans h₄
  unfold sizeScale
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (epsilon l))]

/-- The graph is selected by its physical equation in the specified small ball.
Its moments can have an arbitrary fixed real exponent. -/
theorem slow (P : Profile α ε m) (hn : n+1 ≤ m)
    (hA : 0 < A) (hH : 0 ≤ H) (hB : 1 ≤ B) (hlo : 0 < lo) (hi R b : ℝ) :
    ∀ᶠ l in atTop, ∃ hl : 1 ≤ l, ∀ {T : ℝ} (S : Strip T H l),
      lo ≤ S.f → S.f ≤ hi → ∀ X : C(Time T, PreparedOld.Input α B l),
      ∃ u : S.Space α ε A hl m, S.conclusion P A R b X u ∧ S.close P A n u ∧
        ∀ v : S.Space α ε A hl m, S.selected P A X v → v = u := by
  obtain ⟨K,_,hK⟩ := Clock.profile_estimate P.bump P.positive P.small n
  let a := max m ⌈b⌉₊
  have hm : m ≤ a := le_max_left _ _
  have hb : b ≤ a := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  filter_upwards [prepared P hA hH hB hlo hi (max 0 R) a,close_small K m] with l h hs
  refine ⟨h.large,?_⟩
  intro T S hl hu X
  have hc := h.conclusion S hl hu X (le_max_right 0 R) hb
  refine ⟨h.solution S hl hu X,hc,?_,fun v hv => h.unique S hl hu X hv⟩
  intro t
  have hz := hK (lam := TimeChange.freq S.f T S.F.g) hn hc (fun _ => rfl)
    (h.moment_order S hl (le_max_left 0 R) hm) hs.1 t
  exact ⟨hz.1,fun k hk z => (hz.2 k hk z).trans hs.2⟩

end GsqgSingular.SlowGraph
