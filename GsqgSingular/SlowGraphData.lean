/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphBounds
public import GsqgSingular.SlowGraphAgreement
public import GsqgSingular.EarlyEnergyTerms
public import GsqgSingular.EarlyEnergyFrequency

@[expose] public section

/-!
# The prescribed graph from the early packet frame

The joining condition forces a nontrivial time interval at large scales.
Both the graph equation and the later estimates use this same frame.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set Filter
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph
open Causal StripTimes EarlyEnergy

variable {ε H l B R lo hi : ℝ} {m a : ℕ}
    {p : Tuning} {P : Profile p.α ε m}

theorem join_lt (d : FrameData p H lo hi l) (hq : hi < q l) : d.S < d.T := by
  refine lt_of_le_of_ne d.time.2 fun he => ?_
  have hg := d.F.positive _ (right_mem_Icc.mpr (d.time.1.trans d.time.2))
  have hj := d.join
  rw [he,TimeChange.freq_final _ hg] at hj
  have hb : 1 ≤ exponent p.α :=
    (show (1:ℝ) ≤ 1005 by norm_num).trans (exponent_large (zero_lt_one.trans p.lower) p.upper)
  have hp : q l ≤ q l ^ exponent p.α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (q_ge_one l) hb
  exact (d.frequency.2.trans_lt hq).not_ge (hp.trans_eq hj.symm)

theorem time_pos (d : FrameData p H lo hi l) (hq : hi < q l) : 0 < d.T :=
  d.time.1.trans_lt (join_lt d hq)

def frame (d : FrameData p H lo hi l) (ht : 0 < d.T) (hlo : 0 < lo) : Strip d.T H l :=
  Strip.ofData d.data d.cont d.bound ht (hlo.trans_le d.frequency.1)


def path {T α : ℝ} {X : ℝ → PreparedOld.Input α B l}
    (hX : ContinuousOn X (Icc 0 T)) : C(Time T, PreparedOld.Input α B l) :=
  ⟨fun t => X t,continuousOn_iff_continuous_domRestrict.mp hX⟩

namespace Prepared

variable (h : Prepared P p.C H B lo hi R a l) (d : FrameData p H lo hi l)
    (ht : 0 < d.T) {X : ℝ → PreparedOld.Input p.α B l} (hX : ContinuousOn X (Icc 0 d.T))

def graph := h.solution (frame d ht h.frequency) d.frequency.1 d.frequency.2 (path hX)

def scalar : Path :=
  (frame d ht h.frequency).profile P p.C (h.graph d ht hX)

theorem graph_conclusion :
    (frame d ht h.frequency).conclusion P p.C R (a:ℝ) (path hX) (h.graph d ht hX) :=
  h.conclusion (frame d ht h.frequency) d.frequency.1 d.frequency.2 (path hX)
    le_rfl le_rfl

theorem scalar_initial : h.scalar d ht hX 0 = fun z => Band.b P.φ z.2 :=
  (frame d ht h.frequency).initial (h.graph_conclusion d ht hX)

theorem scalar_range : EarlyProfile.Admissible d.T (h.scalar d ht hX) :=
  (frame d ht h.frequency).range (h.graph_conclusion d ht hX)


theorem same_graph {n a' : ℕ} {R' : ℝ} {P' : Profile p.α ε n}
    (h' : Prepared P' p.C H B lo hi R' a' l)
    (hφ : P.φ = P'.φ) (hρ : P.ρ = P'.ρ) :
    Clock.graphPath (h.graph d ht hX) = Clock.graphPath (h'.graph d ht hX) :=
  h.agree h' (frame d ht h.frequency) d.frequency.1 d.frequency.2 (path hX) hφ hρ

theorem same_scalar {n a' : ℕ} {R' : ℝ} {P' : Profile p.α ε n}
    (h' : Prepared P' p.C H B lo hi R' a' l)
    (hφ : P.φ = P'.φ) (hρ : P.ρ = P'.ρ) :
    h.scalar d ht hX = h'.scalar d ht hX :=
  h.agree_profile h' (frame d ht h.frequency) d.frequency.1 d.frequency.2 (path hX) hφ hρ

theorem scalar_close (hR : 0 ≤ R) (ha : m ≤ a) {n : ℕ} (hn : n+1 ≤ m)
    (hd : (Clock.profile_estimate P.bump P.positive P.small n).choose *
      (2^m * sizeScale l) ≤ epsilon l ^ 2) :
    (frame d ht h.frequency).close P p.C n (h.graph d ht hX) := by
  intro t
  have hg := (Clock.profile_estimate P.bump P.positive P.small n).choose_spec.2
    (lam := d.lam) hn (h.graph_conclusion d ht hX) (fun _ => rfl)
    (h.moment_order (frame d ht h.frequency) d.frequency.1 hR ha) h.toReady.derivative_bound t
  exact ⟨hg.1,fun j hj x => (hg.2 j hj x).trans hd⟩

theorem scalar_pointwise (hR : 0 ≤ R) (ha : m ≤ a)
    (hd : (Clock.profile_estimate P.bump P.positive P.small 0).choose *
      (2^m * sizeScale l) ≤ epsilon l ^ 2) {t : ℝ} (ht' : t ∈ Icc 0 d.T) (z : Point) :
    |h.scalar d ht hX t z - Band.b P.φ z.2| ≤ epsilon l ^ 2 :=
  (frame d ht h.frequency).pointwise
    (h.scalar_close d ht hX hR ha (n := 0) P.order hd) ht' z

theorem uniform_bound (p : Tuning) (P : Profile p.α ε m) (n : ℕ)
    (hH : 0 ≤ H) (hB : 1 ≤ B) (hlo : 0 < lo) (hi : ℝ) :
    ∀ᶠ l in atTop, ∀ {R a} (h : Prepared P p.C H B lo hi R a l)
      (d : FrameData p H lo hi l) (ht : 0 < d.T) {X : ℝ → PreparedOld.Input p.α B l}
      (hX : ContinuousOn X (Icc 0 d.T)), ∀ t ∈ Icc 0 d.T,
      Cb n (h.scalar d ht hX t) (P.levelBound n) := by
  filter_upwards [prepared (P.atOrder (Nat.succ_pos n)) (zero_lt_one.trans_le p.mass)
    hH hB hlo hi 0 (n+1)] with l h' R a h d ht X hX t ht'
  rw [h.same_scalar d ht hX h' rfl rfl]
  let S := frame d ht h'.frequency
  have hR := h'.moment_order S d.frequency.1 le_rfl le_rfl
  have hc := h'.graph_conclusion d ht hX
  have he := S.level_estimate hc (n := n) le_rfl hR h'.toReady.derivative_bound ht'
  exact ⟨he.1.of_le (by simp),P.levelBound_nonneg n,
    S.supBound hc (n := n) le_rfl hR h'.toReady.derivative_bound (Nat.le_succ n) le_rfl ht'⟩

theorem uniform_close (p : Tuning) (P : Profile p.α ε m) (n : ℕ)
    (hH : 0 ≤ H) (hB : 1 ≤ B) (hlo : 0 < lo) (hi : ℝ) :
    ∀ᶠ l in atTop, ∀ {R a} (h : Prepared P p.C H B lo hi R a l)
      (d : FrameData p H lo hi l) (ht : 0 < d.T) {X : ℝ → PreparedOld.Input p.α B l}
      (hX : ContinuousOn X (Icc 0 d.T)), ∀ t ∈ Icc 0 d.T,
      let v := h.scalar d ht hX t - fun z => Band.b P.φ z.2
      ContDiff ℝ n v ∧ ∀ k ≤ n, ∀ z, ‖iteratedFDeriv ℝ k v z‖ ≤ epsilon l ^ 2 := by
  let P' := P.atOrder (Nat.succ_pos n)
  filter_upwards [prepared P' (zero_lt_one.trans_le p.mass) hH hB hlo hi 0 (n+1),
    close_small (Clock.profile_estimate P'.bump P'.positive P'.small n).choose (n+1)]
    with l h' hv R a h d ht X hX t ht'
  rw [h.same_scalar d ht hX h' rfl rfl]
  exact h'.scalar_close d ht hX le_rfl le_rfl (n := n) le_rfl hv.2 ⟨t,ht'⟩

end Prepared

end GsqgSingular.SlowGraph
