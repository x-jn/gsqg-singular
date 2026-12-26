/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphDot

@[expose] public section

/-!
# Quantitative time derivative of the prescribed graph

The physical time derivative at fixed phase costs one spatial order of
the nonlinear increment. Its coefficient stays polynomial in Q and the
same threshold works on every closed subinterval of the moving clock.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set Filter
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph
open Causal StripTimes EarlyEnergy GraphLevel

variable {α T ε A H l B R lo hi r b K : ℝ} {m a n : ℕ}

theorem Ready.increment_cost {P : Profile α ε m} (h : Ready P A H lo R a l)
    (S : Strip T H l) (d : ℝ) {s : ℝ} (hs : s ≤ 1) :
    Clock.selfCost (P.kernel d) (Clock.complexify (S.speedPath α)) (S.clock α A h.large) +
      4*productCost m*(s + (m+1:ℝ)*(‖S.shearPath‖*2)) ≤ q l^(m+6) :=
  numerical_cost (m := m) (v := ‖Clock.complexify (S.speedPath α)‖)
    (b := ‖S.shearPath‖) (F := P.fixedCost) h.three (sq_nonneg l) h.distortion
    (norm_nonneg _) ((Clock.complexify_norm _).trans
      (S.speedPath_bound (zero_lt_one.trans P.lower) P.upper h.large h.distortion))
    (norm_nonneg _) (S.shearPath_bound h.shear) P.fixedCost_nonneg h.kernel
    h.product h.vertical hs

namespace Clock.Budget
open Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {I : Set ℝ} {C : Clock T} {G : Grid} {D : KernelData ε m}
    {V : Rows C G ε m} {ν : C(Time T, ℂ)} (h : Budget D ν V r b B)

theorem increment_rate (hK : 0 ≤ K) (hk : selfCost D ν C + 4*productCost m*B ≤ K) :
    ‖increment D ν V h.solution‖ ≤ K*r := by
  have he := h.increment_bound h.solves.small
    (show ‖(0 : C.Paths G (domain ε) m)‖ ≤ r by rw [norm_zero]; exact h.radius)
  rw [increment_zero,sub_zero,sub_zero] at he
  exact he.trans (mul_le_mul hk h.solves.small (norm_nonneg _) hK)


theorem dot_rate (hK : 1 ≤ K) (hk : selfCost D ν C + 4*productCost m*B ≤ K)
    (hf : ‖V.force‖ ≤ r) (hn : n+1 ≤ m) (hR : C.Reserve 0 m)
    (hc : ContDiffOn ℝ 1 (graphPath h.solution) (shape I (bands ε)))
    (hu : UniqueDiffOn ℝ I) (hs : I ⊆ Icc 0 T)
    (t : Time T) (ht : t.val ∈ I) :
    Estimates.Bounded (Estimates.domain ε) n (2^(m+1) * (K*r))
      (LateProfile.graphDot ε I (graphPath h.solution) t (C.scale t)) := by
  have hF := hf.trans (le_mul_of_one_le_left h.radius hK)
  have hU := h.increment_rate (zero_le_one.trans hK) hk
  refine (h.solves.dot_bound D.small D.upper hn hR hc hu hs t ht).enlarge ?_
  rw [pow_succ,mul_assoc, two_mul, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hF (by positivity))
    (mul_le_mul_of_nonneg_left hU (by positivity))

end Clock.Budget


theorem rate_small (m : ℕ) (b : ℝ) :
    ∀ᶠ l in atTop, 2^(m+1) * (q l ^ (m+6) * sizeScale l) ≤ epsilon l ^ 2 / q l ^ b := by
  filter_upwards [(epsilon_little_o (((m+6:ℕ):ℝ)+b)
    (show (0:ℝ)<1 by norm_num)).def (show (0:ℝ)<1/2^(m+1) by positivity)] with l h
  have hq := q_pos l
  have he := epsilon_pos l
  rw [Real.rpow_add hq, Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg
    (by positivity), norm_one,mul_one,le_div_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity),sizeScale]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (epsilon l))]

namespace Prepared
variable {p : Tuning} {P : Profile p.α ε m}
    (h : Prepared P p.C H B lo hi R a l) (d : FrameData p H lo hi l)
    (ht : 0 < d.T) {X : ℝ → PreparedOld.Input p.α B l}
    (hX : ContinuousOn X (Icc 0 d.T))

theorem force_size (S : Strip T H l) (hlo : lo ≤ S.f) (hhi : S.f ≤ hi)
    (Y : C(Time T, PreparedOld.Input p.α B l)) :
    ‖((h.fieldPath S hhi Y).rows m P.small S.shearPath).force‖ ≤ sizeScale l := by
  have hs := le_mul_of_one_le_left ((h.fieldPath S hhi Y).size_nonneg m) (q_ge_one l)
  exact ((h.fieldPath S hhi Y).force_bound m P.small S.shearPath).trans
    (hs.trans ((h.source_bound S hlo hhi Y).trans (half_le_self (size_pos l).le)))


theorem window_rate (hs : d.S < d.T) (hR : 0 ≤ R) (ha : m ≤ a) (hn : n+1 ≤ m)
    {t : ℝ} (ht' : t ∈ Icc d.S d.T) :
    Estimates.Bounded (Estimates.domain ε) n (2^(m+1) * (q l ^ (m+6) * sizeScale l))
      (LateProfile.graphDot ε (Icc d.S d.T) (h.sheet d ht hX) t (d.lam t)) := by
  let S := frame d ht h.frequency
  let w := h.budget S d.frequency.1 d.frequency.2 (path hX)
  have hr := h.moment_order S d.frequency.1 hR ha
  have hi : Icc d.S d.T ⊆ Icc 0 d.T := Icc_subset_Icc_left d.time.1
  have hk := h.toReady.increment_cost S (PacketBudget.radius p.α 20 l)
    (h.size_le_one S d.frequency.1 d.frequency.2 (path hX))
  exact w.dot_rate (one_le_pow₀ (q_ge_one l)) hk
    (h.force_size S d.frequency.1 d.frequency.2 (path hX)) hn hr
    (h.window_admissible d ht hX hs).smooth (uniqueDiffOn_Icc hs) hi ⟨t,hi ht'⟩ ht'


theorem window_dot_small (p : Tuning) (P : Profile p.α ε m) (b : ℝ) :
    ∀ᶠ l in atTop, ∀ {R a} (h : Prepared P p.C H B lo hi R a l)
      (d : FrameData p H lo hi l) (ht : 0 < d.T) {X : ℝ → PreparedOld.Input p.α B l}
      (hX : ContinuousOn X (Icc 0 d.T)), d.S < d.T → 0 ≤ R → m ≤ a →
      ∀ n, n+1 ≤ m → ∀ t ∈ Icc d.S d.T,
        Estimates.Bounded (Estimates.domain ε) n (epsilon l ^ 2 / q l ^ b)
          (LateProfile.graphDot ε (Icc d.S d.T) (h.sheet d ht hX) t (d.lam t)) := by
  filter_upwards [rate_small m b] with l hv R a h d ht X hX hs hR ha n hn t ht'
  exact (h.window_rate d ht hX hs hR ha hn ht').enlarge hv

end Prepared
end GsqgSingular.SlowGraph
