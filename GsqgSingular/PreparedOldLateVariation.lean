/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldLateInput
public import GsqgSingular.LateIterationSpace
public import GsqgSingular.YoungStripLateSeries

@[expose] public section

/-!
# Continuous substitution on the common interval

The cutoff moves, but the lower frequency bound confines all active
indices to one finite set. At each index the compact-open estimate is
taken on the product of the time interval and the complex disc.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

open Real Set Filter
open scoped ENNReal Topology ContDiff
namespace GsqgSingular.PreparedOld.Late
open Horizontal Horizontal.VerticalJet
open StripTimes (q q_pos epsilon nextScale)
open PacketBudget (boxSize cap)
open PeriodicYoung (target)
open YoungStrip.Late (Family price)

variable {α C₀ C H ε l lo A : ℝ} {m : ℕ}
open LateIteration (uniform Common)
open YoungStrip.Late (Bound)
variable {X : Type*} [TopologicalSpace X]
    {I : Set ℝ} [CompactSpace I] {G : Capped.Grid}
    {F : X → Family I} {B : X → ℤ → ℝ}

def Varies (F : X → Family I) : Prop :=
  ∀ j, Continuous fun p : X × I × Disc => F p.1 p.2.1 j p.2.2

def finiteModes (F : X → Family I) : Prop :=
  ∃ s : Finset ℤ, ∀ a t j, j ∉ s → F a t j = 0

variable (G m) in
theorem Varies.distance (hF : Varies F) (hf : finiteModes F) (x : X) :
    ∃ D : X → ℤ → ℝ,
      (∀ a, Bound G 0 (uniform I) m (F a - F x) (D a)) ∧
      Tendsto (fun a => ∑' j, D a j) (𝓝 x) (𝓝 0) := by
  let _ : CompactSpace Disc := compact_disc
  obtain ⟨s,hs⟩ := hf
  let V (j : ℤ) := ContinuousMap.curry (⟨_,hF j⟩ : C(X × I × Disc,ℂ))
  let D := fun a j => P 1 (G.freq j)^m * ‖V j a - V j x‖
  have h₀ (j : ℤ) : 0 ≤ P 1 (G.freq j)^m :=
    pow_nonneg (P_nonneg zero_le_one _) _
  have hout (a : X) (j : ℤ) (hj : j ∉ s) : D a j = 0 := by
    have he : V j a = V j x := by
      refine ContinuousMap.ext fun p => ?_
      change F a p.1 j p.2 = F x p.1 j p.2
      rw [hs a p.1 j hj,hs x p.1 j hj]
    simp [D,he]
  refine ⟨D,fun a => ⟨fun j => mul_nonneg (h₀ j) (norm_nonneg _),
    summable_of_ne_finset_zero (hout a),?_⟩,?_⟩
  · intro t j z hz
    rw [price,show (uniform I).ρ t = 0 from rfl,zero_mul,exp_zero,one_mul]
    exact mul_le_mul_of_nonneg_left
      ((V j a - V j x).norm_coe_le_norm (t,⟨z,disc_le hz⟩)) (h₀ j)
  · have hc : Continuous fun a => ∑ j ∈ s, D a j :=
      continuous_finsetSum _ fun j _ => continuous_const.mul
        (((V j).continuous.sub continuous_const).norm)
    have he (a : X) : (∑' j, D a j) = ∑ j ∈ s, D a j := tsum_eq_sum (hout a)
    simp_rw [he]
    simpa only [D,sub_self,norm_zero,mul_zero,Finset.sum_const_zero] using hc.tendsto x

theorem Varies.compose_continuous (hF : Varies F) (hf : finiteModes F)
    (hi : ∀ a, YoungStrip.Late.Input G 0 (uniform I) ε m (F a) (B a))
    {u : X → Common I G (domain ε) m} (hu : Continuous u) (hs : ∀ a, ‖u a‖ ≤ 1/32) :
    Continuous fun a => (hi a).compose (u a) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨D,hD,ht⟩ := hF.distance (G := G) (m := m) hf x
  have hc := YoungStrip.Late.constant_pos m
  have h₁ := ((hi x).analyticAt (hs x)).continuousAt.comp (hu.continuousAt (x := x))
  rw [Metric.continuousAt_iff'] at h₁ ⊢
  intro d hd
  filter_upwards [ht.eventually (gt_mem_nhds (div_pos (half_pos hd) hc)),
    h₁ _ (half_pos hd)] with a ha he
  rw [dist_eq_norm] at he ⊢
  have hw := ((hi a).param (hi x) (hD a) (hs a)).trans_lt ((lt_div_iff₀' hc).mp ha)
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((hi x).compose (u a)) _).trans_lt
    ((add_lt_add hw he).trans_eq (add_halves d))

variable {R : X → I → Input α C₀ l} {L U : X → I → ℝ}

omit [CompactSpace I] in
theorem Platform.varies (p : Platform α C C₀ H lo l)
    (hR : Continuous (Function.uncurry R)) (hL : Continuous (Function.uncurry L))
    (hU : Continuous (Function.uncurry U)) :
    Varies (fun a => signal C H (R a) (L a) (U a)) := by
  intro j
  have he : Continuous (fun z : X × I × Disc => (z.1,z.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  exact signal_joint p.1 p.2.1 p.2.2.2.1 (hR.comp he) (hL.comp he) (hU.comp he)
    (continuous_subtypeVal.comp continuous_snd.snd) C H j

omit [TopologicalSpace X] [CompactSpace I] in
theorem Platform.finite (p : Platform α C C₀ H lo l) (hL : ∀ a t, lo ≤ L a t)
    (R : X → I → Input α C₀ l) (U : X → I → ℝ) :
    finiteModes (fun a => signal C H (R a) (L a) (U a)) := by
  refine ⟨modes (cutoff α C C₀ l) (spacing H l lo),fun a t j hj =>
    signal_out H p.2.2.2.2.1 (R a) (L a) (U a) t j ?_⟩
  rw [← mesh_freq]
  exact (not_le.mp fun h => hj (mem_modes
    (div_pos p.2.2.1 (PacketBudget.cells_pos H l))
    (div_le_div_of_nonneg_right (hL a t) (PacketBudget.cells_pos H l).le) h)).le

end GsqgSingular.PreparedOld.Late
