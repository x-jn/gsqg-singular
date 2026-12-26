/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileRegular
public import GsqgSingular.LateProfileEstimate
public import GsqgSingular.LateIterationJet
public import GsqgSingular.PreparedYoungControl

@[expose] public section

/-!
# A sign test at the terminal point of the moving graph

The central carrier is negative on the upper band at horizontal phase
zero. Its size dominates both errors for every fixed positive margin.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open StripTimes PacketBudget
open LateProfile.Lattice (AtCenter centerSpan principal sheet sheet_eq)
open GraphLevel.Estimates (rescale)

variable {P : Moving} {G : Grid} {α ε a d K l : ℝ} {m : ℕ}
  {U : ℝ → ℂ} {g : Field}

abbrev zeroTime (P : Moving) : P.Time := ⟨0,right_mem_Icc.mpr P.interval⟩

theorem terminal_margin (hd : 0 < d) :
    ∀ᶠ l : ℝ in atTop, nextScale l ^ (-75:ℝ) * start l + epsilon l ^ 2 ≤ d * start l := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 75)).comp tendsto_next).eventually
    (ge_mem_nhds (half_pos hd))
  filter_upwards [tendsto_next.eventually_gt_atTop 0,h,eps_small zero_lt_one 0,
    PreparedYoung.small_epsilon (-78) (half_pos hd)] with l hL ha he he'
  have hs : 0 < start l := Real.rpow_pos_of_pos hL _
  have he₀ : 0 < epsilon l := Real.exp_pos _
  rw [Real.rpow_zero,one_mul] at he
  change nextScale l ^ (-75:ℝ) ≤ d/2 at ha
  have he₂ : epsilon l ^ 2 ≤ epsilon l := by
    rw [sq]
    exact mul_le_of_le_one_right he₀.le he
  refine (add_le_add (mul_le_mul_of_nonneg_right ha hs.le) (he₂.trans he')).trans ?_
  change d/2 * start l + d/2 * start l ≤ d * start l
  exact le_of_eq (by ring)

theorem terminal_center (hL : 0 < nextScale l)
    (hm : nextScale l ^ (-75:ℝ) * start l + epsilon l ^ 2 ≤ d * start l)
    (hp : ∀ y ∈ Band.I ε, d ≤ (U y).re)
    (hg : AtCenter ε m (centerSpan α l) (nextScale l ^ (-75:ℝ) * start l + epsilon l ^ 2)
      (g - principal a (start l) U)) :
    ∀ y ∈ Band.I ε, g (0,y) ≤ -(d * start l) := by
  intro y hy
  have hR : |(0:ℝ)| ≤ centerSpan α l :=
    abs_zero.trans_le (le_max_of_le_right (radius_pos α 25 l).le)
  have h := (hg (0,y) ⟨trivial,Or.inl hy⟩ hR).2 0 (Nat.zero_le _)
  rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs,Pi.sub_apply] at h
  have hv : principal a (start l) U (0,y) = start l * (-2 * (U y).re) := by
    simp [LateProfile.Lattice.principal,GraphKernel.firstWave,GraphKernel.phase]
  rw [hv] at h
  have hs : 0 < start l := Real.rpow_pos_of_pos hL _
  linarith only [(abs_le.mp h).2,hm,mul_le_mul_of_nonneg_left (hp y hy) hs.le]

theorem terminal_value {r : Row P G K (domain ε) m}
    (hd : r.Derivatives) (hm : 0 < m) (a : ℝ) {y : ℝ} (hy : y ∈ Band.I ε) :
    rescale (LateProfile.Primitive.graph 0 (sheet id r.u)) 0 a (0,y) =
      Capped.field r.v (zeroTime P) (0,y) := by
  have hs : id 0 ∈ Icc P.a 0 := right_mem_Icc.mpr P.interval
  have he : (fun x => sheet id r.u ((0,x),y)) =
      (fun x => Capped.field r.u (zeroTime P) (x,y)) :=
    funext fun x => sheet_eq r.u (t := 0) (σ := id) hs x y
  change 0 + deriv (fun x => sheet id r.u ((0,x),y)) (a*0) = _
  rw [mul_zero,zero_add,he]
  exact (hd.horizontal hm (zeroTime P) 0 (Or.inl hy)).deriv

end GsqgSingular.LateIteration
