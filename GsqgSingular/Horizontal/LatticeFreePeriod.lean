/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticePeriod
public import GsqgSingular.Horizontal.LatticeFreeGraph
public import GsqgSingular.GraphLevelModeWeight

@[expose] public section

/-!
# The periodic correction with one free slot

Both seminorms on the free input retain the improved power of the
period at each degree. No modes are removed before convolution.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set MeasureTheory
open scoped ENNReal Real
namespace GsqgSingular.Horizontal.Capped
open VerticalJet GraphKernel
open GraphLevel (errorSize errorRatio errorSize_nonneg errorRatio_pos)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {U : ι → Weights T}
    {m : ℕ} {ε : ℝ} (D : GraphLevel.ErrorMode.Family ε m)

def periodFreeCost (n : ℕ) :=
  D.Q * errorSize D.α * 2^n * (errorRatio D.L ^ (n-1) * (6 * tailMass D.α (D.L/2)))

theorem periodFreeCost_nonneg (n : ℕ) : 0 ≤ periodFreeCost D n := by
  have hq := (Strong.profile D.toKernelData).nonneg
  have hc := errorSize_nonneg D.ha D.hb
  have hd := errorRatio_pos D.period.pos
  have ht : 0 ≤ 6 * tailMass D.α (D.L/2) := by
    rw [← GraphKernel.integral_tail D.ha (half_pos D.period.pos)]
    exact integral_nonneg (GraphLevel.ErrorMode.tail_nonneg _ _)
  unfold periodFreeCost
  positivity

theorem periodFreeCost_eq (n : ℕ) :
    periodFreeCost D (n+1) =
      D.Q * errorSize D.α * 2^(n+1) *
        ((6 * 2 * (1 + 1/(D.α-1)) / (2:ℝ)^(1-D.α)) *
          (2*(32*π + 4))^n * D.L^(1-D.α-(n:ℝ))) := by
  rw [periodFreeCost, Nat.add_sub_cancel, GraphLevel.ErrorMode.cost_formula D.period]

omit [Fintype ι] in
theorem period_inputs (Z : GraphKernel.Tuple ι m) (i : ι) :
    GraphLevel.ErrorMode.Bounded (fun l => value 0 (Z.u l)) (Z.cost i) := by
  refine ⟨fun _ => value_measurable _ _, fun l y => ?_⟩
  by_cases hl : l = i
  · subst l
    rw [GraphKernel.Tuple.cost,ite_eq_left rfl]
    exact value_le _ _ _
  · rw [GraphKernel.Tuple.cost,ite_eq_right hl]
    exact (value_le 0 (Z.u l) y).trans ((norm_component_le _ _ 0 (Z.u l)).trans
      (norm_le_A Z.scale (Z.k l) (Z.u l)))

variable [FirstCountableTopology T] [Nonempty ι]
    (u : ∀ l, Space G K (U l) (domain ε) m) (i : ι)
    (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t)
    (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t)

theorem correction_free :
    (errorFamily G W D hω hρ hw).Pair D.toKernelData u i (periodFreeCost D (Fintype.card ι)) := by
  refine Family.pair D.toKernelData u i _ hω (periodFreeCost_nonneg D _) fun k t => ?_
  let Z := D.toKernelData.tuple (W.ω_pos t).le (fun l => G.freq (k l)) (fun l => coeff (u l) (k l) t)
  let M := GraphLevel.ErrorMode.mode D.α D.L D.δ D.q Z.ω Z.k (fun l => value 0 (Z.u l))
  have hb := period_inputs Z i
  have hp : GraphKernel.Profile (domain ε) D.q D.Q := Strong.profile D.toKernelData
  refine ⟨M,?_,?_,?_⟩
  · intro y
    rw [component_eq _ _ (Nat.zero_le m)]
    exact GraphLevel.ErrorMode.output_apply Z D.period y
  · intro y _
    have h := GraphLevel.ErrorMode.mode_bound D.period hp hb i zero_le_one
      (fun z => (one_mul _).trans_le (hb.delta_le Z.ω Z.k y z i))
    rw [one_mul,GraphLevel.ErrorMode.size,Z.prod_cost] at h
    have hc (a b : ℝ) :
        D.Q * errorSize D.α * errorRatio D.L ^ (Fintype.card ι - 1) * 2^Fintype.card ι *
          (a * b) * (6 * tailMass D.α (D.L/2)) =
        periodFreeCost D (Fintype.card ι) * b * a := by
      unfold periodFreeCost
      ring
    exact h.trans_eq (hc ‖component (domain ε) m 0 (coeff (u i) (k i) t)‖ (other u i W k t))
  · have h := (GraphLevel.ErrorMode.mode_tau D.period
      (isCompact_iff_compactSpace.mpr inferInstance) hp Z.ω Z.k hb i).2
    rw [GraphLevel.ErrorMode.cost,Z.erase_cost] at h
    refine h.trans_eq ?_
    have he : (2:ℝ)^Fintype.card ι = (2:ℝ)^(Fintype.card ι-1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
    simp only [periodFreeCost,he,other,Z,KernelData.tuple]
    ring

end GsqgSingular.Horizontal.Capped
