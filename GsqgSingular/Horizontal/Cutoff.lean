/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.GraphSeries
public import GsqgSingular.Horizontal.Comparison
public import GsqgSingular.GraphKernelBounds

@[expose] public section

/-!
# Cutoff error in the analytic Banach norm

The cutoff is one on an interval of radius R. The error retains the
integral tail of the singular kernel at every order of the series, also
after summing all nonlinear contributions.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.Horizontal

namespace Series

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {p p' : FormalMultilinearSeries ℂ X X} {m : ℕ} {B B' C A r : ℝ}

/-- Uniform second-order error for two series compared in every slot. -/
theorem comparison (hp : Bound p m B A) (hp' : Bound p' m B' A)
    (h₀ : p 0 = 0) (h₁ : p 1 = 0) (h₀' : p' 0 = 0) (h₁' : p' 1 = 0)
    (hC : 0 ≤ C) (he : ∀ (n : ℕ) (u : Fin (n+2) → X),
      ‖p (n+2) u - p' (n+2) u‖ ≤
        C * ((↑(n+2) : ℝ) + 1)^m * A^(n+2) * ∏ i, ‖u i‖)
    (hr : A*r < 1) {x : X} (hx : ‖x‖ ≤ r) :
    ‖p.sum x - p'.sum x‖ ≤ constant m C A r * ‖x‖^2 := by
  have ha := hp.A_nonneg
  have hz : (p-p') 0 = 0 := by rw [FormalMultilinearSeries.sub_apply, h₀, h₀', sub_zero]
  have ho : (p-p') 1 = 0 := by rw [FormalMultilinearSeries.sub_apply, h₁, h₁', sub_zero]
  have hb : Bound (p-p') m C A := by
    refine ⟨hC,ha,?_⟩
    intro n
    match n with
    | 0 => rw [hz, norm_zero]; positivity
    | 1 => rw [ho, norm_zero]; positivity
    | n+2 => exact ContinuousMultilinearMap.opNorm_le_bound (by positivity) (he n)
  have hl := (mul_le_mul_of_nonneg_left hx ha).trans_lt hr
  have hs : (p-p').sum x = p.sum x - p'.sum x :=
    (p.summable (x := x) (by simpa using hp.in_radius hl)).tsum_sub
      (p'.summable (x := x) (by simpa using hp'.in_radius hl))
  rw [← hs]
  exact hb.quadratic hr hz ho hx

/-- Exact homogeneity of the comparison constant in the coefficient prefactor. -/
theorem constant_mul (m : ℕ) (b c a r : ℝ) :
    constant m (b*c) a r = b * constant m c a r := by
  unfold constant majorant
  rw [← tsum_mul_left]
  exact tsum_congr fun n => by ring

end Series

namespace KernelData
open VerticalJet GraphKernel Weights

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {m : ℕ} {ε R : ℝ} {μ : Measure ℝ} (D : KernelData ε m) (W : Weights T)

/-- The same profile with no horizontal cutoff. -/
def full : KernelData ε m :=
  { D with
    χ := fun _ => 1
    cutoff := measurable_const
    bound := by simp }

def cutoffCost (R : ℝ) := (m+1 : ℝ) * D.c * D.Q * (6 * tailMass D.α R)

theorem cutoffCost_nonneg (hR : 0 < R) : 0 ≤ D.cutoffCost R := by
  have hq := (D.weight.profile (Nat.zero_le _)).nonneg
  have hc := D.hc
  have hα := sub_pos.mpr D.ha
  unfold cutoffCost tailMass
  positivity

omit [CompactSpace T] in
theorem cutoff_kernel (hR : 0 < R) (hsame : ∀ r, |r| ≤ R → D.χ r = 1)
    (hχ : ∀ r, D.χ r ∈ Icc (0:ℝ) 1)
    (k : ι → ℝ) (u : ι → C(T, Jet (domain ε) m)) (t : T) :
    A (W.ω t) (∑ i, k i) (D.kernel W k u t - D.full.kernel W k u t) ≤
      D.cutoffCost R * (Fintype.card ι + 1 : ℝ)^m * 8^Fintype.card ι *
        ∏ i, A (W.ω t) (k i) (u i t) := by
  refine ((D.tuple (W.ω_pos t).le k (fun i => u i t)).cutoff_total hR hsame hχ).trans_eq ?_
  simp only [cutoffCost, tuple]
  ring

set_option synthInstance.maxHeartbeats 120000

variable {D W} {p p' : FormalMultilinearSeries ℂ (Strip W μ ε m) (Strip W μ ε m)}

set_option maxHeartbeats 800000 in
/-- The whole nonlinear part has the gain R^(1-α), without any radius loss. -/
theorem Represents.cutoff [SigmaFinite μ] (h : D.Represents W μ p)
    (h' : D.full.Represents W μ p') (hμ : SumMeasure μ) (hw : ∀ t, W.w t ≤ 1)
    (hR : 0 < R) (hsame : ∀ r, |r| ≤ R → D.χ r = 1) (hχ : ∀ r, D.χ r ∈ Icc (0:ℝ) 1)
    {r : ℝ} (hr : 8*r < 1) {x : Strip W μ ε m} (hx : ‖x‖ ≤ r) :
    ‖p.sum x - p'.sum x‖ ≤ Series.constant m (D.cutoffCost R) 8 r * ‖x‖^2 := by
  have hc := D.cutoffCost_nonneg hR
  refine Series.comparison h.bounds h'.bounds h.zero h.one h'.zero h'.one hc ?_ hr hx
  intro n u
  obtain ⟨hi,ht⟩ := h.coefficient n u
  obtain ⟨hi',ht'⟩ := h'.coefficient n u
  refine norm_tuple_difference (μ := fun _ : Fin (n+2) => μ) (U := fun _ => W)
    (hμ _ (by omega)) (fun _ _ => le_rfl) (fun t => ?_) (by positivity) u hi hi' ht ht' ?_
  · rw [Fin.prod_const]
    exact pow_le_of_le_one (W.w_pos t).le (hw t) (by omega)
  · refine ae_of_all _ fun k t => ?_
    have ht := D.cutoff_kernel W hR hsame hχ k (inputs u k) t
    rw [Fintype.card_fin] at ht
    exact ht

end KernelData
end GsqgSingular.Horizontal
