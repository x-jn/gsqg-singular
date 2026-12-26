/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeScale
public import GsqgSingular.Horizontal.LatticeFreeGraph

@[expose] public section

/-!
# Relative scale variation with one free input

The same free input can be measured by either its supremum or its
weighted L² norm. The relative variation is charged only once.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet GraphKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W V : Weights T} {U : ι → Weights T}
    {m : ℕ} {ε L η : ℝ} {D : KernelData ε m}

theorem tau_sub_rev (q f g : ℝ → ℂ) :
    tau q (fun y => f y - g y) = tau q (fun y => g y - f y) := by
  unfold tau
  apply congrArg Real.sqrt
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [norm_sub_rev]

def variationFreeCost (D : KernelData ε m) (L η : ℝ) (n : ℕ) :=
  2 * (32*D.c*(5+L)*32^(n-1)*η) * D.Q * ∫ z, majorant D.α z ∂strip

namespace Variation
variable (h : Variation D W V L η)

omit [CompactSpace T] in
include h in
theorem free_nonneg (n : ℕ) : 0 ≤ variationFreeCost D L η n := by
  have hc := D.hc
  have hq := (Strong.profile D).nonneg
  have hl := h.cutoff.nonneg
  have he := h.nonneg
  exact mul_nonneg (by positivity) (integral_nonneg (majorant_nonneg _))

variable [FirstCountableTopology T] [Nonempty ι]

def family (G : Grid) (h : Variation D W V L η)
    (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t)
    (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t) : Family G U W (domain ε) m :=
  lift G W (fun k => D.kernel W (fun i => G.freq (k i)) -
    D.kernel V (fun i => G.freq (k i)))
    (D.scaleCost L η (Fintype.card ι)) (D.scaleCost_nonneg h.cutoff.nonneg h.nonneg _) hω hρ hw
    (fun k v t => D.scale_kernel W V h.cutoff t (h.ratio t) (h.change t)
      (fun i => G.freq (k i)) v)

variable (u : ∀ l, Space G K (U l) (domain ε) m) (i : ι)
    (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t)
    (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t)

theorem free :
    (h.family G hω hρ hw).Pair D u i (variationFreeCost D L η (Fintype.card ι)) := by
  refine Family.pair D u i _ hω (h.free_nonneg _) fun k t => ?_
  let Z := D.tuple (W.ω_pos t).le (fun l => G.freq (k l)) (fun l => coeff (u l) (k l) t)
  let Y := D.tuple (V.ω_pos t).le (fun l => G.freq (k l)) (fun l => coeff (u l) (k l) t)
  let r := V.ω t / W.ω t
  have hd : |r-1| ≤ η := by
    unfold r
    rw [div_sub_one (W.ω_pos t).ne', abs_div, abs_of_pos (W.ω_pos t),
      div_le_iff₀ (W.ω_pos t)]
    exact h.change t
  have he : (Z.rescale r (h.ratio t)).base = Y.base := by
    funext y
    change mode Z.α Z.c Z.χ Z.q (r * W.ω t) Z.k (fun l => value 0 (Z.u l)) y =
      mode Z.α Z.c Z.χ Z.q (V.ω t) Z.k (fun l => value 0 (Z.u l)) y
    rw [show r * W.ω t = V.ω t from div_mul_cancel₀ _ (W.ω_pos t).ne']
  have hc : 2*variationCost Z.c L r (Fintype.card ι)*Z.Q *
      (∏ j ∈ Finset.univ.erase i, A Z.ω (Z.k j) (Z.u j)) * (∫ z, majorant Z.α z ∂strip) ≤
      variationFreeCost D L η (Fintype.card ι) * other u i W k t := by
    rw [mul_right_comm (2 * _ * Z.Q)]
    change _ * other u i W k t ≤ _
    apply mul_le_mul_of_nonneg_right _ (other_nonneg u i W k t)
    have hn := D.hc
    have hq := (Strong.profile D).nonneg
    have hl := h.cutoff.nonneg
    have hi : 0 ≤ ∫ z, majorant D.α z ∂strip := integral_nonneg (majorant_nonneg _)
    simp only [variationCost,variationFreeCost,Z,KernelData.tuple]
    gcongr
  have hf := Z.scale_free h.cutoff (h.ratio t) i
  dsimp only at hf
  rw [he] at hf
  refine ⟨fun y => Z.base y - Y.base y,?_,?_,?_⟩
  · intro y
    rw [component_eq _ _ (Nat.zero_le m)]
    exact congrArg₂ (· - ·) (Z.output_apply y) (Y.output_apply y)
  · intro y hy
    rw [norm_sub_rev]
    exact (hf.1 y hy).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  · rw [tau_sub_rev]
    exact hf.2.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))

end Variation
end GsqgSingular.Horizontal.Capped
