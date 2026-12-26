module

public import GsqgSingular.PropagatorSourceLinear
public import GsqgSingular.PropagatorSourceControl

@[expose] public section

/-! # Norm properties on the domain of finite source costs -/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory Horizontal.VerticalJet
open WeightedStep (price)
open Horizontal.Capped (Grid)

variable {ε α L K P Q S f h s D : ℝ} {φ : ℝ → ℝ} {b c M : ℕ}
    {w : StripProfile α ε φ} {G : Grid}
    {F F' : ℤ → C(Icc s 0,Jet (domain ε) M)} {x : ℝ}

theorem sourceNorm_le (H : DiscardScale L P f Q S h s D)
    (hx : x ∈ sourcePrices w K L P f Q S h D b c G F) :
    sourceNorm w K L P f Q S h D b c G F ≤ x := by
  refine csInf_le ⟨0,?_⟩ hx
  rintro _ ⟨a,u,J,h₁,_,rfl⟩
  exact tsum_nonneg (fun j => (h₁ j).price_nonneg (zero_lt_one.trans_le H.large)
    (zero_le_one.trans H.divisor) (zero_le_one.trans H.early))

theorem sourcePrices_smul (H : DiscardScale L P f Q S h s D)
    (hF : (sourcePrices w K L P f Q S h D b c G F).Nonempty) (z : ℂ) :
    ‖z‖ * sourceNorm w K L P f Q S h D b c G F ∈
      sourcePrices w K L P f Q S h D b c G (z • F) := by
  obtain ⟨a,u,J,h₁,_,hs,he⟩ := sourceNorm_least H hF
  refine ⟨fun j => ‖z‖ * a j,fun j => ‖z‖ * u j,fun j n => ‖z‖ * J j n,
    fun j => (h₁ j).smul z,?_,?_⟩
  · simp only [price_smul]
    exact hs.mul_left _
  simp only [price_smul,tsum_mul_left,he]

theorem sourcePrices_add (H : DiscardScale L P f Q S h s D)
    (hF : (sourcePrices w K L P f Q S h D b c G F).Nonempty)
    (hF' : (sourcePrices w K L P f Q S h D b c G F').Nonempty) :
    sourceNorm w K L P f Q S h D b c G F + sourceNorm w K L P f Q S h D b c G F' ∈
      sourcePrices w K L P f Q S h D b c G (F+F') := by
  obtain ⟨a,u,J,h₁,_,hs,he⟩ := sourceNorm_least H hF
  obtain ⟨a',u',J',h₂,_,hs',he'⟩ := sourceNorm_least H hF'
  refine ⟨fun j => a j + a' j,fun j => u j + u' j,fun j => J j + J' j,
    fun j => (h₁ j).add (h₂ j),?_,?_⟩
  · simp only [price_add]
    exact hs.add hs'
  simp only [price_add,he,he']
  exact (hs.tsum_add hs').symm

theorem sourceNorm_smul (H : DiscardScale L P f Q S h s D)
    (hF : (sourcePrices w K L P f Q S h D b c G F).Nonempty) (z : ℂ) :
    sourceNorm w K L P f Q S h D b c G (z • F) =
      ‖z‖ * sourceNorm w K L P f Q S h D b c G F := by
  have hzF := sourcePrices_smul H hF z
  refine le_antisymm (sourceNorm_le H hzF) ?_
  have he : (sourcePrices w K L P f Q S h D b c G (z • F)).Nonempty := ⟨_,hzF⟩
  by_cases hz : z = 0
  · rw [show ‖z‖ = 0 by rw [hz,norm_zero],zero_mul]
    exact sourceNorm_nonneg H he
  have hi := sourceNorm_le H (sourcePrices_smul H he z⁻¹)
  rw [inv_smul_smul₀ hz,norm_inv,inv_mul_eq_div] at hi
  exact (le_div_iff₀' (norm_pos_iff.mpr hz)).mp hi

theorem sourceNorm_add (H : DiscardScale L P f Q S h s D)
    (hF : (sourcePrices w K L P f Q S h D b c G F).Nonempty)
    (hF' : (sourcePrices w K L P f Q S h D b c G F').Nonempty) :
    sourceNorm w K L P f Q S h D b c G (F+F') ≤
      sourceNorm w K L P f Q S h D b c G F + sourceNorm w K L P f Q S h D b c G F' :=
  sourceNorm_le H (sourcePrices_add H hF hF')

theorem sourceNorm_eq_zero (H : DiscardScale L P f Q S h s D) (hK : 0 ≤ K)
    (hF : (sourcePrices w K L P f Q S h D b c G F).Nonempty) :
    sourceNorm w K L P f Q S h D b c G F = 0 ↔ F = 0 := by
  constructor
  · intro hz
    funext j
    have hb := sourceNorm_mode H hK hF j
    rw [hz,mul_zero] at hb
    exact norm_le_zero_iff.mp hb
  · intro hz
    have he := sourceNorm_smul H hF 0
    have hzero : (0 : ℂ) • F = F := by
      funext j
      refine ContinuousMap.ext fun t => ?_
      change (0:ℂ) • F j t = F j t
      rw [hz]
      exact smul_zero _
    rwa [hzero,norm_zero,zero_mul] at he

end GsqgSingular.Propagator
