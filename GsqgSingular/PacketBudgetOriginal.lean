/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetPotential

@[expose] public section

/-!
# From primitive increments to the original graph potential

The two evaluations use the same Green kernel and unperturbed
profile. The frozen graph has a window which is constant in the
integration variable but equal to the live window at the observation
point. Their reference potentials cancel.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory
open GraphKernel (Tuple strip Agrees)

variable {I : Type*} [Fintype I] {a m : ℕ} {B K ρ Ω u : ℝ}
    {Y : I → ℝ} {η : ℝ → ℂ} {H : ℝ → ℝ → ℝ}

def maskedGraph (T : Tuple I m) (η : ℝ → ℂ) (j : I → ℕ) (z : Point) :=
  (∑ i, slot η (j i) (T.k i) (T.u i) z.1 z.2).re

theorem graph_measurable (T : Tuple I m) (j : I → ℕ) (hη : Measurable η) :
    Measurable (maskedGraph T η j) := by
  unfold maskedGraph
  refine Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun i _ => ?_)
  unfold slot
  refine Measurable.mul (Measurable.mul ?_ ((hη.comp measurable_fst).pow_const _))
    ((GraphKernel.value_measurable _ _).comp measurable_snd)
  unfold GraphKernel.phase
  fun_prop

theorem jump_eq (T : Tuple I m) (η : ℝ → ℂ) (j : I → ℕ) (x y : ℝ) :
    realJump T η j x y = GraphKernel.displacement T.ω (maskedGraph T η j) (x,y) := by
  funext z
  rw [realJump,jumpSum,Finset.sum_sub_distrib,Complex.sub_re]
  rfl

def actualPotential (T : Tuple I m) (H : ℝ → ℝ → ℝ) (η : ℝ → ℂ) (j : I → ℕ) :=
  GraphLevel.graphPotential H T.ω (fun y => (T.q y).re) (maskedGraph T η j)

theorem graph_increment (T : Tuple I m) (j : I → ℕ)
    (hH : Agrees H T.α T.c T.χ) (hq : ∀ z, (T.q z).im = 0)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΩ : 1 ≤ Ω) (h : T.ω ≤ Ω)
    (hη : regularMask B η) (ht : ∀ i, chargedInput T a K ρ Ω i ≤ u * Y i)
    (hr : u * ∑ i, commMass B j Y i ≤ 1/8) (x : ℝ) (y : domain T.ε) :
    (∫ z, jumpPotential T η j x y z ∂strip) =
      ((actualPotential T H η j (x,y) -
        GraphLevel.graphPotential H T.ω (fun z => (T.q z).re) 0 (x,y) : ℝ) : ℂ) := by
  have hs := jump_small T j hB hK hρ hΩ h hη ht hr x y
  rw [jump_eq] at hs
  have hp : Continuous (fun z => (T.q z).re) := Complex.continuous_re.comp T.profile.continuous
  have hb (z) : |(T.q z).re| ≤ T.Q := (Complex.abs_re_le_norm _).trans (T.profile.bound z)
  have hz (z) (hn : z ∉ domain T.ε) : (T.q z).re = 0 := by
    rw [T.profile.support z hn,Complex.zero_re]
  have he : (fun z => ((T.q z).re:ℂ)) = T.q := by
    funext z
    exact Complex.ext rfl (by rw [Complex.ofReal_im,hq])
  have hm := GraphKernel.increment_integral (x := (x,(y:ℝ))) (ω := T.ω)
    (B := 1 / 16) (L := 1 / 16) T.ha T.hb hH T.cutoff T.bound hp hb hz
    (GraphKernel.domain_width T.upper y.property) (graph_measurable T j hη.1) hs (by norm_num)
  rw [he] at hm
  unfold jumpPotential
  rw [jump_eq]
  exact hm

theorem original_extract (T : Tuple I m) (j : I → ℕ)
    (hH : Agrees H T.α T.c T.χ) (hq : ∀ z, (T.q z).im = 0)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΩ : 1 ≤ Ω) (h : T.ω ≤ Ω)
    (hη : regularMask B η) (ht : ∀ i, chargedInput T a K ρ Ω i ≤ u * Y i)
    (hr : u * ∑ i, commMass B j Y i ≤ 1/8) (x : ℝ) (y : domain T.ε)
    {Z : ℂ} (he : Z = ((u⁻¹:ℝ):ℂ) *
      ((∫ z, jumpPotential T η j x y z ∂strip) -
        ∫ z, jumpPotential T (fun _ => η x) j x y z ∂strip)) :
    Z = ((u⁻¹:ℝ):ℂ) * ((actualPotential T H η j (x,y) -
        actualPotential T H (fun _ => η x) j (x,y) : ℝ) : ℂ) := by
  rw [he,graph_increment T j hH hq hB hK hρ hΩ h hη ht hr x y,
    graph_increment T j hH hq hB hK hρ hΩ h (regular_frozen hB hη x) ht hr x y,
    ← Complex.ofReal_sub,sub_sub_sub_cancel_right]

end GsqgSingular.PacketBudget
