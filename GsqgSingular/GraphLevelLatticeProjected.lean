/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeDiscard
public import GsqgSingular.GraphLevelLatticeResponse

@[expose] public section

/-!
# The moving equation before and after recovering the physical time

The selected source has the same derivative as the unprojected
source plus the negative derivative of its complement. The derivative
in the original clock includes the same factor ν on both terms.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open Propagator (StripProfile signedProfile)
open Hyperplane (Schedule)
open WeightedStep (IsResponse)

variable {α ε a d Q : ℝ} {φ : ℝ → ℝ} {m n : ℕ}
    {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    (w : StripProfile α ε φ) (S : Schedule a 0 d)
    {I : Set ℤ} {u F : Space G K W (domain ε) m}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

def sourcePotential (ha : a ≤ 0) (α : ℝ) (φ : ℝ → ℝ) (S : Schedule a 0 d)
    (u F : Space G K W (domain ε) m) (s : Window a) (y x : ℝ) : ℝ :=
  frozenPotential α φ S u s x y - S.shear s*y*graph ha u ((s,x),y) + graph ha F ((s,x),y)

theorem sourcePotential_eq (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (ha : a ≤ 0) (u F : Space G K W (domain ε) m) (s : Window a)
    {y : ℝ} (hy : y ∈ bands ε) :
    sourcePotential ha α φ S u F s y =
      fun x => graph ha (linear w S hp u + F) ((s,x),y) := by
  let z : domain ε := ⟨y,bands_eq_domain ε ▸ hy⟩
  funext x
  exact ((graph_add ha _ _ s x y).trans
    (congrArg (· + graph ha F ((s,x),y)) (graph_linear w S ha hp u s x z))).symm

theorem sourcePotential_sub (ha : a ≤ 0) (I : Set ℤ)
    (u F : Space G K W (domain ε) m) (s : Window a) (y : ℝ) :
    sourcePotential ha α φ S u (selected I F) s y =
      sourcePotential ha α φ S u F s y -
        (fun x => graph ha (F - selected I F) ((s,x),y)) := by
  funext x
  rw [Pi.sub_apply,eq_sub_iff_add_eq]
  unfold sourcePotential
  rw [add_assoc,← graph_add,add_comm (selected I F),sub_add_cancel]

theorem projected_equation (ha : a ≤ 0) (hm : 0 < m)
    (h : ∀ i, IsResponse w S (G.freq i) (coeff (selected I F) i) (coeff u i))
    (s : Window a) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    HasDerivWithinAt (fun r => graph ha u ((r,x),y))
      (S.lam s * deriv (sourcePotential ha α φ S u F s y) x +
        projectionError ha I F (S.lam s) s x y) (Window a) s := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet w.bump m
  have hn : 0+1 ≤ m := hm
  have hs := equation_of_atoms w S ha hm h s x y hy
  change HasDerivWithinAt _ (S.lam s *
    deriv (sourcePotential ha α φ S u (selected I F) s y) x) _ _ at hs
  rw [sourcePotential_sub S ha I u F s y,sourcePotential_eq w S hQ ha u F s hy] at hs
  have ha₁ := horizontal ha hn (linear w S hQ u + F) s x hy
  have ha₂ := horizontal ha hn (F - selected I F) s x hy
  rw [(ha₁.sub ha₂).deriv,mul_sub,sub_eq_add_neg,← neg_mul] at hs
  rw [sourcePotential_eq w S hQ ha u F s hy,ha₁.deriv,projectionError,ha₂.deriv]
  exact hs

theorem projected_clock (ha : a ≤ 0) (hm : 0 < m)
    (h : ∀ i, IsResponse w S (G.freq i) (coeff (selected I F) i) (coeff u i))
    {σ : ℝ → ℝ} {J : Set ℝ} {t ν : ℝ} (hs : HasDerivWithinAt σ ν J t)
    (hσ : MapsTo σ J (Window a)) (ht : t ∈ J) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    let s : Window a := ⟨σ t,hσ ht⟩
    HasDerivWithinAt (fun r => graph ha u ((σ r,x),y))
      (ν * S.lam s * deriv (sourcePotential ha α φ S u F s y) x +
        projectionError ha I F (ν*S.lam s) s x y) J t := by
  intro s
  have he := (projected_equation w S ha hm h s x hy).comp (h := σ) t hs hσ
  convert he using 1
  · rfl
  · unfold projectionError
    ring

end GsqgSingular.GraphLevel.Lattice
