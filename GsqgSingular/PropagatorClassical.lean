module

public import GsqgSingular.PropagatorLift
public import GsqgSingular.PropagatorVertical

@[expose] public section

/-! # Classical equations on the closed vertical bands

For a continuous source the ODE holds at every time in the one-sided
sense. Point evaluation gives the physical kernel equation at every
height of either closed band, including the four endpoints.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Horizontal Horizontal.VerticalJet
open Hyperplane (Schedule)

variable {a b s t : ℝ}

theorem Solves.deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {X F : ℝ → E} {x : E}
    (hX : Solves A F a b s x X) (hA : ContinuousOn A (Icc a b))
    (hF : ContinuousOn F (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt X (A t (X t) + F t) (Icc a b) t := by
  have he := solves_unique hA (hF.intervalIntegrable_of_Icc (hs.1.trans hs.2)) hs hX
    (solve_solves hA hF hs x)
  have hd := solve_deriv hA hF hs x t ht
  rw [← he ht] at hd
  exact hd.congr_of_mem (fun _ hr => he hr) ht

namespace StripProfile

variable {α ε k d : ℝ} {φ : ℝ → ℝ} {M : ℕ} (w : StripProfile α ε φ) (S : Schedule a b d)
    {N X : ℝ → Jet (domain ε) M} {x : Jet (domain ε) M}

theorem jet_deriv (hX : Solves (w.jetField S M k) (jetForcing S k N) a b s x X)
    (hN : ContinuousOn N (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt X (w.jetField S M k t (X t) + jetForcing S k N t) (Icc a b) t := by
  refine hX.deriv (w.jetField_continuousOn S M k) ?_ hs ht
  exact (continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn (S.cont_lam.mul continuousOn_const))).smul hN

theorem point_deriv (hX : Solves (w.jetField S M k) (jetForcing S k N) a b s x X)
    (hN : ContinuousOn N (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (y : domain ε) :
    HasDerivWithinAt (fun r => value 0 (X r) y)
      (GraphKernel.generator α φ (S.lam t*k) (value 0 (X t)) y -
        Complex.I*((S.lam t*k:ℝ):ℂ)*((S.shear t*y:ℝ):ℂ)*value 0 (X t) y +
        Complex.I*((S.lam t*k:ℝ):ℂ)*value 0 (N t) y) (Icc a b) t := by
  let T := jetAt (domain ε) M 0 y
  have hv (u : Jet (domain ε) M) : value 0 u y = T u := by
    rw [value,Compactness.rep_of_mem _ y.property]
    rfl
  have hd := T.hasFDerivAt.comp_hasDerivWithinAt t (w.jet_deriv S hX hN hs ht)
  rw [show (fun r => value 0 (X r) y) = T ∘ X from funext fun r => hv (X r)]
  apply hd.congr_deriv
  rw [map_add]
  congr 1
  · change component (domain ε) M 0 (w.generatorCLM M (S.lam t*k) (S.shear t) (X t)) y = _
    rw [component_eq _ _ (Nat.zero_le M)]
    exact w.generatorCLM_apply _ _ _ y
  · change component (domain ε) M 0 (jetForcing S k N t) y = _
    rw [jetForcing,map_smul,smul_apply,smul_eq_mul,
      value,Compactness.rep_of_mem _ y.property]

end StripProfile
end GsqgSingular.Propagator
