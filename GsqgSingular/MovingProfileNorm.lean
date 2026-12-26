/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileClock
public import GsqgSingular.LateProfile
public import GsqgSingular.LateProfileTime

@[expose] public section

/-! # Global and differentiated graph estimates for the physical packet -/

noncomputable section
open Set
namespace GsqgSingular.MovingProfile

open TimeChange (clock)
open StripTimes (epsilon)
open GraphLevel (Event bands)
open GraphLevel.Estimates (domain rescale Bounded)
open LateProfile (Thin graphDot)

def graphNorm (e D l a T S f B : ℝ) (v lam : ℝ → ℝ) (Z : Event → ℝ) : Prop :=
  ∀ t ∈ Icc a T,
    Thin e Z t ∧ (∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y)) ∧
    Bounded (domain e) 4 B (rescale Z t (lam t)) ∧
    (clock T v t ≤ -S → Bounded (domain e) 1 (epsilon l^2) (rescale Z t (lam t))) ∧
    (clock T v t ∈ Icc (-S) 0 →
      Bounded (domain e) 1 (D*(amplitude l f (clock T v t)+epsilon l^2))
        (rescale Z t (lam t)))

def graphJets (e B Bt a T : ℝ) (lam : ℝ → ℝ) (Z : Event → ℝ) : Prop :=
  ∀ t ∈ Icc a T,
    Thin e Z t ∧ Bounded (domain e) 9 B (rescale Z t (lam t)) ∧
    Bounded (domain e) 7 Bt (graphDot e (Icc a T) Z t (lam t))

end GsqgSingular.MovingProfile
end
