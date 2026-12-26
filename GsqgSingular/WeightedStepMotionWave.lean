/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepWaveUniform
public import GsqgSingular.CarrierPrincipal
public import GsqgSingular.LateGraphMotion

@[expose] public section

/-!
# Initial trace of the actual carrier pair

The positive mode is the coefficient of the lifted trajectory.
The primitive uses the same coefficient multiplied by minus i.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Horizontal (value Weights)
open Horizontal.Capped (Grid coeff)
open Band (Scales density)
open LateGraph (Motion)
open Carrier.Principal (ell primitive coeff_positive coeff_negative coeff_else)
open StripTimes (nextScale q)
open scoped ENNReal RealInnerProductSpace

variable {α ε R : ℝ} {φ : ℝ → ℝ} {M : ℕ}

theorem carrier_pair_coeff {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (G : Grid) (K : ℝ≥0∞) (W : Weights T) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (U : C(T, Jet (domain ε) M)) (t : T) (j : ℤ) :
    coeff (ell G K W h₀ hε U) j t = pairCoeff G (U t) j := by
  by_cases hp : j = (G.N:ℤ)
  · rw [hp,coeff_positive,pair_pos]
  by_cases hn : j = -(G.N:ℤ)
  · simp only [hn,coeff_negative,pair_neg,Carrier.Principal.dual_apply,Carrier.Principal.mirror]
  simp only [pair_zero G _ hp hn,coeff_else h₀ hε G K W U hp hn,zero_apply]

variable [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem motion_wave_trace (M i : ℕ) (E : ℝ) :
    ∃ d : ℕ → ℕ, ∀ᶠ l : ℝ in atTop, ∀ n : ℕ, ∀ (A : Motion (nextScale l) E)
      (b c : ℕ) (x y : Band.Space (density φ)),
      let P := A.clock α b c
      Tuned (density φ) (α-1) R (scaleMu (nextScale l)) A.f →
      ⟪Band.e (density φ),x⟫ = 1 →
      Band.Mode (density φ) (α-1) A.f 0 (scaleMu (nextScale l)) x y →
      ∀ {g : FullGraph (density φ)} {r₀ : ℝ} {X : ℝ → FullGraph (density φ)},
      A.schedule.GraphPrincipal σ w.bump.profile zero_le_one
        (principalProjection x y) (modeTerminal x y) g r₀ X →
      ∀ U : Course ε M A.s, w.embed M (U P.left) = X A.s → ‖U P.left‖ ≤ q l^i * P.re →
      ∀ (G : Grid) (K : ℝ≥0∞) (W : Weights P.Time), ∃ v v' : ℤ → Jet (domain ε) n,
        (∀ j, value 0 (v j) =
            value 0 (coeff (ell G K W w.width w.thin U) j P.left) ∧
          value 0 (v' j) =
            value 0 (coeff (primitive G K W w.width w.thin U) j P.left)) ∧
        (∀ j, |G.freq j| ≠ 1 → v j = 0 ∧ v' j = 0) ∧
        Summable (fun j => ‖v j‖+‖v' j‖) ∧
        (∑' j, (‖v j‖+‖v' j‖)) ≤ q l^(d n) * P.re := by
  obtain ⟨d,hd⟩ := principal_pair_trace w σ M i E

  refine ⟨d,?_⟩
  filter_upwards [hd] with l ht
  intro n A b c x y P hf hx hm g r₀ X hX U he hu G K W
  obtain ⟨v,v',hv,hcut,hs,hb⟩ := ht n hf hx hm A.rate A.law hX he hu G
  refine ⟨v,v',?_,hcut,hs,hb⟩
  intro j
  let U₀ : C(P.Time,Jet (domain ε) M) := U
  have h₁ := carrier_pair_coeff G K W w.width w.thin U₀ P.left j
  have h₂ := carrier_pair_coeff G K W w.width w.thin ((-Complex.I) • U₀) P.left j
  exact ⟨(hv j).1.trans (congrArg (value 0) h₁.symm),
    (hv j).2.trans (congrArg (value 0) h₂.symm)⟩

end GsqgSingular.WeightedStep

