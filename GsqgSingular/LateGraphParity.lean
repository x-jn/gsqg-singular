/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphActual
public import GsqgSingular.LateAnalyticParity

@[expose] public section

/-!
# Symmetry of the linear graph potential
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set
open scoped ENNReal ComplexConjugate
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet Capped Propagator LateIteration

variable {P : Moving} {ε α Q K L E : ℝ} {m : ℕ} {G : Grid} {φ χ : ℝ → ℝ}
  (w : StripProfile α ε φ)

namespace Moving.Stretch

variable (S : Stretch P) (D : KernelData ε m) (B : C(P.Time,ℝ))

theorem operator_value (u : P.Paths G K (domain ε) m) (j : ℤ) (t : P.Time) (y : domain ε) :
    value 0 (coeff ((S.operator D (shear w m B)).act G K u) j t) y =
      value 0 (D.result (S.pos t).le (fun _ : Fin 1 => G.freq j) (fun _ => coeff u j t)) y -
        ((B t * y.val:ℝ):ℂ) * value 0 (coeff u j t) y := by
  have he (z : Jet (domain ε) m) : value 0 z y = coord _ m 0 z y := by
    rw [value,Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le m)]
    rfl
  rw [Diagonal.coefficient,S.operator_at,he,map_sub,sub_apply,coord_zero_prod,mul_apply,
    shear_apply,S.kernel_at,he,he,KernelData.result]

theorem operator_parity (hs : Symmetric D) {u : P.Paths G K (domain ε) m}
    (hu : Parity (-1) u) : Parity 1 ((S.operator D (shear w m B)).act G K u) := by
  have hh (j : ℤ) (t : P.Time) (y : domain ε) :=
    hs.result (S.pos t).le (fun _ : Fin 1 => G.freq j) (fun _ => coeff u j t)
      (fun _ => coeff u (-j) t) (fun _ => conjugate_input hu j t)
      (fun _ => reflect_input hu j t) y
  constructor
  · intro j t y
    rw [S.operator_value w,S.operator_value w,G.freq_neg,hu.1,map_sub,map_mul,Complex.conj_ofReal]
    exact congrArg (· - _) (hh j t y).1
  · intro j t y
    rw [show value 0 (coeff ((S.operator D (shear w m B)).act G K u) (-j) t) (-y.val) = _
      from S.operator_value w D B u (-j) t ⟨-y.val,band_neg y.property⟩,S.operator_value w,
      one_mul,G.freq_neg]
    refine congrArg₂ (· - ·) (hh j t y).2 ?_
    change ((B t * -y.val:ℝ):ℂ) * value 0 (coeff u (-j) t) (-y.val) = _
    rw [hu.2,mul_neg,Complex.ofReal_neg,neg_one_mul,neg_mul_neg]

end Moving.Stretch

namespace Motion
open Moving.Stretch (data finiteKernel)

variable (A : Motion L E) (hm : 0 < m)
  (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (b c : ℕ)
  {u : (A.clock α b c).Paths G K (domain ε) m}

theorem full_parity (hu : Parity (-1) u) :
    Parity 1 ((A.full w hm hp b c).act G K u) :=
  (A.stretch α b c).operator_parity w (data w hm hp).full A.shearPath
    ⟨⟨GraphLevel.signedDensity φ,GraphLevel.signedDensity_odd φ,rfl⟩,fun _ => rfl⟩ hu

theorem cut_parity (hχ : GraphKernel.Window χ) (d : ℝ) (hu : Parity (-1) u) :
    Parity 1 ((A.cut w hm hp b c hχ d).act G K u) := by
  refine (A.stretch α b c).operator_parity w (finiteKernel (data w hm hp) hχ d)
    A.shearPath ⟨⟨GraphLevel.signedDensity φ,GraphLevel.signedDensity_odd φ,rfl⟩,?_⟩ hu
  intro t
  change χ (-t/d) = χ (t/d)
  rw [neg_div,hχ.even _]

end Motion
end GsqgSingular.LateGraph
