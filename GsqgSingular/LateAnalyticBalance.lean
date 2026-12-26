/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticN
public import GsqgSingular.Horizontal.LatticeLinear

@[expose] public section

/-!
# Exact separation of the full graph potential from the shear and exterior increments
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped

variable {P : Moving} {G : Grid} {K ε : ℝ} {m : ℕ}
    (S : Stretch P) (D : KernelData ε m)

def total (u : P.Paths G K (domain ε) m) : P.Paths G K (domain ε) m :=
  S.ofPlain (((graph G S.plain D S.plain_le).series (ENNReal.ofReal K)).sum (S.toPlain u))

theorem coeff_total (u : P.Paths G K (domain ε) m) (j : ℤ) :
    coeff (S.total D u) j =
      coeff (((graph G S.plain D S.plain_le).series (ENNReal.ofReal K)).sum
        (S.toPlain u)) j :=
  S.coeff_ofPlain _ j

theorem first_variation (u : P.Paths G K (domain ε) m) :
    S.ofPlain (((graph G S.plain D S.plain_le).family 0).operator (ENNReal.ofReal K)
      (fun _ => S.toPlain u)) = (S.kernel D).act G K u := by
  refine Capped.ext fun j => ?_
  rw [coeff_ofPlain,Family.singleton,coeff_toPlain,Diagonal.coefficient,S.kernel_eq]
  rfl

theorem total_split {u : P.Paths G K (domain ε) m} (hu : 8 * ‖S.toPlain u‖ < 1) :
    S.total D u = (S.kernel D).act G K u + S.Q D u := by
  rw [total,Expansion.split _ hu,map_add,first_variation]
  rfl

end GsqgSingular.LateGraph.Moving.Stretch


namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open LateGraph.Moving.Stretch LateLipschitz

variable {P : Moving} {G : Grid} {K α ε : ℝ} {φ : ℝ → ℝ} {m : ℕ}
    (w : Propagator.StripProfile α ε φ) (hr : P.r₀ ≤ 1)
    (S : Moving.Stretch P) (D : KernelData ε m) (B Bhat : C(P.Time,ℝ))
    (E₀ E₁ : P.Paths G K (domain ε) m → P.Paths G K (domain ε) m)

theorem shear_sub (u : P.Paths G K (domain ε) m) :
    (Moving.vertical (Moving.shear w m (B-Bhat))).act G K u =
      (Moving.vertical (Moving.shear w m B)).act G K u -
        (Moving.vertical (Moving.shear w m Bhat)).act G K u := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [coeff_sub,sub_apply,Moving.Diagonal.coefficient,
    Moving.Diagonal.coefficient,Moving.Diagonal.coefficient]
  let a := w.heightJet m
  let b := coeff u j t
  change prodCLM _ m ((((B-Bhat) t):ℂ) • a) b =
    prodCLM _ m ((B t:ℂ) • a) b - prodCLM _ m ((Bhat t:ℂ) • a) b
  rw [sub_apply,Complex.ofReal_sub,sub_smul,map_sub,sub_apply]

def increment (f v : P.Paths G K (domain ε) m) : P.Paths G K (domain ε) m :=
  -(Moving.vertical (Moving.shear w m Bhat)).act G K v +
    bilinear w hr Bhat f v + (1/2:ℂ) • bilinear w hr Bhat v v +
    (E₀ (f+v) - E₀ f) + E₁ (f+v)

theorem source_eq {f v : P.Paths G K (domain ε) m}
    (hf : 8 * ‖S.toPlain f‖ < 1) (hv : 8 * ‖S.toPlain (f+v)‖ < 1) :
    (S.operator D (Moving.shear w m B)).act G K v +
      nonlinear w hr S D B Bhat E₀ E₁ f v =
        S.total D (f+v) - S.total D f + increment w hr Bhat E₀ E₁ f v := by
  rw [S.total_split D hv,S.total_split D hf,map_add,Moving.Stretch.operator,
    Moving.Diagonal.minus_act,nonlinear_eq,shear_sub,increment]
  abel


theorem source_coeff {f v : P.Paths G K (domain ε) m}
    (hf : 8 * ‖S.toPlain f‖ < 1) (hv : 8 * ‖S.toPlain (f+v)‖ < 1)
    (i : ℤ) (s : P.Time) :
    coeff ((S.operator D (Moving.shear w m B)).act G K v +
      nonlinear w hr S D B Bhat E₀ E₁ f v) i s =
        coeff (((graph G S.plain D S.plain_le).series (ENNReal.ofReal K)).sum
          (S.toPlain (f+v))) i s -
        coeff (((graph G S.plain D S.plain_le).series (ENNReal.ofReal K)).sum
          (S.toPlain f)) i s +
        coeff (increment w hr Bhat E₀ E₁ f v) i s := by
  rw [source_eq w hr S D B Bhat E₀ E₁ hf hv,coeff_add,coeff_sub,S.coeff_total,
    S.coeff_total,add_apply,sub_apply]

end GsqgSingular.LateAnalytic
