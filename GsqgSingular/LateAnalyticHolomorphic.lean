/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticN
public import GsqgSingular.LateAnalyticDerivative

@[expose] public section

/-!
# Complex analyticity of the full potential correction
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph LateLipschitz

variable {P : Moving} {G : Grid} {K α ε : ℝ} {φ : ℝ → ℝ} {m : ℕ}
    (w : Propagator.StripProfile α ε φ) (hr : P.r₀ ≤ 1)
    (S : Moving.Stretch P) (D : KernelData ε m) (B Bhat : C(P.Time,ℝ))
    {E₀ E₁ : P.Paths G K (domain ε) m → P.Paths G K (domain ε) m}
    {f v : P.Paths G K (domain ε) m}

/-- The quadratic term is a bounded bilinear map on the original
moving space, with the full complex structure retained. -/
theorem analytic_pair (f v : P.Paths G K (domain ε) m) :
    AnalyticAt ℂ (fun z : P.Paths G K (domain ε) m × P.Paths G K (domain ε) m => pair w hr z.1 z.2) (f,v) := by
  let X := P.Paths G K (domain ε) m
  let M := YoungStrip.multiply (G := G) (K := ENNReal.ofReal K) (m := m)
    1 (domain_geometry w.width w.thin).1 (domain_geometry w.width w.thin).2
      (allowance_one hr)
  let C := continuousMultilinearCurryFin1 ℂ X X
  let F := C.toContinuousLinearEquiv.toContinuousLinearMap.comp M
  have e : (fun z : X × X => pair w hr z.1 z.2) = (fun z => F z.1 z.2) := by
    funext z
    change M z.1 (fun _ => z.2) = M z.1 (Fin.snoc 0 z.2)
    congr 1
  rw [e]
  exact F.analyticAt_bilinear _


theorem analytic_bilinear (f v : P.Paths G K (domain ε) m) :
    AnalyticAt ℂ (fun z : P.Paths G K (domain ε) m × P.Paths G K (domain ε) m => bilinear w hr Bhat z.1 z.2) (f,v) :=
  ((clock G (ENNReal.ofReal K) P.W (domain ε) m (negative Bhat)).map.analyticAt _).comp
    (analytic_pair w hr f v)

theorem nonlinear_analytic (hs : 8 * ‖S.toPlain (f+v)‖ < 1)
    (h₀ : AnalyticAt ℂ E₀ (f+v)) (h₁ : AnalyticAt ℂ E₁ (f+v)) :
    AnalyticAt ℂ (nonlinear w hr S D B Bhat E₀ E₁ f) v := by
  have hi : AnalyticAt ℂ id v := analyticAt_id
  have hc : AnalyticAt ℂ (fun _ => f) v := analyticAt_const
  have ht : AnalyticAt ℂ (fun z => f+z) v := hc.add hi
  have ha := ((Moving.vertical (Moving.shear w m (B-Bhat))).act G K).analyticAt v
  have hb := AnalyticAt.comp₂ (f := fun _ => f) (g := id) (x := v)
    (analytic_bilinear w hr Bhat f v) hc hi
  have hd := AnalyticAt.comp₂ (f := id) (g := id) (x := v)
    (analytic_bilinear w hr Bhat v v) hi hi
  have hq := (S.Q_analytic D hs).comp (f := fun z => f+z) (x := v) ht
  exact ((((ha.add hb).add (hd.const_smul (c := (1/2:ℂ)))).add
    (hq.sub (analyticAt_const (v := S.Q D f)))).add
      ((h₀.comp (f := fun z => f+z) (x := v) ht).sub (analyticAt_const (v := E₀ f)))).add (h₁.comp (f := fun z => f+z) (x := v) ht)

end GsqgSingular.LateAnalytic
