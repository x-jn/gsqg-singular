/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandSimple

@[expose] public section

/-!
# Analytic dependence of a simple normalized pencil eigenpair

The independent variables are the two operators themselves. This
permits both the ordinary eigenvalue problem and a pencil containing
the inverse odd block, with any number of external parameters.
-/

noncomputable section
open Set Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev Operators (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] E) × (E →L[ℝ] E)

private def pencilChart (e : E) (z : Operators E × ℝ × E) : Operators E × ℝ × E :=
  (z.1,⟪e,z.2.2⟫_ℝ,(z.1.1 + z.2.1 • z.1.2) z.2.2)

private theorem pencilChart_analytic (e : E) (z : Operators E × ℝ × E) :
    AnalyticAt ℝ (pencilChart e) z := by
  have h₁ : AnalyticAt ℝ (fun r : Operators E × ℝ × E => r.1) z :=
    (ContinuousLinearMap.fst ℝ (Operators E) (ℝ × E)).analyticAt _
  have h₂ : AnalyticAt ℝ (fun r : Operators E × ℝ × E => r.2.1) z :=
    ((ContinuousLinearMap.fst ℝ ℝ E).comp
      (ContinuousLinearMap.snd ℝ (Operators E) (ℝ × E))).analyticAt _
  have h₃ : AnalyticAt ℝ (fun r : Operators E × ℝ × E => r.2.2) z :=
    ((ContinuousLinearMap.snd ℝ ℝ E).comp
      (ContinuousLinearMap.snd ℝ (Operators E) (ℝ × E))).analyticAt _
  have ha := ((ContinuousLinearMap.fst ℝ (E →L[ℝ] E) (E →L[ℝ] E)).analyticAt _).comp h₁
  have hb := ((ContinuousLinearMap.snd ℝ (E →L[ℝ] E) (E →L[ℝ] E)).analyticAt _).comp h₁
  have hT : AnalyticAt ℝ (fun r : Operators E × ℝ × E => r.1.1 + r.2.1 • r.1.2) z :=
    ha.add (h₂.smul hb)
  have he : AnalyticAt ℝ (fun r : Operators E × ℝ × E => ⟪e,r.2.2⟫_ℝ) z :=
    ((innerSL ℝ e).analyticAt _).comp h₃
  have hu := ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).analyticAt_bilinear
    (z.1.1 + z.2.1 • z.1.2,z.2.2)).comp₂ hT h₃
  exact h₁.prod (he.prod hu)

private theorem pencilChart_fderiv (e v : E) (A H : E →L[ℝ] E) (t : ℝ) (U : Operators E)
    (k : ℝ) (x : E) :
    fderiv ℝ (pencilChart e) ((A,H),t,v) (U,k,x) =
      (U,⟪e,x⟫_ℝ,k • H v + (U.1 + t • U.2) v + (A + t • H) x) := by
  let a (r : ℝ) := A + r • U.1
  let b (r : ℝ) := H + r • U.2
  let c (r : ℝ) := t + r * k
  let w (r : ℝ) := v + r • x
  have ha : HasDerivAt a U.1 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const U.1).const_add A)
  have hb : HasDerivAt b U.2 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const U.2).const_add H)
  have hc : HasDerivAt c k 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const k).const_add t)
  have hw : HasDerivAt w x 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const x).const_add v)
  have hT := (ha.add (hc.smul hb)).clm_apply hw
  have he := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt 0 hw
  have hF := (pencilChart_analytic e ((A,H),t,v)).differentiableAt.hasFDerivAt
  have hd := hF.comp_hasDerivAt_of_eq 0 ((ha.prodMk hb).prodMk (hc.prodMk hw))
    (by simp [a,b,c,w])
  have hu := hd.unique ((ha.prodMk hb).prodMk (he.prodMk hT))
  have hsum : U.1 v + (t • U.2 v + k • H v) =
      k • H v + (U.1 v + t • U.2 v) := by abel
  simpa only [a,b,c,w,zero_mul,zero_smul,add_zero,Pi.add_apply,Pi.smul_apply',add_apply,
    smul_apply,innerSL_apply_apply,hsum,Prod.mk.eta] using! hu

variable [CompleteSpace E] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A H : X → E →L[ℝ] E} {V : X → E} {M : X → ℝ} {e : E} {g γ : ℝ} {z : X} {s : Set X}

theorem analytic_simple_pencil (hz : z ∈ s)
    (hM : ContinuousWithinAt M s z) (hV : ContinuousWithinAt V s z)
    (hA : AnalyticAt ℝ A z) (hH : AnalyticAt ℝ H z)
    (hzero : ∀ u ∈ s, ⟪e,V u⟫_ℝ = 1 ∧ (A u + M u • H u) (V u) = 0)
    (hortho : ∀ x : E, ⟪V z,(A z + M z • H z) x⟫_ℝ = 0)
    (hc : ⟪V z,H z (V z)⟫_ℝ ≠ 0)
    (hg : 0 < g) (hγ : 0 < γ)
    (hgap : ∀ x : E, γ * ‖x‖ ^ 2 ≤ ⟪x,(A z + M z • H z) x⟫_ℝ + g * ⟪e,x⟫_ℝ ^ 2) :
    AnalyticWithinAt ℝ M s z ∧ AnalyticWithinAt ℝ V s z := by
  let B (u : X) := (A u,H u)
  let x (u : X) := (B u,M u,V u)
  let y (u : X) := (B u,(1:ℝ),(0:E))
  let F := pencilChart e
  have hB : AnalyticAt ℝ B z := hA.prod hH
  have hx : ContinuousWithinAt x s z :=
    hB.continuousAt.continuousWithinAt.prodMk (hM.prodMk hV)
  have hy : AnalyticAt ℝ y z := hB.prod (analyticAt_const.prod analyticAt_const)
  have he (u : X) (hu : u ∈ s) : F (x u) = y u := by
    dsimp only [F,pencilChart,x,y,B]
    rw [(hzero u hu).1,(hzero u hu).2]
  have hf : AnalyticAt ℝ F (x z) := pencilChart_analytic e _
  let Y (U : Operators E) := (U.1 + M z • U.2) (V z)
  have hY : Y 0 = 0 := by simp [Y]
  have hL : Function.Bijective (fderiv ℝ F (x z)) :=
    simple_bijective hY hortho (hzero z hz).1 hc hg hγ hgap _
      (pencilChart_fderiv e (V z) (A z) (H z) (M z))
  have ha := analytic_inverse_section hz hx hf hL hy he
  have hi := ((ContinuousLinearMap.snd ℝ (Operators E) (ℝ × E)).analyticAt _
    ).comp_analyticWithinAt ha
  exact ⟨((ContinuousLinearMap.fst ℝ ℝ E).analyticAt _).comp_analyticWithinAt hi,
    ((ContinuousLinearMap.snd ℝ ℝ E).analyticAt _).comp_analyticWithinAt hi⟩

end GsqgSingular.Band
