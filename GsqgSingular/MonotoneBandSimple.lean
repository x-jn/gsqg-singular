/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandHilbert
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# A simple kernel of a real analytic family

Adjoin the normalization and retain the shear as an independent
coordinate. At a simple zero, invert the linearized system using
the null vector to determine the frequency increment. A rank-one
coercive estimate then determines the vector increment by Lax–Milgram.
-/

noncomputable section
open Set Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D : E →L[ℝ] E} {e v Z : E} {g γ : ℝ}

private theorem solve_normalized (hD : ∀ x : E, ⟪v,D x⟫_ℝ = 0)
    (hv : ⟪e,v⟫_ℝ = 1) (hg : 0 < g) (hγ : 0 < γ)
    (hgap : ∀ x : E, γ * ‖x‖ ^ 2 ≤ ⟪x,D x⟫_ℝ + g * ⟪e,x⟫_ℝ ^ 2)
    {r : E} (hr : ⟪v,r⟫_ℝ = 0) (a : ℝ) :
    ∃ x : E, ⟪e,x⟫_ℝ = a ∧ D x = r := by
  let C : Hilbert.Bilin E := (Hilbert.J : Hilbert.Bilin E).comp D + g • Hilbert.rank e
  have hC (x y : E) : C x y = ⟪D x,y⟫_ℝ + g * (⟪e,x⟫_ℝ * ⟪e,y⟫_ℝ) := rfl
  have hc : IsCoercive C := by
    refine ⟨γ,hγ,fun x => ?_⟩
    rw [hC,real_inner_comm x (D x),mul_assoc,← sq,← sq]
    exact hgap x
  let x := hc.continuousLinearEquivOfBilin.symm (r + (g*a) • e)
  have he (y : E) : ⟪D x,y⟫_ℝ + g * (⟪e,x⟫_ℝ * ⟪e,y⟫_ℝ) =
      ⟪r,y⟫_ℝ + (g*a) * ⟪e,y⟫_ℝ := by
    rw [← hC,← hc.continuousLinearEquivOfBilin_apply]
    simp only [x,ContinuousLinearEquiv.apply_symm_apply,inner_add_left,real_inner_smul_left]
  have hx : ⟪e,x⟫_ℝ = a := by
    have h := he v
    rw [real_inner_comm v (D x),hD,real_inner_comm v r,hr,hv,mul_one,mul_one,
      zero_add,zero_add] at h
    exact mul_left_cancel₀ hg.ne' h
  refine ⟨x,hx,ext_inner_right ℝ fun y => ?_⟩
  have h := he y
  rw [hx,← mul_assoc] at h
  exact add_right_cancel h

theorem simple_bijective {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Y : P → E} (hY : Y 0 = 0)
    (hD : ∀ x : E, ⟪v,D x⟫_ℝ = 0) (hv : ⟪e,v⟫_ℝ = 1) (hZ : ⟪v,Z⟫_ℝ ≠ 0)
    (hg : 0 < g) (hγ : 0 < γ)
    (hgap : ∀ x : E, γ * ‖x‖ ^ 2 ≤ ⟪x,D x⟫_ℝ + g * ⟪e,x⟫_ℝ ^ 2)
    (L : (P × ℝ × E) →L[ℝ] (P × ℝ × E))
    (hL : ∀ b k x, L (b,k,x) = (b,⟪e,x⟫_ℝ,k • Z + Y b + D x)) :
    Function.Bijective L := by
  constructor
  · suffices hinj : ∀ y, L y = 0 → y = 0 by
      intro x y h
      exact sub_eq_zero.mp (hinj (x-y) (by rw [map_sub,h,sub_self]))
    rintro ⟨b,k,x⟩ h
    rw [hL] at h
    have hb : b = 0 := congrArg Prod.fst h
    have he : ⟪e,x⟫_ℝ = 0 := congrArg (fun r => r.2.1) h
    have hr : k • Z + Y b + D x = 0 := congrArg (fun r => r.2.2) h
    rw [hb,hY,add_zero] at hr
    have hk : k = 0 := by
      have hl := congrArg (fun w => ⟪v,w⟫_ℝ) hr
      rw [inner_add_right,real_inner_smul_right,hD,add_zero,inner_zero_right] at hl
      exact (mul_eq_zero.mp hl).resolve_right hZ
    rw [hk,zero_smul,zero_add] at hr
    have hf := hgap x
    rw [he,hr,inner_zero_right,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hf
    have hx : x = 0 := by
      by_contra hx
      exact (mul_pos hγ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))).not_ge hf
    rw [hb,hk,hx]
    rfl
  · rintro ⟨b,a,r⟩
    let k := (⟪v,r⟫_ℝ - ⟪v,Y b⟫_ℝ) / ⟪v,Z⟫_ℝ
    have hr : ⟪v,r - (k • Z + Y b)⟫_ℝ = 0 := by
      rw [inner_sub_right,inner_add_right,real_inner_smul_right]
      unfold k
      rw [div_mul_cancel₀ _ hZ]
      ring
    obtain ⟨x,he,hx⟩ := solve_normalized hD hv hg hγ hgap hr a
    exact ⟨(b,k,x),by rw [hL,he,hx,add_comm (_ + _) (r - _),sub_add_cancel]⟩

private def simpleChart (A : ℝ → E →L[ℝ] E) (S : E →L[ℝ] E) (e : E)
    (z : ℝ × ℝ × E) : ℝ × ℝ × E :=
  (z.1,⟪e,z.2.2⟫_ℝ,(A z.2.1 + z.1 • S) z.2.2)

variable {A : ℝ → E →L[ℝ] E} {S : E →L[ℝ] E} {B K : ℝ}

omit [CompleteSpace E] in
private theorem simpleChart_analytic (hA : AnalyticAt ℝ A K) (S : E →L[ℝ] E) (e v : E)
    (B : ℝ) : AnalyticAt ℝ (simpleChart A S e) (B,K,v) := by
  let z := (B,K,v)
  have h₁ : AnalyticAt ℝ (fun r : ℝ × ℝ × E => r.1) z :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × E)).analyticAt _
  have h₂ : AnalyticAt ℝ (fun r : ℝ × ℝ × E => r.2.1) z :=
    ((ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))).analyticAt _
  have h₃ : AnalyticAt ℝ (fun r : ℝ × ℝ × E => r.2.2) z :=
    ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))).analyticAt _
  have hT : AnalyticAt ℝ (fun r : ℝ × ℝ × E => A r.2.1 + r.1 • S) z :=
    (hA.comp_of_eq h₂ rfl).add (h₁.smul analyticAt_const)
  have he : AnalyticAt ℝ (fun r : ℝ × ℝ × E => ⟪e,r.2.2⟫_ℝ) z :=
    ((innerSL ℝ e).analyticAt _).comp h₃
  have hu := ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).analyticAt_bilinear
    (A z.2.1 + z.1 • S,z.2.2)).comp₂ hT h₃
  exact h₁.prod (he.prod hu)

omit [CompleteSpace E] in
private theorem simpleChart_fderiv (hA : AnalyticAt ℝ A K) (S : E →L[ℝ] E) (e v : E)
    (B b k : ℝ) (x : E) :
    fderiv ℝ (simpleChart A S e) (B,K,v) (b,k,x) =
      (b,⟪e,x⟫_ℝ,k • deriv A K v + b • S v + (A K + B • S) x) := by
  let β (t : ℝ) := B + t * b
  let κ (t : ℝ) := K + t * k
  let w (t : ℝ) := v + t • x
  have hb : HasDerivAt β b 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add B)
  have hk : HasDerivAt κ k 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const k).const_add K)
  have hw : HasDerivAt w x 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const x).const_add v)
  have hT := ((hA.differentiableAt.hasDerivAt.scomp_of_eq 0 hk (by simp [κ])).add
    (hb.smul_const S)).clm_apply hw
  have he := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt 0 hw
  have hF := (simpleChart_analytic hA S e v B).differentiableAt.hasFDerivAt
  have hd := hF.comp_hasDerivAt_of_eq 0 (hb.prodMk (hk.prodMk hw)) (by simp [β,κ,w])
  have hu := hd.unique (hb.prodMk (he.prodMk hT))
  simpa only [Function.comp_apply,w,κ,β,zero_mul,zero_smul,add_zero,
    Pi.add_apply,add_apply,smul_apply,innerSL_apply_apply] using! hu

theorem analytic_inverse_section {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : P} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {f : X → X} {x : P → X} {s : Set P}
    (hb : B ∈ s) (hx : ContinuousWithinAt x s B) (hf : AnalyticAt ℝ f (x B))
    (hL : Function.Bijective (fderiv ℝ f (x B))) {y : P → X} (hy : AnalyticAt ℝ y B)
    (he : ∀ b ∈ s, f (x b) = y b) :
    AnalyticWithinAt ℝ x s B := by
  let i := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (x B))
    (LinearMap.ker_eq_bot.mpr hL.1) (LinearMap.range_eq_top.mpr hL.2)
  have hD : HasStrictFDerivAt f i.toContinuousLinearMap (x B) := hf.hasStrictFDerivAt
  let T := hD.toOpenPartialHomeomorph f
  have hT : x B ∈ T.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hI : AnalyticAt ℝ T.symm (f (x B)) :=
    T.analyticAt_symm' hT hf (i := i) rfl
  have hh := (hI.comp_of_eq hy (he B hb).symm).analyticWithinAt (s := s)
  have he' : x =ᶠ[𝓝[s] B] T.symm ∘ y := by
    filter_upwards [self_mem_nhdsWithin,hx.tendsto.eventually (T.open_source.mem_nhds hT)]
      with b hbs hbt
    rw [Function.comp_apply,← he b hbs]
    exact (T.left_inv hbt).symm
  exact hh.congr_of_eventuallyEq he' (he'.eq_of_nhdsWithin hb)

/-- An analytic family of symmetric operators has an analytic critical frequency and
normalized null vector wherever the nullspace is simple with a nonzero crossing speed.
The parameter set need not be open. -/
theorem analytic_simple_curve {K : ℝ → ℝ} {V : ℝ → E} {s : Set ℝ}
    (hB : B ∈ s) (hK : ContinuousWithinAt K s B) (hV : ContinuousWithinAt V s B)
    (hA : AnalyticAt ℝ A (K B))
    (hzero : ∀ b ∈ s, ⟪e,V b⟫_ℝ = 1 ∧ (A (K b) + b • S) (V b) = 0)
    (hortho : ∀ x : E, ⟪V B,(A (K B) + B • S) x⟫_ℝ = 0)
    (hZ : 0 < ⟪V B,deriv A (K B) (V B)⟫_ℝ)
    (hg : 0 < g) (hγ : 0 < γ)
    (hgap : ∀ x : E, γ * ‖x‖ ^ 2 ≤ ⟪x,(A (K B) + B • S) x⟫_ℝ + g * ⟪e,x⟫_ℝ ^ 2) :
    AnalyticWithinAt ℝ K s B ∧ AnalyticWithinAt ℝ V s B := by
  let x (b : ℝ) := (b,K b,V b)
  let y (b : ℝ) := (b,(1:ℝ),(0:E))
  let F := simpleChart A S e
  have hx : ContinuousWithinAt x s B := continuousWithinAt_id.prodMk (hK.prodMk hV)
  have hy : AnalyticAt ℝ y B := analyticAt_id.prod (analyticAt_const.prod analyticAt_const)
  have he (b : ℝ) (hb : b ∈ s) : F (x b) = y b := by
    dsimp only [F,simpleChart,x,y]
    rw [(hzero b hb).1,(hzero b hb).2]
  have hf : AnalyticAt ℝ F (x B) := simpleChart_analytic hA S e (V B) B
  have hL : Function.Bijective (fderiv ℝ F (x B)) :=
    simple_bijective (Y := fun b : ℝ => b • S (V B)) (zero_smul ℝ _) hortho
      (hzero B hB).1 hZ.ne' hg hγ hgap _
      (simpleChart_fderiv hA S e (V B) B)
  have ha := analytic_inverse_section hB hx hf hL hy he
  have hi := ((ContinuousLinearMap.snd ℝ ℝ (ℝ × E)).analyticAt _).comp_analyticWithinAt ha
  exact ⟨((ContinuousLinearMap.fst ℝ ℝ E).analyticAt _).comp_analyticWithinAt hi,
    ((ContinuousLinearMap.snd ℝ ℝ E).analyticAt _).comp_analyticWithinAt hi⟩

end GsqgSingular.Band
