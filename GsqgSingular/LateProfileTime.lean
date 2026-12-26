/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileJets
public import GsqgSingular.LateProfileResidual
public import GsqgSingular.UniformDecay

@[expose] public section

/-!
# One-sided physical time derivatives through the late interval

The graph derivative at fixed phase controls ∂ₜW + 2χ X ∂ₓW.
Separating this expression avoids imposing uniform boundedness in X
on the time derivative at a fixed physical point.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.LateProfile
open GraphLevel GraphLevel.Estimates EarlyProfile

variable {I : Set ℝ} {e t χ D B : ℝ} {Z : Event → ℝ}
  {p φ lam : ℝ → ℝ} {m : ℕ}

theorem scale_bound {E : Set Point} (hu : UniqueDiffOn ℝ E) {r : Field}
    (h : Bounded E m D r) {c : ℝ} (hc : 0 ≤ c) :
    Bounded E m (c*D) (c • r) := by
  refine ⟨contDiffOn_const.smul h.reg,fun j hj z hz => ?_⟩
  rw [iteratedFDerivWithin_const_smul_apply
    (h.reg.of_le (show (j : ℕ∞ω) ≤ m by exact_mod_cast hj) z hz) hu hz,
    norm_smul,Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (h.bound j hj z hz) hc

theorem Matches.smul {f r u : Field} (h : Matches e p f r u) (c : ℝ) :
    Matches e p f (c • r) (c • u) := by
  intro z
  obtain ⟨v,hv,hu⟩ := h z
  refine ⟨c*v,fun y hy he => ?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,hv y hy he]
  · rw [Pi.smul_apply,smul_eq_mul,hu]
    ring

theorem full_pullback (he : 0 < e) (he' : e ≤ 1/10) (m : ℕ) (hB : 0 ≤ B)
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (plus e) ∪ interior (minus e) → p y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Input e (m+2) B) {D : ℝ} {r u : Field},
      0 ≤ D → Bounded (domain e) m D r →
      Matches e p i.graph r u → Bounded univ m (C*D) u := by
  obtain ⟨C,hC,h⟩ := pullback_bound he he' m hB hp hs
  refine ⟨C,hC,?_⟩
  intro i D r u hD hr hu
  let s := 1+D
  have hS : 0 < s := by unfold s; positivity
  have hg : 0 ≤ s⁻¹*D := by positivity
  have hg' : s⁻¹*D ≤ 1 := by
    rw [inv_mul_le_iff₀ hS,mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have hh := scale_bound (uniqueDiffOn_univ.prod (unique_bands he)) hr (inv_nonneg.mpr hS.le)
  let j : Test e B m := ⟨i,s⁻¹ • r,⟨_,hg⟩,by exact_mod_cast hg',hh⟩
  have hb : Bounded univ m (C*(s⁻¹*D)) (s⁻¹ • u) := h j _ (hu.smul _)
  have h' := scale_bound uniqueDiffOn_univ hb hS.le
  rw [smul_inv_smul₀ hS.ne',show s*(C*(s⁻¹*D)) = C*D by field_simp] at h'
  exact h'

def graphDot (e : ℝ) (I : Set ℝ) (Z : Event → ℝ) (t l : ℝ) : Field :=
  fun z => fderivWithin ℝ Z (shape I (bands e)) ((t,l*z.1),z.2) ((1,0),0)

def phaseTime (I : Set ℝ) (U : Path) (t χ : ℝ) : Field :=
  fun z => derivWithin (fun s => U s z) I t + (2*χ*z.1)*fderiv ℝ (U t) z (1,0)

theorem scalar_deriv (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I) (ht : t ∈ I) (z : Point) :
    HasDerivWithinAt (fun s => scalarPath p lam Z s z)
      (fderivWithin ℝ (W p lam Z) (cylinder I) ((t,z.1),z.2) ((1,0),0)) I t := by
  have hd := ((A.W_C1 hi hl).differentiableOn one_ne_zero ((t,z.1),z.2)
    ⟨⟨ht,trivial⟩,trivial⟩).hasFDerivWithinAt
  exact hd.comp_hasDerivWithinAt (t := cylinder I) t
    ((((hasDerivAt_id' t).prodMk (hasDerivAt_const t z.1)).prodMk
      (hasDerivAt_const t z.2)).hasDerivWithinAt) (fun _ h => ⟨⟨h,trivial⟩,trivial⟩)

theorem phase_matches (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I) (ht : t ∈ I)
    (hl' : HasDerivWithinAt lam (-2*χ*lam t) I t) :
    Matches e p (rescale Z t (lam t)) (graphDot e I Z t (lam t))
      (phaseTime I (scalarPath p lam Z) t χ) := by
  intro z
  obtain ⟨X,Y⟩ := z
  have hw := A.W_C1 hi hl
  have hd := (scalar_deriv A hi hl ht (X,Y)).derivWithin (hi _ ht)
  by_cases hy : ∃ y ∈ bands e, Y = y + Z ((t,lam t*X),y)
  · obtain ⟨y,hy,he⟩ := hy
    refine ⟨graphDot e I Z t (lam t) (X,y),fun w hw' h => ?_,?_⟩
    · have heq : w = y := (A.order hi ht (lam t*X)).injOn hw' hy (h.symm.trans he)
      rw [heq]
    · have ht' := A.kinematics hi hl ht hy hl' X
      dsimp only at ht'
      rw [← he] at ht'
      rw [phaseTime,hd,scalarPath,scalar_eq,slice_derivative hw ht,slice_derivative hw ht]
      dsimp only [graphDot]
      rw [ht'.1,ht'.2.1]
      ring
  · push Not at hy
    refine ⟨0,fun y h he => (hy y h he).elim,?_⟩
    rw [phaseTime,hd,scalarPath,slice_derivative hw ht]
    simp [A.off_sheet hi hl ht hy]

theorem time_continuous (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I) :
    Continuous (fun z : I × Point =>
      derivWithin (fun s => scalarPath p lam Z s z.2) I z.1.val) := by
  let F := fderivWithin ℝ (W p lam Z) (cylinder I)
  have hf : ContinuousOn F (cylinder I) :=
    (A.W_C1 hi hl).continuousOn_fderivWithin (unique_cylinder hi) le_rfl
  let g (z : I × Point) := ((z.1.val,z.2.1),z.2.2)
  have hg : Continuous g :=
    (continuous_fst.subtypeVal.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hc := hf.comp_continuous hg (fun z => ⟨⟨z.1.property,trivial⟩,trivial⟩)
  refine (hc.clm_apply (continuous_const (y := (((1,0),0) : Event)))).congr fun z => ?_
  exact ((scalar_deriv A hi hl z.1.property z.2).derivWithin (hi _ z.1.property)).symm

theorem time_jets (h : Band.Bump e φ)
    (A : Admissible e I (signedDensity φ) Z)
    (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    {c : ℝ → ℝ} (hc : ContinuousOn c I)
    (hl' : ∀ t ∈ I, HasDerivWithinAt lam (-2*c t*lam t) I t)
    (hB : 0 ≤ B) (hf : ∀ t ∈ I, Bounded (domain e) (m+3) B (rescale Z t (lam t)))
    (hD : 0 ≤ D) (hr : ∀ t ∈ I, Bounded (domain e) (m+1) D (graphDot e I Z t (lam t))) :
    let U := scalarPath (signedDensity φ) lam Z
    CJets (m+2) (fun t : I => U t) ∧
      CJets m (fun t : I => fun z => derivWithin (fun s => U s z) I t.val) := by
  intro U
  have hu := scalar_jets h A.positive A.narrow A hi hl hB hf
  refine ⟨hu,?_⟩
  have hx : CJets m (fun t : I => fun z : Point => fderiv ℝ (U t) z (1,0)) :=
    hu.deriv.lower.clm (ContinuousLinearMap.apply ℝ ℝ ((1,0) : Point))
  have hχ : CJets m (fun t : I => fun _ : Point => c t) :=
    CJets.param (continuousOn_iff_continuous_domRestrict.mp hc)
  have hX : CJets m (fun _ : I => fun z : Point => z.1) := CJets.constant contDiff_fst
  have hv : CJets m (fun t : I => fun z : Point =>
      (2*c t*z.1)*fderiv ℝ (U t) z (1,0)) :=
    ((hχ.prod hX).prod hx).post_smooth (g := fun w : (ℝ × ℝ) × ℝ =>
      (2*w.1.1*w.1.2)*w.2) (by fun_prop)
  have hp : Continuous (Function.uncurry fun t : I => phaseTime I U t (c t)) :=
    (time_continuous A hi hl).add hv.continuous
  obtain ⟨C,hC,hp'⟩ := full_pullback A.positive A.narrow (m+1) hB
    (signedDensity_smooth h) (signedDensity_support h)
  have hb (t : I) : Bounded univ (m+1) (C*D) (phaseTime I U t (c t)) :=
    hp' ⟨_,hf _ t.property,fun z hz =>
      (A.scaled_vertical t.property (lam t) z hz).trans (by norm_num)⟩
      hD (hr _ t.property) (phase_matches A hi hl t.property (hl' _ t.property))
  have hj : CJets m (fun t : I => phaseTime I U t (c t)) := by
    refine uniform_jets hp (fun t => contDiffOn_univ.mp (hb t).reg) (mul_nonneg hC hD) ?_
    intro t j hj z
    simpa only [iteratedFDerivWithin_univ] using (hb t).bound j hj z (mem_univ z)
  have ht := (hj.prod hv).post_smooth (g := fun z : ℝ × ℝ => z.1-z.2) (by fun_prop)
  simpa only [Function.comp_def,phaseTime,add_sub_cancel_right] using ht

theorem spatial {S : ℝ} (h : Band.Bump e φ)
    (A : Admissible e (Icc 0 S) (signedDensity φ) Z)
    (hS : 0 < S) (hl : ContDiffOn ℝ 1 lam (Icc 0 S))
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 S))
    (hl' : ∀ t ∈ Icc 0 S, HasDerivWithinAt lam (-2*c t*lam t) (Icc 0 S) t)
    (hB : 0 ≤ B) (hf : ∀ t ∈ Icc 0 S, Bounded (domain e) (m+3) B (rescale Z t (lam t)))
    (hD : 0 ≤ D) (hr : ∀ t ∈ Icc 0 S,
      Bounded (domain e) (m+1) D (graphDot e (Icc 0 S) Z t (lam t))) :
    let U := scalarPath (signedDensity φ) lam Z
    Spatial S (m+2) U ∧ Spatial S m (UniformDecay.time S U) ∧
      ∀ t ∈ Icc 0 S, ∀ z, HasDerivWithinAt (fun s => U s z)
        (UniformDecay.time S U t z) (Icc 0 S) t := by
  intro U
  have hi := uniqueDiffOn_Icc hS
  obtain ⟨hu,hv⟩ := time_jets h A hi hl hc hl' hB hf hD hr
  exact ⟨spatial_iff.mpr hu,spatial_iff.mpr hv,fun _ ht z =>
    (scalar_deriv A hi hl ht z).differentiableWithinAt.hasDerivWithinAt⟩

end GsqgSingular.LateProfile
