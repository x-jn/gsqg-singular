/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandSeparation
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section

/-!
# The continued projection gives the full isolated kernel

For the real squared generator, the range of the continued projection
is exactly the eigenspace. The shift is invertible on the complementary
space, and small nonzero real perturbations of the shift are invertible
on the whole space. At positive squared rate the projection splits
into the two modal terms with opposite rates.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

section Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {S P : E →L[ℝ] E}

structure IsolatedKernel (S P : E →L[ℝ] E) : Prop where
  idem : ∀ x, P (P x) = P x
  kernel : ∀ x, S x = 0 ↔ P x = x
  complement : ∀ y, P y = 0 → ∃! x, P x = 0 ∧ S x = y
  punctured : ∀ᶠ r : ℝ in 𝓝[≠] 0, IsUnit (S + r • (1 : E →L[ℝ] E))

theorem isolatedKernel_of_unit (hSP : ∀ x, S (P x) = 0) (hPS : ∀ x, P (S x) = 0)
    (hP : ∀ x, P (P x) = P x) (h : IsUnit (S + P)) : IsolatedKernel S P := by
  have hu := ContinuousLinearMap.isUnit_iff_bijective.mp h
  refine ⟨hP,fun x => ?_,fun y hy => ?_,?_⟩
  · constructor
    · intro hx
      exact hu.1 (by rw [add_apply,add_apply,hx,hSP,hP])
    intro hx
    exact (congrArg S hx).symm.trans (hSP x)
  · obtain ⟨x,hx⟩ := hu.2 y
    rw [add_apply] at hx
    have hp := congrArg P hx
    rw [map_add,hPS,hP,zero_add,hy] at hp
    rw [hp,add_zero] at hx
    refine ⟨x,⟨hp,hx⟩,fun u hv => hu.1 ?_⟩
    rw [add_apply,add_apply,hp,hx,hv.1,hv.2]
  have hc : Continuous (fun r : ℝ => S + r • (1 : E →L[ℝ] E) + P) := by fun_prop
  have ht := hc.continuousWithinAt (x := 0) (s := {0}ᶜ) |>.tendsto
  have hm : IsUnit (S + (0:ℝ) • (1 : E →L[ℝ] E) + P) := by simpa using h
  filter_upwards [self_mem_nhdsWithin,ht.eventually (Units.isOpen.mem_nhds hm)] with r hr hr'
  have hn : r ≠ 0 := hr
  have hb := ContinuousLinearMap.isUnit_iff_bijective.mp hr'
  have he (x : E) : (S + r • (1 : E →L[ℝ] E)) x = S x + r • x := rfl
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · intro x y hxy
    apply hb.1
    have hp := congrArg P hxy
    rw [he,he,map_add,map_add,map_smul,map_smul,hPS,hPS,zero_add,zero_add] at hp
    change (S + r • (1 : E →L[ℝ] E)) x + P x = (S + r • (1 : E →L[ℝ] E)) y + P y
    rw [hxy,smul_right_injective _ hn hp]
  intro y
  obtain ⟨x,hx⟩ := hb.2 y
  refine ⟨x + r⁻¹ • P x,?_⟩
  rw [map_add,map_smul,he (P x),hSP,zero_add,inv_smul_smul₀ hn]
  exact hx

omit [CompleteSpace E] in
private theorem shift_continuousAt {K D : ℝ × ℝ → E →L[ℝ] E}
    {T : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hK : ContinuousAt K z)
    (hD : ContinuousAt D z) (hT : ContinuousAt T z) :
    ContinuousAt (fun w => (K w * D w + T w • (1 : E →L[ℝ] E)).prodMap
      (D w * K w + T w • (1 : E →L[ℝ] E))) z := by
  let I (w : ℝ × ℝ) := T w • (1 : E →L[ℝ] E)
  let A (w : ℝ × ℝ) := K w * D w + I w
  let B (w : ℝ × ℝ) := D w * K w + I w
  have hI : ContinuousAt I z := hT.smul continuousAt_const
  have ha : ContinuousAt A z := (hK.mul hD).add hI
  have hb : ContinuousAt B z := (hD.mul hK).add hI
  let F := ContinuousLinearMap.prodMapL ℝ E E E E
  have hc : ContinuousAt (F ∘ (fun w => (A w,B w))) z :=
    (F.continuous.continuousAt (x := (A z,B z))).comp
      (f := fun w => (A w,B w)) (ha.prodMk hb)
  exact hc

end Operator

variable {q R ε t : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {z : ℝ × ℝ}
  {s : Scales q R ε} {p : Profile ε ν} {x y : Space ν}

theorem pairShift_continuousAt (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ activeBand ν q) {T : ℝ × ℝ → ℝ} (hT : ContinuousAt T z) :
    ContinuousAt (fun w => pairShift s p w (T w)) z :=
  shift_continuousAt (E := Space ν) (z := z) (T := T)
    (K := fun w => formOp s p w.1 w.2 0) (D := fun w => formOp s p w.1 w.2 2)
    (formOp_joint_analyticAt s p ⟨le_rfl,by norm_num⟩ hz.1).continuousAt
    (formOp_joint_analyticAt s p ⟨by norm_num,le_rfl⟩ hz.1).continuousAt hT

theorem phaseProjection_isolated (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ activeBand ν q) :
    ∃ (T : ℝ × ℝ → ℝ) (X Y : ℝ × ℝ → Space ν),
      AnalyticAt ℝ T z ∧ AnalyticAt ℝ X z ∧ AnalyticAt ℝ Y z ∧
      AnalyticAt ℝ (fun w => pairProjection (X w) (Y w)) z ∧
      (∀ w ∈ activeBand ν q, T w = tauSq ν q w.1 w.2 ∧
        X w = phaseXi s p w ∧ Y w = phaseEta s p w) ∧
      ∀ᶠ w in 𝓝 z, SignedPhase s p w (T w) (X w) (Y w) ∧
        IsolatedKernel (pairShift s p w (T w)) (pairProjection (X w) (Y w)) := by
  obtain ⟨T,X,Y,ht,hx,hy,he,hh⟩ := phase_analytic_extension s p hz
  have hp := pairProjection_analyticAt hx hy
  have hu := (pairShift_continuousAt s p hz ht.continuousAt).add hp.continuousAt
  have h₀ : IsUnit (pairShift s p z (T z) + pairProjection (X z) (Y z)) := by
    rw [(he _ hz).1,(he _ hz).2.1,(he _ hz).2.2]
    exact phase_shift_unit s p hz
  refine ⟨T,X,Y,ht,hx,hy,hp,he,?_⟩
  filter_upwards [hh,hu.tendsto.eventually (Units.isOpen.mem_nhds h₀)] with w h hw
  exact ⟨h,isolatedKernel_of_unit h.shift_projection h.projection_shift h.projection_idem hw⟩

theorem SignedPhase.projection_split (h : SignedPhase s p z t x y) {a : ℝ}
    (ha : a ≠ 0) (ht : t = a ^ 2) :
    pairGenerator s p z (x,a • y) = a • (x,a • y) ∧
    pairGenerator s p z (x,(-a) • y) = (-a) • (x,(-a) • y) ∧
    ∀ u : Space ν × Space ν, pairProjection x y u =
      ((⟪y,u.1⟫_ℝ + ⟪x,u.2⟫_ℝ / a)/2) • (x,a • y) +
      ((⟪y,u.1⟫_ℝ - ⟪x,u.2⟫_ℝ / a)/2) • (x,(-a) • y) := by
  have hm (b : ℝ) (hb : t = b ^ 2) :
      pairGenerator s p z (x,b • y) = b • (x,b • y) := by
    change (formOp s p z.1 z.2 0 (b • y),-formOp s p z.1 z.2 2 x) = (b • x,b • b • y)
    rw [map_smul,h.response,h.eqn,neg_smul,neg_neg,smul_smul,hb,sq]
  refine ⟨hm a ht,hm (-a) (by rw [neg_sq,ht]),fun u => ?_⟩
  let m := ⟪y,u.1⟫_ℝ
  let n := ⟪x,u.2⟫_ℝ
  let c := (m+n/a)/2
  let d := (m-n/a)/2
  have hm' : c+d = m := by unfold c d; ring
  have hn' : c*a + d*(-a) = n := by
    unfold c d
    field_simp
    ring
  change (m • x,n • y) = (c • x + d • x,c • a • y + d • (-a) • y)
  rw [← add_smul,hm',smul_smul,smul_smul,← add_smul,hn']

end GsqgSingular.Band
