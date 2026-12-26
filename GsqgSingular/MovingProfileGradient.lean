/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileTaylor
public import GsqgSingular.MovingProfileTransport
public import GsqgSingular.GraphLevelGradient

@[expose] public section

/-!
# Local C¹ transfer from the graph to the moving scalar

On the graph use the two coordinate identities for its differential.
Off the graph, if the flat derivative were large, every label within
the current displacement of the observation height would lie on the
bands. The intermediate value theorem would then place the point on
the displaced graph.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open GraphLevel OldField

variable {e t X Y B η d : ℝ} {φ p lam : ℝ → ℝ}
  {I : Set ℝ} {Z : Event → ℝ}

def horizontal (e : ℝ) (I : Set ℝ) (lam : ℝ → ℝ)
    (Z : Event → ℝ) (t X η : ℝ) : Prop :=
  ∀ y ∈ bands e, |lam t *
    fderivWithin ℝ Z (shape I (bands e)) ((t,lam t*X),y) ((0,1),0)| ≤ η

theorem off_sheet_density (A : Admissible e I p Z) (ht : t ∈ I)
    (hb : 0 ≤ B) (hl : ∀ y z, |p y - p z| ≤ B*|y-z|)
    (hη : 0 ≤ η) (hz : size e lam Z t X η)
    (h : ∀ y ∈ bands e, Y ≠ y + Z ((t,lam t*X),y)) :
    |p Y| ≤ B*η := by
  by_contra! hg
  have hin : Icc (Y-η) (Y+η) ⊆ bands e := by
    intro y hy
    by_contra hn
    have hh := hl Y y
    rw [A.support_bands hn,sub_zero] at hh
    have hy' : |Y-y| ≤ η := abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩
    exact hg.not_ge (hh.trans (mul_le_mul_of_nonneg_left hy' hb))
  have hI : Y-η ≤ Y+η := by linarith
  have hc : ContinuousOn (fun y => y+Z ((t,lam t*X),y)) (Icc (Y-η) (Y+η)) :=
    continuousOn_id.add (A.smooth.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨⟨ht,trivial⟩,hin hy⟩))
  have h₁ := abs_le.mp (hz _ (hin (left_mem_Icc.mpr hI)))
  have h₂ := abs_le.mp (hz _ (hin (right_mem_Icc.mpr hI)))
  have hh : Y ∈ Icc ((Y-η)+Z ((t,lam t*X),Y-η)) ((Y+η)+Z ((t,lam t*X),Y+η)) :=
    ⟨by linarith only [h₁.2],by linarith only [h₂.1]⟩
  obtain ⟨y,hy,heq⟩ := intermediate_value_Icc hI hc hh
  exact h y (hin hy) heq.symm

theorem gradient_on_sheet (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I) (ht : t ∈ I) {y : ℝ} (hy : y ∈ bands e)
    (hb : 0 ≤ B) (hP : ∀ z, |p z| ≤ B) (hL : ∀ z w, |p z-p w| ≤ B*|z-w|)
    (hη : 0 ≤ η) (hz : size e lam Z t X η)
    (hv : slope e I lam Z t X η) (hh : horizontal e I lam Z t X η) :
    let Y := y + Z ((t,lam t*X),y)
    let G := fderiv ℝ (scalarPath p lam Z t) (X,Y)
    |G (1,0)| ≤ 2*B*η ∧ |G (0,1)+p Y| ≤ 3*B*η := by
  intro Y G
  let F := fderivWithin ℝ Z (shape I (bands e)) ((t,lam t*X),y)
  let D := fderivWithin ℝ (W p lam Z) (cylinder I) ((t,X),Y)
  have hd := A.differential_on_graph hi hl ht hy
    (hl.differentiableOn one_ne_zero _ ht).hasDerivWithinAt X
  have he (v w : ℝ) : D ((0,v),w) = v*D ((0,1),0)+w*D ((0,0),1) := by
    rw [show (((0,v),w) : Event) = v • (((0,1),0) : Event) + w • (((0,0),1) : Event)
        by simp,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hyD : (1+F ((0,0),1))*D ((0,0),1) = -p y := by
    have hh' := hd 0 0 1
    simp only [mul_zero,add_zero,mul_one] at hh'
    change D ((0,0),1+F ((0,0),1)) = -p y at hh'
    rwa [he,zero_mul,zero_add] at hh'
  have hxD : D ((0,1),0) = -(lam t * F ((0,1),0))*D ((0,0),1) := by
    have hh' := hd 0 1 0
    simp only [mul_zero,add_zero,zero_add,mul_one] at hh'
    change D ((0,1),F ((0,lam t),0)) = 0 at hh'
    rw [he,one_mul,show (((0,lam t),0) : Event) = lam t • (((0,1),0) : Event) by simp,
      map_smul,smul_eq_mul] at hh'
    linarith
  have hyF : |F ((0,0),1)| ≤ 1/16 := A.slope _ ⟨⟨ht,trivial⟩,hy⟩
  have hdy : |D ((0,0),1)| ≤ 2*B := by
    have hpos : 1/2 ≤ |1 + F ((0,0),1)| := by
      linarith [le_abs_self (1 + F ((0,0),1)),(abs_le.mp hyF).1]
    have hn := congrArg abs hyD
    rw [abs_mul,abs_neg] at hn
    linarith [mul_le_mul_of_nonneg_right hpos (abs_nonneg (D ((0,0),1))),hP y]
  have hdx : G (1,0) = D ((0,1),0) := slice_derivative (A.W_C1 hi hl) ht _ _
  have hdy' : G (0,1) = D ((0,0),1) := slice_derivative (A.W_C1 hi hl) ht _ _
  constructor
  · rw [hdx,hxD,abs_mul,abs_neg,mul_comm (2*B)]
    exact mul_le_mul (hh _ hy) hdy (abs_nonneg _) hη
  · have hm : |Y-y| ≤ η := by simpa [Y] using hz _ hy
    have h₁ := (hL Y y).trans (mul_le_mul_of_nonneg_left hm hb)
    have h₂ : |F ((0,0),1)*D ((0,0),1)| ≤ η*(2*B) := by
      rw [abs_mul]
      exact mul_le_mul (hv _ hy) hdy (abs_nonneg _) hη
    rw [hdy',show D ((0,0),1)+p Y = (p Y-p y)-F ((0,0),1)*D ((0,0),1)
        by linarith only [hyD]]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem gradient_error (hp : Band.Bump e φ)
    (A : Admissible e I (signedDensity φ) Z) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I) (ht : t ∈ I)
    (hb : 0 ≤ B) (hP : ∀ z, |signedDensity φ z| ≤ B)
    (hL : ∀ z w, |signedDensity φ z-signedDensity φ w| ≤ B*|z-w|)
    (hη : 0 ≤ η) (hz : size e lam Z t X η)
    (hv : slope e I lam Z t X η) (hh : horizontal e I lam Z t X η) (Y : ℝ) :
    ‖fderiv ℝ (scalarPath (signedDensity φ) lam Z t - strip φ) (X,Y)‖ ≤ 5*B*η := by
  let p := signedDensity φ
  let G := fderiv ℝ (scalarPath p lam Z t) (X,Y)
  have h₀ : |G (1,0)| ≤ 2*B*η ∧ |G (0,1)+p Y| ≤ 3*B*η := by
    by_cases h : ∃ y ∈ bands e, Y = y+Z ((t,lam t*X),y)
    · obtain ⟨y,hy,heq⟩ := h
      subst Y
      exact gradient_on_sheet A hi hl ht hy hb hP hL hη hz hv hh
    push Not at h
    have hg : G = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      exact (slice_derivative (A.W_C1 hi hl) ht (X,Y) v).trans
        (by rw [A.off_sheet hi hl ht h]; rfl)
    simp [hg]
    exact ⟨by positivity,(off_sheet_density A ht hb hL hη hz h).trans
      (by linarith only [mul_nonneg hb hη])⟩
  have hf : ContDiff ℝ 1 (scalarPath p lam Z t) := slice_smooth (A.W_C1 hi hl) ht
  rw [fderiv_sub (hf.differentiable (by simp) _) ((strip_smooth hp).differentiable (by simp) _)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖G v - fderiv ℝ (strip φ) (X,Y) v‖ ≤ _
  rw [strip_linear hp]
  have heq : G v = v.1*G (1,0)+v.2*G (0,1) := by
    have hn : v = v.1 • ((1,0) : Point)+v.2 • ((0,1) : Point) := by ext <;> simp
    exact (congrArg G hn).trans (by simp only [map_add,map_smul,smul_eq_mul])
  change |G v - -p Y*v.2| ≤ _
  rw [heq,show v.1*G (1,0)+v.2*G (0,1)- -p Y*v.2 =
    v.1*G (1,0)+v.2*(G (0,1)+p Y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (norm_fst_le v) h₀.1 (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le v) h₀.2 (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem near_of_graph (hp : Band.Bump e φ)
    (A : Admissible e I (signedDensity φ) Z) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I) (ht : t ∈ I)
    (hb : 0 ≤ B) (hP : ∀ z, |signedDensity φ z| ≤ B)
    (hL : ∀ z w, |signedDensity φ z-signedDensity φ w| ≤ B*|z-w|)
    (hη : 0 ≤ η) (hz : ∀ X : ℝ, |X| ≤ 2*d →
      size e lam Z t X η ∧ slope e I lam Z t X η ∧ horizontal e I lam Z t X η) :
    nearShear φ d (5*B*η) (scalarPath (signedDensity φ) lam Z t) := by
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := hz _ hx
  exact ⟨(scalar_small hp A ht hP hη h₁).trans (by linarith only [mul_nonneg hb hη]),
    gradient_error hp A hi hl ht hb hP hL hη h₁ h₂ h₃ _⟩

end GsqgSingular.MovingProfile
end
