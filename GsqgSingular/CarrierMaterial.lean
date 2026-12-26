/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelIdentity

@[expose] public section

/-!
# Material error of a smooth graph at a fixed frequency

A mismatch of the normal velocity gives the material derivative of the
scalar after multiplication by its vertical derivative. The formula also
holds on the outer edges of the two closed strips.
-/

noncomputable section
namespace GsqgSingular.Carrier

open GraphLevel Set

variable {ε ω X Y t y P : ℝ} {φ : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {I : Set ℝ}
    {G : Event → ℝ}

def materialError (K : ℝ → ℝ → ℝ) (I : Set ℝ) (w : Path) (t : ℝ) (z : Point) :=
  derivWithin (fun s => w s z) I t + fderiv ℝ (w t) z (velocity K (w t) z)

theorem material_eq {W₀ : Event → ℝ} (hW : ContDiffOn ℝ 1 W₀ (cylinder I))
    (hi : UniqueDiffOn ℝ I) (ht : t ∈ I) (K : ℝ → ℝ → ℝ) (z : Point) :
    let D := fderivWithin ℝ W₀ (cylinder I) ((t,z.1),z.2)
    let u := velocity K (slice W₀ t) z
    materialError K I (slice W₀) t z = D ((1,u.1),u.2) := by
  intro D u
  have hd := (hW.differentiableOn one_ne_zero ((t,z.1),z.2)
    ⟨⟨ht,trivial⟩,trivial⟩).hasFDerivWithinAt
  have ht' : HasDerivWithinAt (fun s => slice W₀ s z) (D ((1,0),0)) I t :=
    hd.comp_hasDerivWithinAt (t := cylinder I) t
      ((((hasDerivAt_id' t).prodMk (hasDerivAt_const t z.1)).prodMk
        (hasDerivAt_const t z.2)).hasDerivWithinAt) (fun _ h' => ⟨⟨h',trivial⟩,trivial⟩)
  rw [materialError,ht'.derivWithin (hi t ht),slice_derivative hW ht]
  change D ((1,0),0) + D ((0,u.1),u.2) = _
  rw [←map_add]
  simp

theorem stream_slope {Ψ : Field} {d : Point →L[ℝ] ℝ}
    (hΨ : HasFDerivAt Ψ d (X,y + G ((t,ω*X),y)))
    (ht : t ∈ I) (hy : y ∈ bands ε) (hG : ContDiffOn ℝ 1 G (shape I (bands ε))) :
    let F := fderivWithin ℝ G (shape I (bands ε)) ((t,ω*X),y)
    deriv (fun q => Ψ (q,y + G ((t,ω*q),y))) X =
      d (1,0) + ω * F ((0,1),0) * d (0,1) := by
  intro F
  have hg := (hG.differentiableOn one_ne_zero ((t,ω*X),y)
    ⟨⟨ht,trivial⟩,hy⟩).hasFDerivWithinAt
  have hh : HasDerivAt (fun q => y + G ((t,ω*q),y)) (F ((0,ω),0)) X := by
    have ha : HasDerivAt (fun q : ℝ => ω*q) ω X := by
      simpa only [mul_one] using (hasDerivAt_id' X).const_mul ω
    exact (hg.comp_hasDerivAt (t := shape I (bands ε)) X
      (((hasDerivAt_const X t).prodMk ha).prodMk (hasDerivAt_const X y))
      (Filter.Eventually.of_forall fun _ => ⟨⟨ht,trivial⟩,hy⟩)).const_add y
  have hd : HasDerivAt (fun q => Ψ (q,y + G ((t,ω*q),y))) (d (1,F ((0,ω),0))) X :=
    hΨ.comp_hasDerivAt X ((hasDerivAt_id' X).prodMk hh)
  rw [hd.deriv,split_plane,one_mul,
    show (((0,ω),0):Event) = ω • (((0,1),0):Event) by simp,map_smul,smul_eq_mul]

theorem material_algebra (ω : ℝ) (D F : Event →L[ℝ] ℝ) (d : Point →L[ℝ] ℝ)
    (h₁ : D ((0,1),0) = -(ω * F ((0,1),0)) * D ((0,0),1))
    (h₂ : D ((1,0),0) = -F ((1,0),0) * D ((0,0),1)) :
    D ((1,-d (0,1)),d (1,0)) =
      (d (1,0) + ω*F ((0,1),0)*d (0,1) - F ((1,0),0)) * D ((0,0),1) := by
  rw [show (((1,-d (0,1)),d (1,0)):Event) =
    ((1,-d (0,1)),0) + d (1,0) • (((0,0),1):Event) by simp,
    map_add,map_smul,smul_eq_mul,split_graph,h₁,h₂]
  ring

theorem material_on_sheet (A : Admissible ε I (signedDensity φ) G)
    (hs : GraphLevel.Identity I ε φ (fun _ => ω) G K
      (scalarPath (signedDensity φ) (fun _ => ω) G))
    (hi : UniqueDiffOn ℝ I) (ht : t ∈ I) (hy : y ∈ bands ε) (X : ℝ) :
    let Y := y + G ((t,ω*X),y)
    let D := fderivWithin ℝ (W (signedDensity φ) (fun _ => ω) G) (cylinder I) ((t,X),Y)
    let F := fderivWithin ℝ G (shape I (bands ε)) ((t,ω*X),y)
    let U := fun q => graphPotential K ω (signedDensity φ) (slice G t) (ω*q,y)
    materialError K I (scalarPath (signedDensity φ) (fun _ => ω) G) t (X,Y) =
      (deriv U X - F ((1,0),0)) * D ((0,0),1) ∧
    (1 + F ((0,0),1)) * D ((0,0),1) = -signedDensity φ y := by
  intro Y D F U
  let w := scalarPath (signedDensity φ) (fun _ => ω) G
  let d := fderiv ℝ (potential K (w t)) (X,Y)
  have hl : ContDiffOn ℝ 1 (fun _ : ℝ => ω) I := contDiffOn_const
  have hl' : HasDerivWithinAt (fun _ : ℝ => ω) (-2*0*ω) I t := by
    simpa using (hasDerivAt_const t ω).hasDerivWithinAt (s := I)
  obtain ⟨h₁,h₂,h₃⟩ := A.kinematics hi hl ht hy (χ := 0) hl' X
  refine ⟨?_,h₃⟩
  have hd : HasFDerivAt (potential K (w t)) d (X,Y) :=
    ((hs.potential_C1 t ht).differentiable one_ne_zero _).hasFDerivAt
  have hu : U = fun q => potential K (w t) (q,y + G ((t,ω*q),y)) :=
    funext fun q => (hs.restricted t ht q y hy).symm
  have h₄ : deriv U X = d (1,0) + ω * F ((0,1),0) * d (0,1) := by
    rw [hu]
    exact stream_slope (X := X) (ω := ω) (y := y) hd ht hy A.smooth
  rw [h₄]
  exact (material_eq (A.W_C1 hi hl) hi ht K (X,Y)).trans
    (material_algebra ω D F d h₁ (by
      simp only [mul_zero,zero_mul,sub_zero] at h₂
      exact h₂))

theorem material_off_sheet (A : Admissible ε I (signedDensity φ) G)
    (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hy : ∀ y ∈ bands ε, Y ≠ y + G ((t,ω*X),y)) :
    materialError K I (scalarPath (signedDensity φ) (fun _ => ω) G) t (X,Y) = 0 := by
  have hl : ContDiffOn ℝ 1 (fun _ : ℝ => ω) I := contDiffOn_const
  have he := material_eq (A.W_C1 hi hl) hi ht K (X,Y)
  refine he.trans ?_
  rw [A.off_sheet hi hl ht hy]
  rfl

theorem slope_density_bound {u v a P : ℝ} (hu : ‖u‖ ≤ 1/16)
    (he : (1+u)*v = -a) (ha : |a| ≤ P) : |v| ≤ 2*P := by
  have hl : 1/2 ≤ 1+u := by
    rw [Real.norm_eq_abs] at hu
    linarith [(abs_le.mp hu).1]
  have hm := mul_le_mul_of_nonneg_right (hl.trans (le_abs_self (1+u))) (abs_nonneg v)
  rw [←abs_mul,he,abs_neg] at hm
  linarith

/-- Uniform material residual for an arbitrary smooth approximation
to the level equation, with the physical unscaled time and space. -/
theorem material_bound {C : ℝ} (A : Admissible ε I (signedDensity φ) G)
    (hs : GraphLevel.Identity I ε φ (fun _ => ω) G K
      (scalarPath (signedDensity φ) (fun _ => ω) G))
    (hi : UniqueDiffOn ℝ I) (ht : t ∈ I) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hp : ∀ y ∈ bands ε, |signedDensity φ y| ≤ P)
    (hf : ∀ X : ℝ, ∀ y ∈ bands ε,
      |deriv (fun q => graphPotential K ω (signedDensity φ) (slice G t) (ω*q,y)) X -
        fderivWithin ℝ G (shape I (bands ε)) ((t,ω*X),y) ((1,0),0)| ≤ C)
    (z : Point) :
    |materialError K I (scalarPath (signedDensity φ) (fun _ => ω) G) t z| ≤ C * (2*P) := by
  obtain ⟨X,Y⟩ := z
  by_cases h : ∃ y ∈ bands ε, Y = y + G ((t,ω*X),y)
  · obtain ⟨y,hy,rfl⟩ := h
    obtain ⟨he,hv⟩ := material_on_sheet A hs hi ht hy X
    have hd := A.slope ((t,ω*X),y) ⟨⟨ht,trivial⟩,hy⟩
    rw [he,abs_mul]
    exact mul_le_mul (hf X y hy) (slope_density_bound hd hv (hp y hy)) (abs_nonneg _) hC
  · push Not at h
    rw [material_off_sheet A hi ht h,abs_zero]
    positivity

end GsqgSingular.Carrier
