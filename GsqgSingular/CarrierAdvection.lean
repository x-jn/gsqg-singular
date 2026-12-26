/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierTransport

@[expose] public section

/-!
# Nonzero advection of the physical scalar

On the positive central level the normal velocity has the opposite sign
to the frozen density derivative. The actual transport term therefore
has a positive lower bound on the scale of the growth rate times the
amplitude.
-/

noncomputable section
namespace GsqgSingular.Carrier

open GraphLevel Set

variable {ε ω α L X t y : ℝ} {φ : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {I : Set ℝ}
    {G : Event → ℝ} {Z : Coeff} {p : ℕ}

theorem advection_on_sheet (A : Admissible ε I (signedDensity φ) G)
    (hs : GraphLevel.Identity I ε φ (fun _ => ω) G K
      (scalarPath (signedDensity φ) (fun _ => ω) G))
    (hi : UniqueDiffOn ℝ I) (ht : t ∈ I) (hy : y ∈ bands ε) (X : ℝ) :
    let W₀ := W (signedDensity φ) (fun _ => ω) G
    let θ := slice W₀ t
    let z := (X,y + G ((t,ω*X),y))
    let D := fderivWithin ℝ W₀ (cylinder I) ((t,X),z.2)
    let U := fun q => graphPotential K ω (signedDensity φ) (slice G t) (ω*q,y)
    fderiv ℝ θ z (velocity K θ z) = deriv U X * D ((0,0),1) := by
  intro W₀ θ z D U
  let F := fderivWithin ℝ G (shape I (bands ε)) ((t,ω*X),y)
  have hl : ContDiffOn ℝ 1 (fun _ : ℝ => ω) I := contDiffOn_const
  have hl' : HasDerivWithinAt (fun _ : ℝ => ω) (-2*0*ω) I t := by
    simpa using (hasDerivAt_const t ω).hasDerivWithinAt (s := I)
  have he := (material_on_sheet A hs hi ht hy X).1
  have hu := material_eq (A.W_C1 hi hl) hi ht K z
  have h₀ : D ((1,0),0) = -F ((1,0),0) * D ((0,0),1) := by
    have hh := (A.kinematics hi hl ht hy (χ := 0) hl' X).2.1
    simp only [mul_zero,zero_mul,sub_zero] at hh
    exact hh
  let u := velocity K θ z
  have hd : D ((1,u.1),u.2) = (deriv U X - F ((1,0),0)) * D ((0,0),1) :=
    hu.symm.trans he
  have hm : fderiv ℝ θ z u = D ((0,u.1),u.2) :=
    slice_derivative (A.W_C1 hi hl) ht z u
  rw [show (((1,u.1),u.2):Event) = ((1,0),0) + ((0,u.1),u.2) by simp,
    map_add,h₀] at hd
  exact hm.trans (by linarith only [hd])

theorem negative_slope_lower {u v a : ℝ} (hu : ‖u‖ ≤ 1/16)
    (he : (1+u)*v = -a) (ha : 0 < a) : a/2 ≤ -v := by
  rw [Real.norm_eq_abs] at hu
  have hl : 0 < 1+u := by linarith [(abs_le.mp hu).1]
  have hr : 1+u ≤ 2 := by linarith [(abs_le.mp hu).2]
  by_contra! h
  nlinarith only [he,mul_lt_mul_of_pos_left h hl,mul_le_mul_of_nonneg_right hr ha.le]

theorem accurate.advection {C c : ℝ} (H : accurate α ε ω L C φ p Z)
    (h : Band.Bump ε φ) (ht : t ≤ 0)
    (hv : ∀ y ∈ Band.I ε,
      let r := carrierAmplitude L ω t
      deriv (alongGraph α ω φ p Z r y) 0 ≤ -(ω*L^(-40:ℝ)*c*r) ∧
      -(ω*L^(-40:ℝ)*c*r) < 0) :
    let r := carrierAmplitude L ω t
    let θ := sheet φ p Z L ω t
    let z := ((0:ℝ),1 + displacement p Z r (0,1))
    0 < ω*L^(-40:ℝ)*c*r * (φ 1 ^ 2 / 2) ∧
      ω*L^(-40:ℝ)*c*r * (φ 1 ^ 2 / 2) ≤ fderiv ℝ θ z (velocity (uncut α) θ z) := by
  intro r θ z
  have A := H.1
  have hs := H.2.1
  have he := A.positive
  have hy : (1:ℝ) ∈ Band.I ε := ⟨by linarith, by linarith⟩
  have h₁ : (1:ℝ) ∈ bands ε := Or.inl hy
  have ht' : t ∈ Iic (0:ℝ) := ht
  have hφ : 0 < φ 1 ^ 2 := sq_pos_of_ne_zero ((h.active 1).mpr (by simpa using he))
  have hp : signedDensity φ 1 = φ 1 ^ 2 := by
    simp [signedDensity,h.left_zero A.narrow (by norm_num : (-1:ℝ) ≤ 0)]
  let G := motion p Z L ω
  let z' : Point := (0,1 + G ((t,ω*0),1))
  let D := fderivWithin ℝ (W (signedDensity φ) (fun _ => ω) G)
    (cylinder (Iic 0)) ((t,0),z'.2)
  let v := deriv (alongGraph α ω φ p Z r 1) 0
  have h₂ : z = z' := by
    unfold z'
    rw [mul_zero]
    rfl
  have h₃ : fderiv ℝ θ z' (velocity (uncut α) θ z') = v * D ((0,0),1) :=
    advection_on_sheet A hs (uniqueDiffOn_Iic 0) ht' h₁ 0
  have h₄ := (material_on_sheet A hs (uniqueDiffOn_Iic 0) ht' h₁ 0).2
  rw [hp] at h₄
  have hslope : φ 1 ^ 2 / 2 ≤ -D ((0,0),1) :=
    negative_slope_lower (A.slope ((t,ω*0),1) ⟨⟨ht',trivial⟩,h₁⟩) h₄ hφ
  have hneg : v ≤ -(ω*L^(-40:ℝ)*c*r) := (hv 1 hy).1
  have hlt : -(ω*L^(-40:ℝ)*c*r) < 0 := (hv 1 hy).2
  have hpos : 0 < ω*L^(-40:ℝ)*c*r := by linarith only [hlt]
  have hn : ω*L^(-40:ℝ)*c*r ≤ -v := by linarith only [hneg]
  rw [h₂,h₃,←neg_mul_neg v]
  exact ⟨mul_pos hpos (half_pos hφ),
    mul_le_mul hn hslope (half_pos hφ).le
      (hpos.le.trans hn)⟩

end GsqgSingular.Carrier
