module

public import GsqgSingular.PropagatorHigh
public import GsqgSingular.PropagatorSum

@[expose] public section

/-! # From the two-window bounds ev:I and ev:J to ev:lv

At low frequency the ordinary exponential and frequency factors have
a uniform upper bound. The early denominator is Γ rₑ with Γ = Q^C₆.
The early source therefore costs one power of Γ on the late interval,
whereas the term n_J rₑ is absorbed with no loss of Γ.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set

variable {E : Type*} [NormedAddCommGroup E] {X : ℝ → E}
    {k f F L P Q S T s₀ h r₀ Γ C D K U nI nJ a aI R : ℝ}

def lowFactor (M : ℕ) (F : ℝ) := Real.exp (F * (7/2) / 16) * (9/2)^M * Real.sqrt 2

theorem lowFactor_nonneg (M : ℕ) (F : ℝ) : 0 ≤ lowFactor M F := by
  unfold lowFactor
  positivity

theorem low_factor_le (M : ℕ) (hf : 0 < f) (hF : f ≤ F) (hp : 1 ≤ P)
    (hk : k ∈ Icc 0 (7/2)) (hR : R ≤ baseRadius f P) :
    Real.exp (R * k) * vFactor M k ≤ lowFactor M F := by
  have hF₀ := hf.trans_le hF
  have hp₀ := zero_lt_one.trans_le hp
  have h₀ : R ≤ F / 16 := hR.trans (div_le_div₀ hF₀.le hF (by norm_num)
    (by linarith only [hp] : 16 ≤ 16 * P))
  have h₁ : R * k ≤ F * (7/2) / 16 :=
    (mul_le_mul h₀ hk.2 hk.1 (by positivity)).trans_eq (by ring)
  have h₂ : 1 + |k| ≤ 9/2 := by rw [abs_of_nonneg hk.1]; linarith only [hk.2]
  rw [vFactor,lowFactor,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (Real.exp_le_exp.mpr h₁) (pow_le_pow_left₀ (by positivity) h₂ M)
      (by positivity) (Real.exp_pos _).le) (Real.sqrt_nonneg _)

theorem linearCost_one (hL : 1 ≤ L) (hp : 1 ≤ P) (k : ℝ) :
    1 ≤ linearCost L P k := by
  unfold linearCost
  split
  · exact one_le_pow₀ hL
  split
  · exact one_le_pow₀ hL
  · exact one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ hL)

/-- Normalize both windows, including the times before the moving
left endpoint in the common horizon. Here K is the spectral cost. -/
theorem two_window_weight {t : ℝ} (he : -S ∈ Icc s₀ 0) (ht : t ≤ 0)
    (hΓ : 1 ≤ Γ) (hD₀ : 0 ≤ D) (hD : D ≤ Γ) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (haI : 0 ≤ aI) (hn : 0 ≤ nJ) (hr : 0 < r₀)
    (hnI : nI ≤ U * (Γ * amplitude r₀ h (-S)) * aI)
    (hI : ∀ s ∈ Icc s₀ (-S), ‖X s‖ ≤ D * (nI + nJ * amplitude r₀ h (-S)))
    (hJ : ∀ s ∈ Icc (-S) 0, ‖X s‖ ≤ C * K * nJ * amplitude r₀ h s +
      D * (nJ * amplitude r₀ h (-S) + nI * amplitude r₀ h s / amplitude r₀ h (-S))) :
    ‖X (max s₀ t)‖ ≤ ((C+1) * K * nJ + D * U * Γ * aI) *
      energyWeight (Γ * amplitude r₀ h (-S)) r₀ h S t := by
  let e := amplitude r₀ h (-S)
  let r := amplitude r₀ h t
  let ω := Γ * e
  have he₀ : 0 < e := mul_pos hr (Real.exp_pos _)
  have hr₀ : 0 ≤ r := amplitude_nonneg hr.le h t
  have hΓ₀ := zero_lt_one.trans_le hΓ
  have hω : 0 < ω := mul_pos hΓ₀ he₀
  have hK₀ := zero_le_one.trans hK
  have hkn := mul_le_mul_of_nonneg_right hK hn
  have h₁ : D * (nJ * e) ≤ K * nJ * ω := by
    calc
      _ ≤ Γ * (nJ * e) := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = nJ * ω := by unfold ω; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [one_mul] using hkn) hω.le
  rcases le_total t (-S) with hti | htj
  · have hv := hI _ (show max s₀ t ∈ Icc s₀ (-S) from
      ⟨le_max_left _ _,max_le he.1 hti⟩)
    have h₂ : D * nI ≤ D * U * Γ * aI * ω := by
      calc
        _ ≤ D * (U * ω * aI) := mul_le_mul_of_nonneg_left hnI hD₀
        _ = D * U * 1 * aI * ω := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hΓ (by positivity)) haI) hω.le
    have hw := energyWeight_ge hr.le ω h S t
    refine hv.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity)))
    change D * (nI + nJ * e) ≤ _
    linarith only [h₁,h₂,show 0 ≤ C*K*nJ*ω by positivity]
  rw [max_eq_right (he.1.trans htj),energyWeight,ite_eq_right htj.not_gt]
  have h₂ : D * (nI * r / e) ≤ D * U * Γ * aI * r := by
    calc
      _ ≤ D * (U * (Γ * e) * aI * r / e) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnI hr₀) he₀.le) hD₀
      _ = _ := by field_simp
  refine (hJ _ ⟨htj,ht⟩).trans ?_
  change C*K*nJ*r + D * (nJ*e + nI*r/e) ≤ ((C+1)*K*nJ + D*U*Γ*aI) * (ω+r)
  linarith only [h₁,h₂,show 0 ≤ C*K*nJ*ω by positivity,show 0 ≤ K*nJ*r by positivity,
    show 0 ≤ D*U*Γ*aI*ω by positivity]

/-- Low-frequency branch of ev:lv on the moving strip. The upper
frequency F can be fixed at the cutoff κ₀. -/
theorem ev_lv_moving_low (M : ℕ) (hk : k ∈ Icc 0 (7/2)) (hf : 0 < f) (hF : f ≤ F)
    (hL : 1 ≤ L) (hp : 1 ≤ P) (hQ : 0 < Q) (hS : 0 < S)
    (he : -S ∈ Icc s₀ 0) (hs : -(Q^2) ≤ s₀)
    (hΓ : 1 ≤ Γ) (hD₀ : 0 ≤ D) (hD : D ≤ Γ)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (haI : 0 ≤ aI) (hn : 0 ≤ nJ) (hr : 0 < r₀)
    (hnI : nI ≤ U * (Γ * amplitude r₀ h (-S)) * aI) (hnJ : nJ ≤ K * r₀ * a)
    (hI : ∀ s ∈ Icc s₀ (-S), ‖X s‖ ≤ D * (nI + nJ * amplitude r₀ h (-S)))
    (hJ : ∀ s ∈ Icc (-S) 0, ‖X s‖ ≤ C * linearCost L P k * nJ * amplitude r₀ h s +
      D * (nJ * amplitude r₀ h (-S) + nI * amplitude r₀ h s / amplitude r₀ h (-S))) :
    let V := vSup (-(Q^2)) (movingRadius f P Q S)
      (energyWeight (Γ * amplitude r₀ h (-S)) r₀ h S) M k (fun t => X (max s₀ t))
    0 ≤ V ∧ V ≤ (lowFactor M F * (C+1) * K) * linearCost L P k * r₀ * a +
      lowFactor M F * D * U * Γ * aI := by
  have hfac := lowFactor_nonneg M F
  have hP := zero_lt_one.trans_le hp
  have hcost := linearCost_one hL hp k
  have hcost₀ := zero_le_one.trans hcost
  have hω : 0 < Γ * amplitude r₀ h (-S) :=
    mul_pos (zero_lt_one.trans_le hΓ) (mul_pos hr (Real.exp_pos _))
  have hw t := hω.trans_le (energyWeight_ge hr.le (Γ * amplitude r₀ h (-S)) h S t)
  refine vSup_bounds (neg_nonpos.mpr (sq_nonneg _)) (fun t _ => hw t) ?_
  intro t ht
  have hv := low_factor_le M hf hF hp hk
    (movingRadius_bounds hf hP hQ hS (hs.trans he.1) ht).2
  have hx := two_window_weight he ht.2 hΓ hD₀ hD hcost hC hU haI hn hr hnI hI hJ
  refine (mul_le_mul hv hx (norm_nonneg _) hfac).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hw t).le
  calc
    _ ≤ lowFactor M F * ((C+1) * linearCost L P k * (K * r₀ * a) + D * U * Γ * aI) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hnJ (by positivity)) le_rfl) hfac
    _ = _ := by ring

/-- The periodic first strip uses only the frozen bound and r₀². -/
theorem ev_lv_first_low (M : ℕ) (hk : k ∈ Icc 0 (7/2)) (hf : 0 < f) (hF : f ≤ F)
    (hp : 1 ≤ P) (hT : 0 < T) (hr : 0 < r₀)
    (hX : ∀ s ∈ Icc (-T) 0, ‖X s‖ ≤ C * linearCost L P k * r₀^2 * a) :
    let V := vSup (-T) (firstRadius f P T) (fun _ => r₀) M k X
    0 ≤ V ∧ V ≤ (lowFactor M F * C) * linearCost L P k * r₀ * a := by
  refine vSup_bounds (neg_nonpos.mpr hT.le) (fun _ _ => hr) ?_
  intro s hs
  have hv := low_factor_le M hf hF hp hk
    (firstRadius_bounds hf (zero_lt_one.trans_le hp) hT hs).2
  exact (mul_le_mul hv (hX s hs) (norm_nonneg _) (lowFactor_nonneg M F)).trans_eq (by ring)

/-- Removing the positive horizontal weight in the source bound. -/
theorem norm_le_low_source {B : ℝ} {x : E} {M : ℕ} (hR : 0 ≤ R) (hk : 0 ≤ k)
    (h : Real.exp (R * k) * (1 + |k|)^M * (Real.sqrt 2 * ‖x‖) ≤ B) : ‖x‖ ≤ B := by
  have h₀ := Real.one_le_exp_iff.mpr (mul_nonneg hR hk)
  have h₁ := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg k) : 1 ≤ 1 + |k|) (n := M)
  have h₂ : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  refine le_trans (le_mul_of_one_le_left (norm_nonneg _) h₂) ?_
  exact (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h₀ h₁)).trans h

variable [NormedSpace ℝ E]

/-- On the early interval the L¹ generator factor costs at most 7 Λ. -/
theorem low_source_early {lam Λ ω : ℝ} {x : E} {M : ℕ}
    (hR : 0 ≤ R) (hk : k ∈ Icc 0 (7/2)) (hl : lam ∈ Icc 0 Λ)
    (h : Real.exp (R * k) * (1 + |k|)^M * (Real.sqrt 2 * ‖x‖) ≤ 2 * ω * aI) :
    ‖(lam * k) • x‖ ≤ (7*Λ) * ω * aI := by
  have hΛ := hl.1.trans hl.2
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hl.1 hk.1)]
  exact (mul_le_mul (mul_le_mul hl.2 hk.2 hk.1 hΛ) (norm_le_low_source hR hk.1 h)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The factor 1/κ_f in the starred norm cancels with the horizontal
derivative. This remains uniform as positive k tends to zero. -/
theorem low_source_late {lam r : ℝ} {x : E} {M : ℕ}
    (hR : 0 ≤ R) (hk : k ∈ Ioc 0 (7/2)) (hl : lam ∈ Icc 0 (2*f))
    (hf : 0 < f) (hF : f ≤ F)
    (h : Real.exp (R * k) * (1 + |k|)^M * (Real.sqrt 2 * ‖x‖) ≤ r₀ * r * a) :
    (2 + (f*k)⁻¹) * ‖(lam * k) • x‖ ≤ ((14*F+2) * r₀ * a) * r := by
  have hF₀ := hf.trans_le hF
  have hk₀ := hk.1
  have hb : (2 + (f*k)⁻¹) * (lam*k) ≤ 14*F+2 := by
    calc
      _ ≤ (2 + (f*k)⁻¹) * (2*f*k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl.2 hk₀.le) (by positivity)
      _ = 4*(f*k) + 2 := by field_simp; ring
      _ ≤ _ := by linarith only [mul_le_mul hF hk.2 hk₀.le hF₀.le]
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hl.1 hk₀.le),← mul_assoc]
  exact (mul_le_mul hb (norm_le_low_source hR hk₀.le h) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

end GsqgSingular.Propagator
