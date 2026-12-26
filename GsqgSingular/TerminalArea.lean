/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TerminalKernel

@[expose] public section

/-!
# A scale-local area deficit forces a large velocity derivative

The area and the radius refer to Lebesgue measure and Euclidean distance
on the lift. Nonnegative sums of profiles with a common maximum inherit
a deficit from any one profile. Subtracting a spatial constant is allowed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology ENNReal

namespace GsqgSingular.Terminal

variable {α a δ c R : ℝ} {f : Field} {u : Point → Point} {A : Set Point}

/-- A height drop a/2 on area at least cδ² inside the disk of radius Rδ. -/
def AreaDrop (f : Field) (a δ c R : ℝ) : Prop :=
  (∀ x, f x ≤ f 0) ∧ ∃ A : Set Point, MeasurableSet A ∧ c * δ^2 ≤ volume.real A ∧
    ∀ x ∈ A, PV.radius x ≤ R * δ ∧ a / 2 ≤ f 0 - f x

def areaConstant (α c R : ℝ) : ℝ := c * R ^ (-2 - α) / (2 * PV.normal α)

theorem areaConstant_pos (ha : 1 < α) (hb : α < 2) (hc : 0 < c) (hR : 0 < R) :
    0 < areaConstant α c R :=
  div_pos (mul_pos hc (Real.rpow_pos_of_pos hR _)) (mul_pos (by norm_num) (PV.normal_pos ha hb))

theorem radius_pos {x : Point} (hx : x ≠ 0) : 0 < PV.radius x := by
  apply Real.sqrt_pos_of_pos
  unfold PV.sqLen
  by_contra! h
  exact hx (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x.2]))
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x.1])))

theorem area_factor (ha : 1 < α) (hb : α < 2) (hR : 0 < R) (hδ : 0 < δ) (c a : ℝ) :
    PV.normal α * (areaConstant α c R * (a * δ ^ (-α))) =
      c * δ^2 * ((R * δ) ^ (-2 - α) * (a / 2)) := by
  have hpow : δ ^ 2 * δ ^ (-2 - α) = δ ^ (-α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hδ]
    congr 1
    ring
  rw [areaConstant, Real.mul_rpow hR.le hδ.le, ← hpow]
  have h := (PV.normal_pos ha hb).ne'
  field_simp

theorem area_lower (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    (hc : 0 < c) (hR : 0 < R) (hδ : 0 < δ) (ha' : 0 < a)
    (hm : ∀ x, f x ≤ f 0) (hA : MeasurableSet A) (harea : c * δ^2 ≤ volume.real A)
    (hradius : ∀ x ∈ A, PV.radius x ≤ R * δ) (hdrop : ∀ x ∈ A, a / 2 ≤ f 0 - f x) :
    areaConstant α c R * (a * δ ^ (-α)) ≤ Z α f := by
  have hi := deficit_integrable ha hb hf hm
  have hfin : volume A ≠ ⊤ := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_top] at harea
    exact (show 0 < c * δ^2 from by positivity).not_ge harea
  let D := (R * δ) ^ (-2 - α) * (a / 2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hlocal (x : Point) (hx : x ∈ A) : D ≤ deficit α f x := by
    have hx' : x ≠ 0 := by
      intro h
      have h' := hdrop x hx
      rw [h, sub_self] at h'
      linarith
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (radius_pos hx') (hradius _ hx) (by linarith))
      (hdrop _ hx) (by positivity) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  apply le_of_mul_le_mul_left _ (PV.normal_pos ha hb)
  rw [area_factor ha hb hR hδ, ← deficit_integral ha hb hf hm]
  calc
    _ ≤ volume.real A * D := mul_le_mul_of_nonneg_right harea hD
    _ = ∫ _x in A, D := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in A, deficit α f x :=
      setIntegral_mono_on (integrableOn_const hfin) hi.integrableOn hA hlocal
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall (deficit_nonneg α hm))

theorem AreaDrop.le_Z (hd : AreaDrop f a δ c R)
    (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    (hc : 0 < c) (hR : 0 < R) (hδ : 0 < δ) (ha' : 0 < a) :
    areaConstant α c R * (a * δ ^ (-α)) ≤ Z α f := by
  obtain ⟨hm, A, hA, harea, h⟩ := hd
  exact area_lower ha hb hf hc hR hδ ha' hm hA harea
    (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)

theorem AreaDrop.le_wiener (hd : AreaDrop f a δ c R)
    (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    (hc : 0 < c) (hR : 0 < R) (hδ : 0 < δ) (ha' : 0 < a) :
    areaConstant α c R * (a * δ ^ (-α)) ≤ (wiener α f).toReal :=
  (hd.le_Z ha hb hf hc hR hδ ha').trans ((le_abs_self _).trans (abs_Z_le ha hb.le hf))

theorem abs_Z_le_fderiv (ha : 1 < α) (hb : α ≤ 2) (hf : SmoothPeriodic f)
    (hu : Continuous u) (hl : VelocityLaw α f u) :
    |Z α f| ≤ 2 * ‖fderiv ℝ u 0‖ := by
  rw [Z_eq_rotation ha hb hf hu hl, two_mul]
  let L := fderiv ℝ u 0
  have h₁ : |(L (0,1)).1| ≤ ‖L‖ := by
    have h := L.le_opNorm (0,1)
    have h' : ‖((0,1) : Point)‖ = 1 := by simp [Prod.norm_def]
    rw [h', mul_one, Prod.norm_def, Real.norm_eq_abs] at h
    exact (le_max_left _ _).trans h
  have h₂ : |(L (1,0)).2| ≤ ‖L‖ := by
    have h := L.le_opNorm (1,0)
    have h' : ‖((1,0) : Point)‖ = 1 := by simp [Prod.norm_def]
    rw [h', mul_one, Prod.norm_def] at h
    rw [← Real.norm_eq_abs]
    exact (le_max_right _ _).trans h
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

theorem AreaDrop.le_fderiv (hd : AreaDrop f a δ c R)
    (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    (hu : Continuous u) (hl : VelocityLaw α f u)
    (hc : 0 < c) (hR : 0 < R) (hδ : 0 < δ) (ha' : 0 < a) :
    areaConstant α c R * (a * δ ^ (-α)) ≤ 2 * ‖fderiv ℝ u 0‖ :=
  (hd.le_Z ha hb hf hc hR hδ ha').trans
    ((le_abs_self _).trans (abs_Z_le_fderiv ha hb.le hf hu hl))

section Sum

variable {ι : Type*} {q : ι → Field} {b : ι → ℝ} {m : ℝ}

theorem common_max (hs : ∀ x, HasSum (fun i => b i * q i x) (f x + m))
    (hb : ∀ i, 0 ≤ b i) (hq : ∀ i x, q i x ≤ q i 0) (x : Point) :
    f x ≤ f 0 :=
  le_of_add_le_add_right (hasSum_le
    (fun i => mul_le_mul_of_nonneg_left (hq i x) (hb i)) (hs x) (hs 0))

theorem common_deficit (hs : ∀ x, HasSum (fun i => b i * q i x) (f x + m))
    (hb : ∀ i, 0 ≤ b i) (hq : ∀ i x, q i x ≤ q i 0) (j : ι) (x : Point) :
    b j * (q j 0 - q j x) ≤ f 0 - f x := by
  have h := (hs 0).sub (hs x)
  have hle := h.summable.le_tsum j (fun i _ =>
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hq i x) (hb i)))
  rw [h.tsum_eq] at hle
  rw [mul_sub]
  simpa only [add_sub_add_right_eq_sub] using hle

theorem areaDrop_of_sum (hs : ∀ x, HasSum (fun i => b i * q i x) (f x + m))
    (hb : ∀ i, 0 ≤ b i) (hq : ∀ i x, q i x ≤ q i 0) (j : ι)
    (hA : MeasurableSet A) (harea : c * δ^2 ≤ volume.real A)
    (hradius : ∀ x ∈ A, PV.radius x ≤ R * δ)
    (hdrop : ∀ x ∈ A, 1 / 2 ≤ q j 0 - q j x) : AreaDrop f (b j) δ c R := by
  refine ⟨common_max hs hb hq, A, hA, harea, fun x hx => ⟨hradius x hx, ?_⟩⟩
  exact (show b j / 2 ≤ b j * (q j 0 - q j x) by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (hdrop x hx) (hb j)).trans
    (common_deficit hs hb hq j x)

theorem common_sum_lower (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (hc : 0 < c) (hR : 0 < R) (hδ : 0 < δ)
    (hs : ∀ x, HasSum (fun i => b i * q i x) (f x + m))
    (hb : ∀ i, 0 ≤ b i) (hq : ∀ i x, q i x ≤ q i 0) (j : ι) (hj : 0 < b j)
    (hA : MeasurableSet A) (harea : c * δ^2 ≤ volume.real A)
    (hradius : ∀ x ∈ A, PV.radius x ≤ R * δ)
    (hdrop : ∀ x ∈ A, 1 / 2 ≤ q j 0 - q j x) :
    areaConstant α c R * (b j * δ ^ (-α)) ≤ Z α f :=
  (areaDrop_of_sum hs hb hq j hA harea hradius hdrop).le_Z ha hu hf hc hR hδ hj

end Sum
end GsqgSingular.Terminal
