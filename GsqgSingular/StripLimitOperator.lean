/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitStrain

@[expose] public section

/-!
# Uniform comparison of minus curl and the full velocity derivative

The Euclidean directional estimate keeps the coefficient 1+1/α.
In the product norm used by the velocity space this gives a simple
uniform factor of three, independent of every length scale.
-/

noncomputable section
open Set
namespace GsqgSingular.StripLimit
open Terminal MovingFrame Synthesis

variable {α : ℝ} {f : Field} {u : Point → Point} {e : Point}

private theorem axis_radius (M : Mat) {e : Point} (he : dot e e = 1) :
    PV.sqLen (M e) = chi M e ^ 2 + omega M e ^ 2 := by
  calc
    _ = PV.sqLen (M e) * dot e e := by rw [he,mul_one]
    _ = _ := by simp only [PV.sqLen,chi,omega,dot,J_apply]; ring

theorem disk_radius {M : Mat} {Z R : ℝ} (he : dot e e = 1) (hZ : 0 ≤ Z) (hR : 0 ≤ R)
    (h : chi M e ^ 2 + (omega M e + Z / 2)^2 ≤ R^2) :
    PV.radius (M e) ≤ R + Z/2 := by
  have hb : |omega M e + Z/2| ≤ R := by
    refine le_of_sq_le_sq ?_ hR
    rw [sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
  rw [PV.radius,axis_radius M he]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  linarith only [h,mul_le_mul_of_nonneg_right (abs_le.mp hb).1 hZ]

theorem maximum_direction (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u)
    {x : Point} (hm : ∀ y, f y ≤ f x) (he : dot e e = 1) :
    PV.radius (fderiv ℝ u x e) ≤ (1 + 1/α) * fractional α f x := by
  have ha' := zero_lt_one.trans ha
  have hz : 0 ≤ fractional α f x := by
    rw [← translated_Z ha hu hf x]
    exact Z_nonneg ha hu (translated_smooth hf x) (fun y => by rw [add_zero]; exact hm _)
  refine (disk_radius he hz (by positivity) (strain_disk ha hu hf hc hp hl hm he)).trans_eq ?_
  field_simp
  ring

private theorem radius_upper (x : Point) : PV.radius x ≤ 3/2 * ‖x‖ := by
  have h₁ := norm_fst_le x
  have h₂ := norm_snd_le x
  rw [Real.norm_eq_abs] at h₁ h₂
  rw [PV.radius,PV.sqLen]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h₁' := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₂' := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₁' h₂'
  linarith only [h₁',h₂',sq_nonneg ‖x‖]

theorem norm_of_directions (M : Mat) {Z : ℝ} (hZ : 0 ≤ Z)
    (h : ∀ e : Point, dot e e = 1 → PV.radius (M e) ≤ 2 * Z) :
    ‖M‖ ≤ 3 * Z := by
  refine M.opNorm_le_bound (by positivity) fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  have hr := Terminal.radius_pos hx
  let e := (PV.radius x)⁻¹ • x
  have he : dot e e = 1 := by
    have h₁ : PV.radius e = 1 := by
      rw [show e = (PV.radius x)⁻¹ • x by rfl,PV.Convolution.radius_smul,
        abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
    have h₂ : PV.radius e ^ 2 = PV.sqLen e :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [h₁,one_pow] at h₂
    simpa only [dot,PV.sqLen,sq] using h₂.symm
  have hxe : x = PV.radius x • e := (smul_inv_smul₀ hr.ne' x).symm
  refine (PV.norm_le_radius _).trans ?_
  calc
    _ = PV.radius x * PV.radius (M e) := by
      nth_rw 1 [hxe]
      rw [map_smul,PV.Convolution.radius_smul,abs_of_pos hr]
    _ ≤ (3/2 * ‖x‖) * (2*Z) :=
      mul_le_mul (radius_upper x) (h e he) (PV.radius_nonneg _) (by positivity)
    _ = _ := by ring

theorem uniform_maximum_fderiv (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u)
    {x : Point} (hm : ∀ y, f y ≤ f x) :
    fractional α f x / 2 ≤ ‖fderiv ℝ u x‖ ∧
    ‖fderiv ℝ u x‖ ≤ 3 * fractional α f x := by
  have hz : 0 ≤ fractional α f x := by
    rw [← translated_Z ha hu hf x]
    exact Z_nonneg ha hu (translated_smooth hf x) (fun y => by rw [add_zero]; exact hm _)
  constructor
  · obtain ⟨_,_,h⟩ := maximum_fderiv_at ha hu
    exact (h _ hf _ hc hp hl x hm).1
  refine norm_of_directions _ hz fun e he => (maximum_direction ha hu hf hc hp hl hm he).trans ?_
  exact mul_le_mul_of_nonneg_right (by
    linarith only [(div_le_one (zero_lt_one.trans ha)).mpr ha.le]) hz

end GsqgSingular.StripLimit
