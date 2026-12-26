/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowApplication
public import GsqgSingular.OldFieldDefect
public import GsqgSingular.CausalObserved

@[expose] public section

/-!
# Plane expansion and central phase of the measured velocity

The estimates are for the physical residual in the preceding frame.
The signed phase at zero is forced by the cosine, while the derivative
at an arbitrary point needs only the absolute bound of that cosine.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Stretch
open OldField (Uniform Control Harmonic Solenoidal scaled safe shearField β₀ β₁)
set_option maxRecDepth 4096

variable {α K A B C N μ r l f t a S T w ξ β η x₀ q E J : ℝ}
    {x z : Point} {b g : Field} {V : Point → Point} {U : Velocity}
    {M D : ℝ → Mat} {F : Frame T M} {G : Frame T D} {s ν : ℝ → ℝ}

def Defect (α μ r E J : ℝ) (b g : Field) (V : Point → Point) (z : Point) : Prop :=
  ‖V z - μ • (safe α b z + r • safe α g z)‖ ≤ E ∧
  ‖fderiv ℝ V z - μ • (fderiv ℝ (safe α b) z + r • fderiv ℝ (safe α g) z)‖ ≤ J

theorem Defect.mono (h : Defect α μ r E J b g V z) {E' J' : ℝ}
    (he : E ≤ E') (hj : J ≤ J') : Defect α μ r E' J' b g V z :=
  ⟨h.1.trans he,h.2.trans hj⟩

def WaveDefect (α l μ r N : ℝ) (b g : Field) (V : Point → Point) (z : Point) : Prop :=
  Defect α μ r (μ*(N*(r+(l⁻¹)^400))) (μ*(N*((l⁻¹)^30*r+(l⁻¹)^400))) b g V z

theorem Defect.early (h : Defect α μ 0 E J b g (F.residual w U t) (F.B w t x))
    (hb : OldField.Shear A b) (ha : 1 < α) (hc : Control α C)
    (hu : Solenoidal (U t)) (hq : 0 ≤ q) (hμ : |μ| ≤ 4*q^3)
    (hk : 4*C*A ≤ K) (he : J ≤ K*(q⁻¹)^500) :
    EarlyDerivative F U w t K q x := by
  have hj := h.2
  rw [zero_smul,add_zero] at hj
  obtain ⟨γ,hγ,hd⟩ := OldField.leading_shear hb ha hc (hj.trans he)
  refine ⟨hu.smooth.differentiable (by simp) _,γ,hγ.trans ?_,hd⟩
  have hC := hc.pos
  have hA := hb.nonneg
  exact (mul_le_mul_of_nonneg_right hμ (mul_nonneg hC.le hA)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hk (pow_nonneg hq 3)])

theorem WaveDefect.estimate
    (h : WaveDefect α l μ r N b g V z)
    (hb : OldField.Shear A b) (hg : Harmonic B ξ g)
    (ha : 1 < α) (hc : Control α C) (hμ : 0 < μ)
    (hr : 0 ≤ r) (hr' : r ≤ (l⁻¹)^30)
    (hl : 1 ≤ l) (hy : |z.2| ≤ (l⁻¹)^30) (hN : 0 ≤ N)
    (hβ : |β₁ α g - β| ≤ N*(l⁻¹)^30) (hk : 2*N + C*(A+B) ≤ K) :
    ‖V z - μ • (shearField α b z.2,0)‖ ≤ K*(r+(l⁻¹)^400)*μ ∧
    Expansion (entries (μ⁻¹ • fderiv ℝ V z)) K (β₀ α b) β 1 r ((l⁻¹)^30)
      ((l⁻¹)^100) (Real.cos (ξ*z.1)) := by
  have hp := inv_nonneg.mpr (zero_le_one.trans hl)
  have hi := inv_le_one_of_one_le₀ hl
  have hs := pow_le_pow_of_le_one hp hi (by decide : 30 ≤ 400)
  unfold WaveDefect Defect at h

  have he : (l⁻¹)^400 = ((l⁻¹)^100)^4 := (pow_mul _ 100 4)
  rw [he] at h hs ⊢
  exact OldField.late_estimate hb hg ha hc hμ hr hr' (pow_le_one₀ hp hi) hs hy hN hβ h.1 h.2 hk

theorem WaveDefect.matrix
    (h : WaveDefect α l (ν t) (wave l⁻¹ f (s t)) N b g V z)
    (hb : OldField.Shear A b) (hg : Harmonic B ξ g)
    (ha : 1 < α) (hc : Control α C)
    (hclock : LateClock a T l⁻¹ f K s ν) (ht : t ∈ Icc a T) (hν : 0 < ν t)
    (hl : 1 ≤ l) (hy : |z.2| ≤ (l⁻¹)^30) (hN : 0 ≤ N)
    (hβ : |β₁ α g - β| ≤ N*(l⁻¹)^30) (hk : 2*N + C*(A+B) ≤ K/2) :
    WaveMatrix K (β₀ α b) β l f (s t) (Real.cos (ξ*z.1)) ((ν t)⁻¹ • fderiv ℝ V z) := by
  obtain ⟨hr,hs⟩ := hclock.wave_upper ht
  exact (h.estimate hb hg ha hc hν hr
    (hs.trans (pow_le_pow_of_le_one hclock.pos.le hclock.small (by decide : 30 ≤ 78)))
    hl hy hN hβ hk).2

theorem WaveDefect.late
    (h : WaveDefect α l (ν t) (wave l⁻¹ f (s t)) N b g (F.residual w U t) (F.B w t x))
    (hb : OldField.Shear A b) (hg : Harmonic B ξ g)
    (ha : 1 < α) (hc : Control α C) (hu : Solenoidal (U t))
    (hclock : LateClock a T l⁻¹ f K s ν) (ht : t ∈ Icc a T) (hν : 0 < ν t)
    (hl : 1 ≤ l) (hy : |(F.B w t x).2| ≤ (l⁻¹)^30) (hN : 0 ≤ N)
    (hβ : |β₁ α g - β| ≤ N*(l⁻¹)^30) (hk : 2*N + C*(A+B) ≤ K/2) :
    LateDerivative F U w t K (β₀ α b) β l f s ν x :=
  ⟨hu.smooth.differentiable (by simp) _,_,abs_cos_le_one _,
    h.matrix hb hg ha hc hclock ht hν hl hy hN hβ hk⟩

theorem WaveDefect.central
    (h : WaveDefect α l (ν t) (wave l⁻¹ f (s t)) N b g (F.residual w U t) 0)
    (hb : OldField.Shear A b) (hg : Harmonic B ξ g)
    (ha : 1 < α) (hc : Control α C) (hu : Solenoidal (U t))
    (hclock : LateClock a T l⁻¹ f K s ν) (ht : t ∈ Icc a T)
    (h₀ : 0 ≤ a) (hw : 0 < w) (hν : 0 < ν t)
    (hl : 1 ≤ l) (hN : 0 ≤ N)
    (hβ : |β₁ α g - β| ≤ N*(l⁻¹)^30) (hk : 2*N + C*(A+B) ≤ K/2)
    (hD : D t = fderiv ℝ (U t) 0) :
    WaveMatrix K (β₀ α b) β l f (s t) 1 ((ν t)⁻¹ • rotated F t (D t)) := by
  have h₁ : |(0:Point).2| ≤ (l⁻¹)^30 := by
    simp only [Prod.snd_zero,abs_zero]
    exact pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hl)) _
  have hh := h.matrix hb hg ha hc hclock ht hν hl h₁ hN hβ hk
  rw [Prod.fst_zero,mul_zero,Real.cos_zero] at hh
  have hd := residual_derivative F hw (Icc_subset_Icc_left h₀ ht)
    (U := U) (hu.smooth.differentiable (by simp) 0)
  rw [map_zero] at hd
  rw [hD,← hd]
  exact hh

theorem lateVelocity_of_defect (hb : OldField.Shear A b) {Y : Path} (hB : 0 ≤ B)
    (hg : ∀ t ∈ Icc a S, Uniform B (Y t))
    (ha : 1 < α) (hc : Control α C)
    (hclock : LateClock a T l⁻¹ f K s ν) (hs : S ≤ T)
    (hν : ∀ t ∈ Icc a T, 0 < ν t)
    (hN : 0 ≤ N) (hk : N+C*(A+B) ≤ K/8)
    (h : ∀ t ∈ Ioo a S, ∀ z : Point, |z.1| < l^6 → |z.2| < (l⁻¹)^37 →
      WaveDefect α l (ν t) (wave l⁻¹ f (s t)) N b (Y t) (F.residual w U t) z) :
    LateVelocity F U w a S l K f s ν (shearField α b) := by
  have hC := hc.pos
  have hA := hb.nonneg
  refine ⟨fun y _ => (hb.drift ha hc y).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hk,hN,mul_nonneg hC.le hB])
      (abs_nonneg _)),?_⟩
  intro t ht z hx hy
  have ht' := Icc_subset_Icc_right hs (Ioo_subset_Icc_self ht)
  have ht₀ := hν _ ht'
  have hr := (hclock.wave_upper ht').1
  have hv := OldField.leading_drift hb (hg t (Ioo_subset_Icc_self ht)) ha hc (OldField.normalize ht₀ (h t ht z hx hy).1)
  rw [abs_of_nonneg hr] at hv
  have h₁ : N+C*B ≤ K/8 := by linarith only [hk,mul_nonneg hC.le hA]
  have h₂ := pow_nonneg hclock.pos.le 400
  have h₃ := mul_le_mul_of_nonneg_right h₁ (add_nonneg hr h₂)
  rw [mul_comm (K/8*_) (ν t)]

  have hh : (F.residual w U t z - ν t • (shearField α b z.2,(0:ℝ))) =
      ν t • ((ν t)⁻¹ • F.residual w U t z - (shearField α b z.2,(0:ℝ))) := by
    rw [smul_sub,smul_inv_smul₀ ht₀.ne']
  rw [hh,norm_smul,Real.norm_eq_abs,abs_of_pos ht₀]
  exact mul_le_mul_of_nonneg_left
    (hv.trans (by linarith only [h₃,mul_nonneg (mul_nonneg hC.le hB) h₂])) ht₀.le

end GsqgSingular.OldFlow
end
