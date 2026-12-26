/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileLine
public import GsqgSingular.MovingProfileHarmonic
public import GsqgSingular.MovingProfileTaylor

@[expose] public section

/-!
# Recovering the local gradient from a moving graph

The local remainder bounds on the graph imply bounds for the actual
Jacobian, with a uniform constant along the full central line.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open PV MovingFrame Stretch EarlyKernel OldField
open GraphLevel (signedDensity Admissible scalarPath Event)
open FirstProfile (harmonic)

variable {α d k A B e r t X η E f μ : ℝ} {φ lam : ℝ → ℝ} {W : Field}
  {u : ℝ → ℂ} {Z : Event → ℝ} {I : Set ℝ}

theorem line_estimate (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d A B E X : ℝ} {f g : Field},
      small ≤ d → Uniform A f → Uniform B g → Core f → Core g → 0 ≤ E →
      (∀ z : Point, |X-z.1| ≤ d → |f z - g z| ≤ E) →
      ‖jac α d f (X,0) - jac α d g (X,0)‖ ≤ C*E := by
  obtain ⟨C,hC,h⟩ := local_estimates ha hu
  refine ⟨C,hC,fun {d A B E X f g} hd hf hg hc hk hE he =>
    (h hd hf hg hc hk (x := (X,0)) (by norm_num) hE).2 ?_⟩
  intro y hy
  exact (he y ((norm_fst_le _).trans hy)).trans
    (le_mul_of_one_le_right hE (le_add_of_nonneg_right (radius_nonneg _)))

theorem line_expansion (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d A B E X k r e : ℝ} {W g : Field} {φ : ℝ → ℝ},
      small ≤ d → Uniform A W → Core W → Band.Bump e φ → e ≤ 1/10 →
      Harmonic B k g → Core g → 0 ≤ E →
      (∀ z : Point, |X-z.1| ≤ d → |W z - (strip φ + r • g) z| ≤ E) →
      ‖jac α d W (X,0) - (center α d (strip φ) +
        r • (Real.cos (k*X) • center α d g))‖ ≤ C*E := by
  obtain ⟨C,hC,h⟩ := line_estimate ha hu
  refine ⟨C,hC,?_⟩
  intro d A B E X k r e W g φ hd hf hc hp he hg hk hE hdiff
  have hd' := small_pos.trans_le hd
  have hb := strip_shear hp he
  have hz := strip_core hp he
  have hx : |((X,0):Point).2| ≤ 13/20 := by norm_num
  have h₁ := h hd hf (hb.toUniform.add (hg.smul r)) hc (hz.add (hk.smul r)) hE hdiff
  rw [jac_add ha hu hd' hb.toUniform (hg.smul r) hz (hk.smul r) hx,
    shear_line ha hu hd' hb hz,jac_smul ha hu hd' hg.toUniform hk hx,
    harmonic_line ha hu hd' hg hk] at h₁
  exact h₁

theorem line_channel (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d A B E X k r e : ℝ} {W g : Field} {φ : ℝ → ℝ},
      small ≤ d → Uniform A W → Core W → Band.Bump e φ → e ≤ 1/10 →
      Harmonic B k g → Core g → 0 ≤ E →
      (∀ z : Point, |X-z.1| ≤ d → |W z - (strip φ + r • g) z| ≤ E) →
      |(entries (jac α d W (X,0))).c - r*(Real.cos (k*X)*(entries (center α d g)).c)| ≤
        C*E := by
  obtain ⟨C,hC,h⟩ := line_expansion ha hu
  refine ⟨C,hC,?_⟩
  intro d A B E X k r e W g φ hd hf hc hp he hg hk hE hdiff
  have hh := (EarlyStretch.box_of_norm (h hd hf hc hp he hg hk hE hdiff)).c
  rw [shear_center ha hu (small_pos.trans_le hd) (strip_shear hp he) (strip_core hp he)] at hh
  simpa only [entries,mat_sub_apply,mat_add_apply,mat_smul_apply,EarlyStretch.base_apply,
    Prod.snd_sub,Prod.snd_add,Prod.smul_snd,smul_eq_mul,zero_add] using hh

/-- The lower-left entry at an arbitrary horizontal position. A
uniform vertical derivative bound on the displacement suffices. -/
theorem graph_channel (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d A B E X f μ r t η e : ℝ} {W : Field}
      {φ lam : ℝ → ℝ} {u : ℝ → ℂ} {Z : Event → ℝ} {I : Set ℝ},
      small ≤ d → Uniform A W → Core W → Band.Bump e φ →
      Admissible e I (signedDensity φ) Z → t ∈ I →
      Band.SmoothWave e φ (α-1) f μ u → 0 ≤ η → 0 ≤ E →
      (∀ y, |signedDensity φ y| ≤ B) →
      (∀ y z, |signedDensity φ y - signedDensity φ z| ≤ B * |y-z|) →
      (∀ z : Point, |X-z.1| ≤ d → W z = scalarPath (signedDensity φ) lam Z t z) →
      (∀ Y, |X-Y| ≤ d → size e lam Z t Y η ∧ slope e I lam Z t Y η ∧
        firstError e lam Z u t Y r E) →
      |(entries (jac α d W (X,0))).c - r*(Real.cos (lam t*X) *
        compactWave α d (lam t) (signedDensity φ) u)| ≤ C*(6*B*η^2+B*E) := by
  obtain ⟨C,hC,h⟩ := line_channel ha hu
  refine ⟨C,hC,?_⟩
  intro d A B E X f μ r t η e W φ lam u Z I hd hf hc hp H ht hu' hη hE hb hl heq hz
  have hB := (abs_nonneg _).trans (hb 0)
  refine h hd hf hc hp H.narrow (harmonic_moving H hu' hb (lam t)) (harmonic_core H _ _)
    (by positivity : 0 ≤ 6*B*η^2+B*E) ?_
  intro z hZ
  obtain ⟨h₁,h₂,h₃⟩ := hz z.1 hZ
  rw [heq z hZ]
  exact scalar_mode hp H ht hb hl hη hE h₁ h₂ h₃

theorem matrix_comparison (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d A E R e : ℝ} {W : Field} {φ : ℝ → ℝ},
      small ≤ d → Uniform A W → Core W → Band.Scales (α-1) R e → Band.Bump e φ →
      0 ≤ E → (∀ z : Point, |z.1| ≤ d → |W z - strip φ z| ≤ E) →
      ‖center α d W - EarlyStretch.base (Band.beta (Band.density φ) (α-1))‖ ≤
        C*(E+d^(-(1+α))) := by
  obtain ⟨C,hC,h⟩ := line_estimate ha hu
  obtain ⟨D,hD,h'⟩ := center_asymptotic ha hu
  refine ⟨C+D,by positivity,?_⟩
  intro d A E R e W φ hd hw hc s hp hE he
  have hd' := small_pos.trans_le hd
  have hb := strip_shear hp s.thin
  have hz := strip_core hp s.thin
  have h₁ : ‖center α d W - center α d (strip φ)‖ ≤ C*E :=
    h (X := 0) hd hw hb.toUniform hc hz hE (fun z hy => he z (by simpa using hy))
  have h₂ := h' hd' hb.toUniform (strip_thin hp s.thin) hz
  rw [mul_one,show (-1:ℝ)-α = -(1+α) by ring] at h₂
  have heq : fderiv ℝ (safe α (strip φ)) 0 = EarlyStretch.base
      (Band.beta (Band.density φ) (α-1)) := by
    rw [← base_slope ha hu s hp]
    exact hb.jacobian ha 0
  rw [heq] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (center α d (strip φ)) _).trans
    ((add_le_add h₁ h₂).trans (by linarith only [mul_nonneg hD.le hE,
      show 0 ≤ C*d^(-(1+α)) from by positivity]))

end GsqgSingular.MovingProfile
end
