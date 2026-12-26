/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowData
public import GsqgSingular.OldFlowObservation
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Testing the moving chart in physical time

The frequency in the harmonic is chosen for each late time. Only its
appearance in the coefficient, never its product with the horizontal
coordinate, is replaced by the terminal frequency.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame Stretch
open OldField (Tested Uniform Harmonic β₀ β₁)
open FirstProfile (harmonic)
open GraphLevel (signedDensity)
set_option maxRecDepth 4096

variable {α e κ μ K K₀ l q a S T d f N Y J t E r : ℝ}
    {φ : ℝ → ℝ} {u : ℝ → ℂ} {W : Path} {s ν : ℝ → ℝ}
    {M D : ℝ → Mat} {F : Frame T M} {G : Frame T D}

theorem chart_taylor (hl : 2 ≤ l) (hr : 0 ≤ r) (hr' : r ≤ (l⁻¹)^78)
    (he : E ≤ (l⁻¹)^40*r+(q⁻¹)^510) :
    E+r^2 ≤ (l⁻¹)^30*r+(q⁻¹)^510 := by
  have hl' : 0 < l := by linarith only [hl]
  have hi := (inv_pos.mpr hl').le
  have hu := inv_le_one_of_one_le₀ (show 1 ≤ l by linarith only [hl])
  have hv : 2*l⁻¹ ≤ 1 := by rw [← div_eq_mul_inv,div_le_one hl']; exact hl
  have hm : (l⁻¹)^40 ≤ (l⁻¹)^31 := pow_le_pow_of_le_one hi hu (by decide)
  have hw := hr'.trans (pow_le_pow_of_le_one hi hu (by decide : 31 ≤ 78))
  have hx := mul_le_mul_of_nonneg_right hv (pow_nonneg hi 30)
  rw [pow_succ'] at hm hw
  linarith only [he,mul_le_mul_of_nonneg_right hm hr,mul_le_mul_of_nonneg_right hw hr,
    mul_le_mul_of_nonneg_right hx hr]

theorem chart_ratio {A : ℝ} (hl : 1 ≤ l) (hA : 0 ≤ A)
    (hs : 16*A ≤ l) (hr : r ≤ (l⁻¹)^78) : r*(8*A) ≤ 1/2 := by
  have hl' := zero_lt_one.trans_le hl
  have hi := (inv_pos.mpr hl').le
  have hm := pow_le_of_le_one hi (inv_le_one_of_one_le₀ hl) (by decide : (78:ℕ) ≠ 0)
  have hw := mul_le_mul_of_nonneg_right (hr.trans hm) (show 0 ≤ 8*A by positivity)
  exact hw.trans ((inv_mul_le_iff₀ hl').mpr (by linarith only [hs]))

variable {A w p : ℝ} {U V : Velocity}

theorem Defect.flat_change {E' : ℝ} {b g Y : Field} {P : Point → Point} {x : Point}
    (h : Defect α r 0 E E' b g P x) : Defect α r 0 E E' b Y P x := by
  simpa only [Defect,zero_smul,add_zero] using h

def movingCost (N K₀ : ℝ) := 2+N+N*K₀

theorem movingCost.base (hN : 0 ≤ N) (hK₀ : 0 ≤ K₀) : 2+N ≤ movingCost N K₀ :=
  le_add_of_nonneg_right (mul_nonneg hN hK₀)

theorem movingCost.nonneg (hN : 0 ≤ N) (hK₀ : 0 ≤ K₀) : 0 ≤ movingCost N K₀ :=
  (add_nonneg zero_le_two hN).trans (base hN hK₀)

theorem WaveDefect.mono {N' : ℝ} {b g : Field} {P : Point → Point} {x : Point}
    (h : WaveDefect α l μ r N b g P x) (hμ : 0 ≤ μ) (hr : 0 ≤ r)
    (hl : 0 < l) (hn : N ≤ N') : WaveDefect α l μ r N' b g P x := by
  unfold WaveDefect at *
  exact h.mono
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity)) hμ)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity)) hμ)

theorem Chart.approximation {R : ℝ}
    (h : Chart e φ u κ K₀ l q a S d f s W)
    (hF : FrameBounds F G a l q J f K s ν) (hr : Range K l q p T)
    (hs : S ≤ T) (hν : ∀ t ∈ Icc 0 T, 0 ≤ ν t)
    (hN : 0 ≤ N) (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A) (hA' : 16*A ≤ l)
    (hR : 1 ≤ R)
    (hentry : ∀ t ∈ Icc 0 S, ∀ {ξ r E : ℝ}, 0 ≤ r → r ≤ 1 → r*(8*A) ≤ 1/2 →
      0 ≤ E → Tested e φ u ξ r E (W t) d →
      let Y₁ := harmonic ξ (signedDensity φ) u
      let Y₀ := harmonic κ (signedDensity φ) u
      let H := mismatch q (ν t) N (E+r^2)
      Harmonic Y ξ Y₁ ∧ |β₁ α Y₁ - β₁ α Y₀| ≤ N*|ξ-κ| ∧
      ∀ Z : Velocity, Z = U ∨ Z = V → ∀ x : Point, ‖x‖ ≤ R → |x.2| ≤ 1/4 →
        Defect α (ν t) r H H (OldField.strip φ) Y₁ (F.residual w Z t) x) :
    ∃ ξ : ℝ → ℝ, let g := fun t => harmonic (ξ t) (signedDensity φ) u
      (∀ t ∈ Icc a S, Harmonic Y (ξ t) (g t)) ∧
      (∀ t ∈ Icc a S, |β₁ α (g t)-β₁ α (harmonic κ (signedDensity φ) u)| ≤
        movingCost N K₀ * (l⁻¹)^30) ∧
      ∀ Z : Velocity, Z = U ∨ Z = V →
        Approximation F Z w α a S l q R f (movingCost N K₀) s ν (OldField.strip φ) g := by
  have hl : 4 ≤ l := by linarith only [hr.large]
  have hl' : 1 ≤ l := by linarith only [hl]
  have hi := hF.clock.pos
  have hu := hF.clock.small
  have hsmall : (l⁻¹)^30 ≤ 1/4 :=
    (pow_le_of_le_one hi.le hu (by decide : (30:ℕ) ≠ 0)).trans
      ((inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le hl')).mpr (by linarith only [hl]))
  have norm_bound (x : Point) (hx : |x.1| ≤ R) (hy : |x.2| ≤ 1/4) : ‖x‖ ≤ R := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le hx (by linarith only [hy,hR])
  let r := fun t => wave l⁻¹ f (s t)
  have hselect (t : ℝ) (ht : t ∈ Icc a S) : ∃ ξ E, 0 ≤ E ∧
      E ≤ (l⁻¹)^40*r t+(q⁻¹)^510 ∧ |ξ-κ| ≤ K₀*(l⁻¹)^30 ∧
      Tested e φ u ξ (r t) E (W t) d := h.2.2 t ht
  choose! ξ E hE hE' hξ htest using hselect
  have hw (t : ℝ) (ht : t ∈ Icc a S) : 0 ≤ r t ∧ r t ≤ (l⁻¹)^78 :=
    hF.clock.wave_upper (Icc_subset_Icc_right hs ht)
  have late (t : ℝ) (ht : t ∈ Icc a S) := hentry t (Icc_subset_Icc_left hF.entry.1 ht)
    (hw t ht).1 ((hw t ht).2.trans (pow_le_one₀ hi.le hu))
    (chart_ratio hl' hA hA' (hw t ht).2) (hE t ht) (htest t ht)
  refine ⟨ξ,?_⟩
  intro g
  refine ⟨fun t ht => (late t ht).1,?_,?_⟩
  · intro t ht
    refine (late t ht).2.1.trans ((mul_le_mul_of_nonneg_left (hξ _ ht) hN).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg zero_le_two hN))
      (pow_nonneg hi.le _)
  intro Z hZ
  constructor
  · intro t ht x hx hy
    have ht₀ : t ∈ Icc 0 S := ⟨ht.1.le,ht.2.le.trans (min_le_right _ _)⟩
    obtain ⟨ε,he,htest₀⟩ := h.2.1 _ ht
    have hh := (hentry t ht₀ le_rfl zero_le_one (by norm_num) he.1 htest₀).2.2
      Z hZ x (norm_bound x hx hy) hy
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at hh
    have hle : mismatch q (ν t) N ε ≤ mismatch q (ν t) (movingCost N K₀) ε :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_left zero_le_two).trans (movingCost.base hN hK₀))
          (hν _ (Icc_subset_Icc_right hs ht₀))) he.1)
    exact ⟨ε,_,he.1,he.2,(hh.mono le_rfl hle).flat_change⟩
  · intro t ht x hx hy
    have hv := hy.trans hsmall
    have ht' := Icc_subset_Icc_right hs ht
    have hdef := (late t ht).2.2 Z hZ x (norm_bound x hx hv) hv
    have hh := hF.late_of_defect hdef hr ht' hN
      (chart_taylor (by linarith only [hl]) (hw _ ht).1 (hw _ ht).2 (hE' t ht))
    exact hh.mono (hF.speed t ht').le (hw _ ht).1 (zero_lt_one.trans_le hl')
      (movingCost.base hN hK₀)

end GsqgSingular.OldFlow
end
