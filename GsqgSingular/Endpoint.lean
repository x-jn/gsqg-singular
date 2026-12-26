/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Local

@[expose] public section

/-! # Removing a constant and identifying the inactive equation -/

noncomputable section
open Set
open scoped ContDiff ENNReal
namespace GsqgSingular
open Synthesis

variable {f : Field} {S : ℝ}

theorem fourier_constant_zero (c : ℝ) : fourier (fun _ => c) 0 = (c : ℂ) := by
  have hf : (fun _ : Point => c) = fun x => c * Constant.wave 0 x := by
    ext x
    simp [Constant.wave, Constant.angle_apply]
  rw [hf, Constant.fourier_scale, Constant.fourier_wave]
  norm_num

def center (f : Field) : Field := fun x => f x - mean f

theorem centered_datum (hf : SmoothPeriodic f) : Datum (center f) := by
  refine ⟨⟨hf.1.sub contDiff_const, fun x k => by simp only [center, hf.2 x k]⟩, ?_⟩
  apply Complex.ofReal_injective
  unfold center
  rw [← FourierUnique.fourier_zero,
    Parseval.fourier_sub hf.1.continuous continuous_const, fourier_constant_zero,
    FourierUnique.fourier_zero, sub_self, Complex.ofReal_zero]

theorem potential_two (hf : SmoothPeriodic f) : potential 2 f = center f := by
  have h := potential_regular (α := 2) le_rfl hf
  have hc := centered_datum hf
  apply FourierUnique.fourier_injective h.1.continuous hc.regular.1.continuous h.2 hc.regular.2
  intro k
  by_cases hk : k = 0
  · subst k
    rw [FourierUnique.fourier_zero, FourierUnique.fourier_zero,
      potential_mean le_rfl hf, hc.mean_zero]
  · unfold center
    rw [potential_law le_rfl hf, Shift.fourier_sub_const hf.1.continuous _ hk]
    norm_num [symbol, hk]

theorem inactive_velocity (hf : SmoothPeriodic f) :
    velocity 2 f = rotatedGradient f := by
  rw [velocity_as_potential le_rfl hf, potential_two hf]
  funext x
  unfold center
  simp only [rotatedGradient, fderiv_sub_const]

theorem inactive_solves (hf : SmoothPeriodic f) (hS : 0 < S) :
    Solves 2 f S (fun _ => f) (fun _ => velocity 2 f) where
  positive := hS
  initial := rfl
  smooth := (hf.1.comp contDiff_snd).contDiffOn
  velocitySmooth := ((velocity_smooth le_rfl hf).comp contDiff_snd).contDiffOn
  periodic := fun _ _ => hf.2
  velocityPeriodic := fun _ _ => velocity_periodic _ _
  law := fun _ _ => velocity_law le_rfl hf
  transport := by
    intro t ht x
    have hz : fderiv ℝ f x (velocity 2 f x) = 0 := by
      rw [inactive_velocity hf, EnergyUnique.gradient_components]
      simp only [rotatedGradient]
      ring
    rw [hz, neg_zero]
    exact hasDerivWithinAt_const _ _ _

theorem inactive (hf : SmoothPeriodic f) :
    lifetime 2 f = ⊤ ∧ Maximal 2 f (fun _ => f) (fun _ => velocity 2 f) := by
  have htop : lifetime 2 f = ⊤ :=
    Constant.lifetime_top fun _ h => ⟨_, _, inactive_solves hf h⟩
  exact ⟨htop, by rw [htop]; exact ENNReal.zero_lt_top,
    fun _ hs _ => inactive_solves hf hs, fun _ _ => by rw [htop]; exact ENNReal.ofReal_lt_top,
    fun _ _ _ h => Stability.unique_closed (by norm_num) le_rfl h (inactive_solves hf h.positive)⟩

theorem no_blowup_two : ¬ AtExponent 2 := by
  rintro ⟨g, T, hg, _, he, _⟩
  exact ENNReal.ofReal_ne_top (he.symm.trans (inactive hg.regular).1)

end GsqgSingular
