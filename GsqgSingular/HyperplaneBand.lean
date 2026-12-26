module

public import GsqgSingular.Hyperplane
public import GsqgSingular.MonotoneBandNorm
public import GsqgSingular.BandProjection
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

/-!
# The actual strip operators and terminal planes

The order assumption for the real Hilbert estimate follows from the
frequency and shear monotonicity of the two integral forms. The terminal
vector is either the constant mean test or the decaying mode at zero
shear. The actual shear at the final time need not vanish.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory
open scoped RealInnerProductSpace
open Band (Space Scales Profile formOp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem block_continuousOn {D K : ℝ → E →L[ℝ] E} {I : Set ℝ}
    (hD : ContinuousOn D I) (hK : ContinuousOn K I) :
    ContinuousOn (fun v => block (D v) (K v)) I :=
  continuousOn_const.clm_comp ((hD.prod_mapL ℝ hK).clm_comp continuousOn_const)

theorem block_norm {D K : E →L[ℝ] E} {M : ℝ} (hD : ‖D‖ ≤ M) (hK : ‖K‖ ≤ M) :
    ‖block D K‖ ≤ M := by
  have hM := (norm_nonneg _).trans hD
  refine ContinuousLinearMap.opNorm_le_bound _ hM (fun x => ?_)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add,
    ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (D.le_of_opNorm_le hD x.fst) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (K.le_of_opNorm_le hK x.snd) 2)

theorem generator_norm (J : Rotation E) (k : ℝ) (D : E →L[ℝ] E) :
    ‖generator J k D‖ ≤ |k| * ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  rw [generator_apply, norm_smul, Real.norm_eq_abs, J.norm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (D.le_opNorm _) (abs_nonneg _)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε a t δ k h B B' j : ℝ}

/-- The two diagonal blocks at one frequency and shear. -/
def diagonal (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) :
    Pair (Space ν) →L[ℝ] Pair (Space ν) :=
  block (formOp s p k B 2) (formOp s p k B 0)

theorem diagonal_energy (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ)
    (x : Pair (Space ν)) :
    energy (diagonal s p k B) x = Band.block ν q k B x.fst x.snd := by
  rw [diagonal, block_energy, energy, energy, Band.formOp_self, Band.formOp_self]
  rfl

theorem diagonal_step (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 ≤ k) (hkh : k ≤ h) (hB : B ≤ B') (x : Pair (Space ν)) :
    energy (diagonal s p k B) x + 3 / 4 * (B' - B) * ‖x‖ ^ 2 ≤
      energy (diagonal s p h B') x := by
  rw [diagonal, diagonal, block_energy, block_energy, WithLp.prod_norm_sq_eq_of_L2]
  unfold energy
  linarith only [Band.formOp_step s p (by norm_num : (2:ℝ) ∈ Icc 0 2) hk hkh hB x.fst,
    Band.formOp_step s p (by norm_num : (0:ℝ) ∈ Icc 0 2) hk hkh hB x.snd]

/-- The scalar coefficient hypotheses needed on one time window. For
a frozen window one may take the shear loss `δ = 0`. -/
structure Schedule (a t δ : ℝ) where
  lam : ℝ → ℝ
  shear : ℝ → ℝ
  lam_nonneg : ∀ r ∈ Icc a t, 0 ≤ lam r
  shear_nonneg : ∀ r ∈ Icc a t, 0 ≤ shear r
  cont_lam : ContinuousOn lam (Icc a t)
  cont_shear : ContinuousOn shear (Icc a t)
  antitone : AntitoneOn lam (Icc a t)
  rate : 0 ≤ δ
  drop : ∀ v ∈ Icc a t, ∀ u ∈ Icc a t, v ≤ u → δ * (u - v) ≤ shear v - shear u

namespace Schedule

variable (w : Schedule a t δ)

def restrict {l r : ℝ} (hl : a ≤ l) (hr : r ≤ t) : Schedule l r δ where
  lam := w.lam
  shear := w.shear
  lam_nonneg _ hx := w.lam_nonneg _ (Icc_subset_Icc hl hr hx)
  shear_nonneg _ hx := w.shear_nonneg _ (Icc_subset_Icc hl hr hx)
  cont_lam := w.cont_lam.mono (Icc_subset_Icc hl hr)
  cont_shear := w.cont_shear.mono (Icc_subset_Icc hl hr)
  antitone := w.antitone.mono (Icc_subset_Icc hl hr)
  rate := w.rate
  drop _ hx _ hy := w.drop _ (Icc_subset_Icc hl hr hx) _ (Icc_subset_Icc hl hr hy)

def frozen (a t f B : ℝ) (hf : 0 ≤ f) (hB : 0 ≤ B) : Schedule a t 0 where
  lam := fun _ => f
  shear := fun _ => B
  lam_nonneg _ _ := hf
  shear_nonneg _ _ := hB
  cont_lam := continuousOn_const
  cont_shear := continuousOn_const
  antitone _ _ _ _ _ := le_rfl
  rate := le_rfl
  drop _ _ _ _ _ := by simp

/-- Assemble the true Hamiltonian for the harmonic `k`. -/
def evolution (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k) :
    Evolution (Pair (Space ν)) a t (δ / 2) where
  J := pairRotation _
  κ r := w.lam r * k
  H r := diagonal s p (w.lam r * k) (w.shear r)
  contκ := w.cont_lam.mul continuousOn_const
  contH := by
    have hc (η : ℝ) (hη : η ∈ Icc (0:ℝ) 2) :
        ContinuousOn (fun r => formOp s p (w.lam r * k) (w.shear r) η) (Icc a t) :=
      Band.formOp_path s p hη (fun r hr => mul_nonneg (w.lam_nonneg r hr) hk)
        (w.cont_lam.mul continuousOn_const) w.cont_shear
    exact block_continuousOn (hc 2 (by norm_num)) (hc 0 (by norm_num))
  symm r _ := block_symmetric (Band.formOp_symmetric s p _ _ 2)
    (Band.formOp_symmetric s p _ _ 0)
  decreasing := block_decreasing
    (Band.formOp_harmonic_decreasing s p (by norm_num : (2:ℝ) ∈ Icc 0 2) hk
      w.lam_nonneg w.antitone w.rate w.drop)
    (Band.formOp_harmonic_decreasing s p (by norm_num : (0:ℝ) ∈ Icc 0 2) hk
      w.lam_nonneg w.antitone w.rate w.drop)

theorem generator_apply (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k)
    (r : ℝ) (X : Pair (Space ν)) :
    (w.evolution s p hk).A r X =
      WithLp.toLp 2 ((w.lam r * k) • formOp s p (w.lam r * k) (w.shear r) 0 X.snd,
        (w.lam r * k) • (-formOp s p (w.lam r * k) (w.shear r) 2 X.fst)) := rfl

theorem energy_eq (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k)
    (r : ℝ) (X : Pair (Space ν)) :
    energy ((w.evolution s p hk).H r) X =
      Band.block ν q (w.lam r * k) (w.shear r) X.fst X.snd :=
  diagonal_energy s p _ _ _

end Schedule

/-- The terminal vector with constant second component used off the growing band. -/
def meanTerminal (ν : Measure ℝ) [IsProbabilityMeasure ν] : Pair (Space ν) :=
  WithLp.toLp 2 (0, Band.e ν)

theorem meanTerminal_ne (ν : Measure ℝ) [IsProbabilityMeasure ν] : meanTerminal ν ≠ 0 := by
  intro hz
  have he : Band.e ν = 0 := congrArg (fun w : Pair (Space ν) => w.snd) hz
  have h : Band.mean ν (fun _ => 1) = ⟪Band.e ν, Band.e ν⟫ :=
    Band.mean_toLp (memLp_const _)
  simp [Band.mean, he] at h

/-- The decaying vector corresponding to a growing mode with components `(x,y)`. -/
def modeTerminal (x y : E) : Pair E := WithLp.toLp 2 (x, -y)

omit [InnerProductSpace ℝ E] in
theorem modeTerminal_ne {x : E} (hx : x ≠ 0) (y : E) : modeTerminal x y ≠ 0 :=
  fun hz => hx (congrArg (fun w : Pair E => w.fst) hz)

namespace Schedule

variable (w : Schedule a t δ)

theorem mean_plane (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k)
    {u : ℝ} (hu : u ∈ Icc a t) :
    (w.evolution s p hk).NonnegOnPlane u (meanTerminal ν) := by
  intro X hX
  change bracket (pairRotation _) (meanTerminal ν) X = 0 at hX
  rw [pair_bracket] at hX
  change ⟪Band.e ν, X.fst⟫ - ⟪(0 : Space ν), X.snd⟫ = 0 at hX
  rw [inner_zero_left, sub_zero] at hX
  rw [w.energy_eq]
  exact Band.block_mean_zero s p (Lp.memLp _) (Lp.memLp _)
    (mul_nonneg (w.lam_nonneg u hu) hk) (w.shear_nonneg _ hu)
    ((Band.mean_space X.fst).trans hX)

/-- The shear term adds a positive form, so the decaying eigenvector may
be chosen at zero shear even for a strictly positive terminal shear. -/
theorem mode_plane (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k)
    {u : ℝ} (hu : u ∈ Icc a t) (hκ : 0 < w.lam u * k)
    {x y : Space ν} (hm : Band.Mode ν q (w.lam u * k) 0 j x y)
    (hj : 0 < j) (hx : x ≠ 0) :
    (w.evolution s p hk).NonnegOnPlane u (modeTerminal x y) := by
  intro X hX
  change bracket (pairRotation _) (modeTerminal x y) X = 0 at hX
  rw [pair_bracket] at hX
  change ⟪-y, X.fst⟫ - ⟪x, X.snd⟫ = 0 at hX
  rw [inner_neg_left, sub_eq_zero] at hX
  have hB := w.shear_nonneg _ hu
  have h₀ : 0 ≤ energy (diagonal s p (w.lam u * k) 0) X := by
    rw [diagonal_energy]
    exact hm.plane_nonneg s p hκ le_rfl hj hx _ _ (.inr hX)
  have hle := diagonal_step s p hκ.le le_rfl hB X
  refine (add_nonneg h₀ ?_).trans hle
  rw [sub_zero]
  positivity

end Schedule
end GsqgSingular.Hyperplane
