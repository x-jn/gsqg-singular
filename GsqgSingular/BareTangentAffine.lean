/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentResidual

@[expose] public section

/-!
# Cancellation against the linearized flow

Each probe is the sum of a trajectory and a solution of its
variational equation. Its deviation from the true transport law
is the error of the first order Taylor polynomial of the velocity.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.BareTangent

open PV.Convolution (component)

def linearize (b : Field) (z : Point) : Field := fun y => b z + fderiv ℝ b z (y-z)

def error (b : Field) (z : Point) : Field := linearize b z - b

def residue (U : Point → Point) (f : Field) (z : Point) : Field :=
  (d f (1,0) * error (fun y => (U y).1) z) + (d f (0,1) * error (fun y => (U y).2) z)

def Higher (W : Set Point) (z : Point) (m : ℕ) (b : Field) (σ ε : ℝ) : Prop :=
  ∀ r, 2 ≤ r → r ≤ m → ∀ v : Fin r → Point, (∀ i, v i ∈ W) →
    |iteratedFDeriv ℝ r b z v| ≤ σ * ε^(r-1)

variable {A σ M ε : ℝ} {z u : Point} {k m : ℕ} {f b : Field}
variable {U : Point → Point} {S : Set Point} {V : Point → Set Point}

theorem linearize_smooth (b : Field) (z : Point) : ContDiff ℝ ∞ (linearize b z) :=
  contDiff_const.add ((fderiv ℝ b z).contDiff.comp (contDiff_id.sub contDiff_const))

theorem linearize_derivative (b : Field) (z x : Point) :
    fderiv ℝ (linearize b z) x = fderiv ℝ b z := by
  have hu : HasFDerivAt (fun y : Point => y-z) (ContinuousLinearMap.id ℝ Point) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const z
  exact (((fderiv ℝ b z).hasFDerivAt.comp x hu).const_add (b z)).fderiv

theorem error_smooth (hb : ContDiff ℝ ∞ b) (z : Point) : ContDiff ℝ ∞ (error b z) :=
  (linearize_smooth b z).sub hb

theorem error_flat {W : Set Point} (hb : ContDiff ℝ ∞ b)
    (h : Higher W z m b σ ε) :
    Flat W z m 2 (error b z) (σ*ε) ε := by
  intro r hr v hv
  cases r with
  | zero =>
    simp [error, linearize]
  | succ r =>
    rw [error, iteratedFDeriv_sub_apply ((linearize_smooth b z).of_le (by simp)).contDiffAt
      (hb.of_le (by simp)).contDiffAt, sub_apply]
    cases r with
    | zero =>
      simp [iteratedFDeriv_succ_apply_right, linearize_derivative]
    | succ r =>
      rw [jet_succ (linearize_smooth b z),
        show d (linearize b z) (v (Fin.last (r+1))) =
          fun _ => fderiv ℝ b z (v (Fin.last (r+1))) from
            funext (fun x => by rw [d, linearize_derivative]),
        iteratedFDeriv_succ_const, Pi.zero_apply, zero_apply, zero_sub, abs_neg,
        ite_eq_left (by omega), show r+1+1-2 = r by omega, mul_assoc, ← pow_succ']
      exact h _ (by omega) hr v hv

/-- Strictly lower derivatives only. At order zero the test is vacuous. -/
def Below (S : Set Point) (V : Point → Set Point) (A : ℝ) (k : ℕ) (f : Field) (M : ℝ) : Prop :=
  ∀ j < k, Bound S V A j f M

theorem cap_gradient (hA : 1 ≤ A) (hσ : 0 < σ) (hM : 0 ≤ M)
    (hf : ContDiff ℝ ∞ f) (hF : Below S V A k f M) (hz : z ∈ S)
    (hu : σ • u ∈ V z) :
    Cap (V z) z k 2 (d f u) (M*weight A k / σ) := by
  intro r hr v hv
  have hp := hF (r+1) (by omega) (r+1) le_rfl z hz _ (snoc_mem hv hu)
  rw [← jet_d hf,
    show d f (σ • u) = σ • d f u from funext (fun x => by
      simp only [d, Pi.smul_apply, map_smul]),
    iteratedFDeriv_const_smul_apply ((d_smooth hf u).of_le (by simp)).contDiffAt,
    smul_apply, smul_eq_mul, abs_mul, abs_of_pos hσ] at hp
  rw [le_div_iff₀ hσ, mul_comm]
  exact hp.trans (mul_le_mul_of_nonneg_left (weight_mono hA (by omega)) hM)

theorem residue_smooth (hU : ContDiff ℝ ∞ U) (hf : ContDiff ℝ ∞ f) (z : Point) :
    ContDiff ℝ ∞ (residue U f z) :=
  ((d_smooth hf (1,0)).mul (error_smooth hU.fst z)).add
    ((d_smooth hf (0,1)).mul (error_smooth hU.snd z))

theorem residue_eq (hU : ContDiff ℝ ∞ U) (f : Field) (z y : Point) :
    residue U f z y =
      fderiv ℝ f y (U z + fderiv ℝ U z (y-z) - U y) := by
  have h₁ : fderiv ℝ (fun t => (U t).1) z =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ U z) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z
      (hU.differentiable (by simp) z).hasFDerivAt).fderiv
  have h₂ : fderiv ℝ (fun t => (U t).2) z =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ U z) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z
      (hU.differentiable (by simp) z).hasFDerivAt).fderiv
  rw [eval_dual (fderiv ℝ f y)]
  simp only [residue, Pi.add_apply, Pi.mul_apply, error, Pi.sub_apply, linearize, h₁, h₂,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    d, dual, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  ring

theorem residue_jet (hA : 1 ≤ A) (hσ : 0 < σ) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hU : ContDiff ℝ ∞ U) (hf : ContDiff ℝ ∞ f) (hF : Below S V A k f M) (hz : z ∈ S)
    (hin : ∀ u, PV.radius u ≤ σ → u ∈ V z)
    (hh : ∀ i : Bool, Higher (V z) z m (fun y => component i (U y)) σ ε)
    (hk : k ≤ m) (v : Fin k → Point) (hv : ∀ i, v i ∈ V z) :
    |iteratedFDeriv ℝ k (residue U f z) z v| ≤
      2 * (k:ℝ)^2 * ε * (1+ε)^k * M * weight A k := by
  have h₁ : σ • ((1,0):Point) ∈ V z := hin _ (by
    rw [euclidean_smul, abs_of_pos hσ]
    simp [PV.radius,PV.sqLen])
  have h₂ : σ • ((0,1):Point) ∈ V z := hin _ (by
    rw [euclidean_smul, abs_of_pos hσ]
    simp [PV.radius,PV.sqLen])
  have hm := div_nonneg (mul_nonneg hM (weight_nonneg (zero_le_one.trans hA) k)) hσ.le
  have hn := mul_nonneg hσ.le he
  have hleft := flat_product hm hn he (d_smooth hf _) (error_smooth hU.fst z)
    (cap_gradient hA hσ hM hf hF hz h₁) (error_flat hU.fst (fun r hr hrk => hh false r hr (hrk.trans hk))) v hv
  have hright := flat_product hm hn he (d_smooth hf _) (error_smooth hU.snd z)
    (cap_gradient hA hσ hM hf hF hz h₂) (error_flat hU.snd (fun r hr hrk => hh true r hr (hrk.trans hk))) v hv
  unfold residue
  refine (jet_add_abs (f := d f (1,0) * error (fun y => (U y).1) z)
    (g := d f (0,1) * error (fun y => (U y).2) z)
    ((d_smooth hf _).mul (error_smooth hU.fst z))
    ((d_smooth hf _).mul (error_smooth hU.snd z)) z v).trans ?_
  refine (add_le_add hleft hright).trans_eq ?_
  field_simp
  ring

end GsqgSingular.BareTangent
