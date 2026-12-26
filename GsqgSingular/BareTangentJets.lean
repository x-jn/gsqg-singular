/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentWeights
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-!
# Tests of actual spatial derivatives in prescribed directions

All directions are frozen at the point of evaluation. They need not
depend continuously on the point. The local bound with offset i is
used on an i-fold directional derivative, which uses the weight of
order i+r for r remaining derivatives.
-/

noncomputable section
open scoped ContDiff
open Set

namespace GsqgSingular.BareTangent

def d (f : Field) (v : Point) : Field := fun x => fderiv ℝ f x v

def JetsLe (W : Set Point) (A : ℝ) (i k : ℕ) (z : Point) (f : Field) (M : ℝ) : Prop :=
  ∀ r ≤ k, ∀ v : Fin r → Point, (∀ a, v a ∈ W) →
    |iteratedFDeriv ℝ r f z v| ≤ M * weight A (i+r)

def Bound (S : Set Point) (V : Point → Set Point) (A : ℝ) (m : ℕ) (f : Field) (M : ℝ) : Prop :=
  ∀ k ≤ m, ∀ z ∈ S, ∀ v : Fin k → Point, (∀ i, v i ∈ V z) →
    |iteratedFDeriv ℝ k f z v| ≤ M * weight A k

/-- The undifferentiated potential may be as large as the outer cutoff
allows, so it must be absent from the hypotheses on the first factor. -/
def PosBound (S : Set Point) (V : Point → Set Point) (A : ℝ) (m : ℕ) (f : Field) (M : ℝ) : Prop :=
  ∀ k, 0 < k → k ≤ m → ∀ z ∈ S, ∀ v : Fin k → Point, (∀ i, v i ∈ V z) →
    |iteratedFDeriv ℝ k f z v| ≤ M * weight A k

variable {W S : Set Point} {V : Point → Set Point}
variable {f g : Field} {A M N : ℝ} {z u : Point} {i j k m : ℕ}

theorem d_smooth (hf : ContDiff ℝ ∞ f) (v : Point) : ContDiff ℝ ∞ (d f v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem d_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : Point) :
    d (f * g) v = d f v * g + f * d g v := by
  funext x
  unfold d
  rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, Pi.add_apply,
    Pi.mul_apply, smul_eq_mul]
  ring

theorem jet_succ (hf : ContDiff ℝ ∞ f) (z : Point) (v : Fin (k+1) → Point) :
    iteratedFDeriv ℝ (k+1) f z v =
      iteratedFDeriv ℝ k (d f (v (Fin.last k))) z (Fin.init v) := by
  rw [iteratedFDeriv_succ_apply_right]
  exact (iteratedFDeriv_clm_apply_const_apply (hf.fderiv_right (m := ∞) (by simp))
    (by simp)).symm

theorem jet_d (hf : ContDiff ℝ ∞ f) (z u : Point) (v : Fin k → Point) :
    iteratedFDeriv ℝ k (d f u) z v =
      iteratedFDeriv ℝ (k+1) f z (Fin.snoc v u) := by
  rw [jet_succ hf, Fin.init_snoc, Fin.snoc_last]

theorem snoc_mem {v : Fin k → Point} (hv : ∀ i, v i ∈ W) (hu : u ∈ W) :
    ∀ i, Fin.snoc (α := fun _ : Fin (k+1) => Point) v u i ∈ W := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hu
  · simpa only [Fin.snoc_castSucc] using hv j

theorem JetsLe.down (h : JetsLe W A i k z f M) {r : ℕ} (hr : r ≤ k) :
    JetsLe W A i r z f M := fun n hn => h n (hn.trans hr)

theorem JetsLe.value (h : JetsLe W A i k z f M) :
    |f z| ≤ M * weight A i := by
  simpa only [iteratedFDeriv_zero_apply, add_zero] using
    h 0 (Nat.zero_le _) Fin.elim0 (fun a => Fin.elim0 a)

theorem JetsLe.next (h : JetsLe W A i (k+1) z f M) (hf : ContDiff ℝ ∞ f) (hu : u ∈ W) :
    JetsLe W A (i+1) k z (d f u) M := by
  intro r hr v hv
  rw [jet_d hf, show i+1+r = i+(r+1) by omega]
  exact h (r+1) (by omega) _ (snoc_mem hv hu)

theorem Bound.pos (h : Bound S V A m f M) : PosBound S V A m f M :=
  fun k _ => h k

theorem Bound.lower (h : Bound S V A m f M) (hk : k ≤ m) : Bound S V A k f M :=
  fun r hr => h r (hr.trans hk)

theorem Bound.value (h : Bound S V A m f M) (hz : z ∈ S) : |f z| ≤ M := by
  simpa only [iteratedFDeriv_zero_apply, weight_zero, mul_one] using
    h 0 (Nat.zero_le _) z hz Fin.elim0 (fun a => Fin.elim0 a)

theorem PosBound.test (h : PosBound S V A m f M) (hf : ContDiff ℝ ∞ f)
    (hk : k+1 ≤ m) (hz : z ∈ S) (hu : u ∈ V z) : JetsLe (V z) A 1 k z (d f u) M := by
  intro r hr v hv
  rw [jet_d hf, Nat.add_comm 1]
  exact h (r+1) (Nat.succ_pos _) (by omega) z hz _ (snoc_mem hv hu)

/-- An exact directional Leibniz majorant. Each derivative is taken before
any choice of frame at nearby points. -/
theorem jet_product (hA : 0 ≤ A) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hF : JetsLe W A i k z f M) (hG : JetsLe W A j k z g N)
    (v : Fin k → Point) (hv : ∀ a, v a ∈ W) :
    |iteratedFDeriv ℝ k (f * g) z v| ≤
      M * N * weight A (i+j+k) * splitWeight i j := by
  induction k generalizing i j f g with
  | zero =>
    rw [iteratedFDeriv_zero_apply, Pi.mul_apply, abs_mul, add_zero]
    calc
      _ ≤ (M * weight A i) * (N * weight A j) := mul_le_mul hF.value hG.value
        (abs_nonneg _) (mul_nonneg hM (weight_nonneg hA _))
      _ = M * N * (weight A i * weight A j) := by ring
      _ ≤ M * N * (weight A (i+j) * splitWeight i j) :=
        mul_le_mul_of_nonneg_left (weight_split hA hi hj) (mul_nonneg hM hN)
      _ = _ := by ring
  | succ k ih =>
    let u := v (Fin.last k)
    have hu : u ∈ W := hv _
    have hv' : ∀ a, Fin.init v a ∈ W := fun a => hv _
    have h₁ := ih (i := i+1) (j := j) (by omega) hj (d_smooth hf u) hg
      (hF.next hf hu) (hG.down (Nat.le_succ k)) (Fin.init v) hv'
    have h₂ := ih (i := i) (j := j+1) hi (by omega) hf (d_smooth hg u)
      (hF.down (Nat.le_succ k)) (hG.next hg hu) (Fin.init v) hv'
    rw [jet_succ (f := f * g) (hf.mul hg), d_mul hf hg, iteratedFDeriv_add_apply
      (f := d f u * g) (g := f * d g u)
      (((d_smooth hf u).mul hg).of_le (by simp)).contDiffAt
      ((hf.mul (d_smooth hg u)).of_le (by simp)).contDiffAt,
      add_apply]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    rw [show i+1+j+k = i+j+(k+1) by omega, show i+(j+1)+k = i+j+(k+1) by omega,
      ← mul_add, splitWeight_step]

theorem product_of_directions (hA : 0 ≤ A) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hF : PosBound S V A m f M) (hG : PosBound S V A m g N)
    (hk : k+1 ≤ m) (hz : z ∈ S) {u₁ u₂ : Point} (h₁ : u₁ ∈ V z) (h₂ : u₂ ∈ V z)
    (v : Fin k → Point) (hv : ∀ a, v a ∈ V z) :
    |iteratedFDeriv ℝ k (d f u₁ * d g u₂) z v| ≤
      3 * A^2 * (m : ℝ)^8 * M * N * weight A k := by
  refine (jet_product hA hM hN le_rfl le_rfl (d_smooth hf u₁) (d_smooth hg u₂)
    (hF.test hf hk hz h₁) (hG.test hg hk hz h₂) v hv).trans ?_
  rw [mul_assoc (M*N)]
  exact (mul_le_mul_of_nonneg_left (two_slots hA hk) (mul_nonneg hM hN)).trans_eq (by ring)

end GsqgSingular.BareTangent
