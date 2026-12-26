/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentExpansion

@[expose] public section

/-!
# Scaled bounds and the actual residual in physical coordinates
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.BareTangent
open TorusFlow
open PV.Convolution (squareVelocity)

variable {T a M R A δ : ℝ} {U : Velocity} {K : Parameters} {S : Set Point}
variable {f : Field} {n k : ℕ} {V : Point → Set Point}

def scaled (δ : ℝ) (k : ℕ) (F : Field) (M : ℝ) : Prop :=
  ∀ j ≤ k, ∀ x, ∀ v : Fin j → Point, (∀ i, PV.radius (v i) ≤ 1) →
    δ^j * |iteratedFDeriv ℝ j F x v| ≤ M

def conversion (R A : ℝ) (k : ℕ) := (1+R)^k * weight A k

theorem scaled.mono {M' : ℝ} (h : scaled δ k f M) (hle : M ≤ M') :
    scaled δ k f M' := fun j hj x v hv => (h j hj x v hv).trans hle

theorem scaled.lower {j : ℕ} (h : scaled δ k f M) (hj : j ≤ k) :
    scaled δ j f M := fun i hi => h i (hi.trans hj)

theorem scaled.neg (h : scaled δ k f M) :
    scaled δ k (-f) M := by
  intro j hj x v hv
  rw [iteratedFDeriv_neg_apply, neg_apply, abs_neg]
  exact h j hj x v hv

theorem scaled.value (h : scaled δ k f M) (x : Point) : |f x| ≤ M := by
  simpa only [iteratedFDeriv_zero_apply, pow_zero, one_mul] using
    h 0 (Nat.zero_le _) x Fin.elim0 (fun i => Fin.elim0 i)

theorem scaled_of_bound (h : Bound S V A k f M) (hM : 0 ≤ M) (hA : 1 ≤ A)
    (hs : tsupport f ⊆ S) (hδ : 0 < δ) (hR : 0 ≤ R)
    (hin : ∀ x ∈ S, ∀ v, PV.radius v ≤ δ / (1+R) → v ∈ V x) :
    scaled δ k f (conversion R A k * M) := by
  intro j hj x v hv
  have hA' := zero_le_one.trans hA
  refine (physical_jets h hM hA' hs hδ (by positivity : 0 < 1+R) hin hj x v hv).trans ?_
  rw [conversion, ← mul_assoc, mul_right_comm _ M]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_right₀ (by linarith : 1 ≤ 1+R) hj) (weight_mono hA hj)
      (weight_nonneg hA' _) (by positivity)) hM

theorem remainder_regular (hK : K.Valid T) (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f) (n : ℕ)
    (q : Icc 0 T) : SmoothPeriodic (remainder K (terms K u f) n q) := by
  have h := terms_regular hK u hu hf
  obtain ⟨_,hb,_,_,hr,_,_,hO,_⟩ := hK
  exact regular_sum (F := pair K.α (K.δ q) (K.r q) (K.ν q) (K.O q)
    (fun i => terms K u f i q)) (I := tail n)
    (fun _ _ => pair_regular _ _ hb (hr _ q.property) (hO _ q.property) (h _ q) (h _ q))

theorem remainder_support (K : Parameters) (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hs : IsClosed S) (hf : tsupport f ⊆ S)
    (n : ℕ) (q : Icc 0 T) :
    tsupport (remainder K (terms K u f) n q) ⊆ transported u S q :=
  support_sum (F := pair K.α (K.δ q) (K.r q) (K.ν q) (K.O q) (fun i => terms K u f i q))
    (I := tail n) (transported_closed u hu hs q) (fun _ _ =>
      (pair_support _ _ _ _ _ _ _).trans (terms_support K u hu hs hf _ q))

def residual (T a : ℝ) (K : Parameters) (U : Velocity) (F : Path) : Path :=
  fun t x => derivWithin (fun s => F s x) (Icc 0 T) t +
    fderiv ℝ (F t) x (U t x + a • squareVelocity K.α (K.r t) (K.O t) (F t) x)

theorem residual_eq (hK : K.Valid T) (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f)
    (n : ℕ) (q : Icc 0 T) (hν : K.ν q = -(a / (K.δ q)^K.α)) :
    residual T a K U (profile K u f n) q = -remainder K (terms K u f) n q := by
  funext x
  have hd := (physical_rate hK u hu hf n q x hν).derivWithin
    (uniqueDiffOn_Icc u.positive _ q.property)
  rw [residual, hd, Pi.neg_apply]
  ring

end GsqgSingular.BareTangent
