/- Based on Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Indefinite.lean and Gsqg/Forced.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   Real block coordinates, a skew rotation, and a finite-difference order on forms. -/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The real energy space of `ev:mon`

On the invariant subspace write the two graph components as `(P, i q)`, with
`P,q` real. The generator then uses the rotation `(P,q) ↦ (q,-P)`.
The paper's complex bracket on this subspace is `-i` times our real bracket.
In particular they have the same zero hyperplane.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real orthogonal complex structure. Norm preservation follows from the two identities. -/
structure Rotation (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  op : E →L[ℝ] E
  sq : ∀ x, op (op x) = -x
  skew : ∀ x y, ⟪op x, y⟫ = -⟪x, op y⟫

def bracket (J : Rotation E) (y x : E) : ℝ := ⟪J.op y, x⟫

def energy (H : E →L[ℝ] E) (x : E) : ℝ := ⟪x, H x⟫

def generator (J : Rotation E) (κ : ℝ) (H : E →L[ℝ] E) : E →L[ℝ] E :=
  κ • J.op.comp H

def Symmetric (H : E →L[ℝ] E) : Prop := ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫

/-- The order is imposed on finite increments. It requires no operator derivatives. -/
def Decreasing (H : ℝ → E →L[ℝ] E) (a t b : ℝ) : Prop :=
  ∀ s ∈ Icc a t, ∀ u ∈ Icc a t, s ≤ u → ∀ x,
    energy (H u) x - energy (H s) x ≤ -(b * (u - s)) * ‖x‖ ^ 2

variable (J : Rotation E)

theorem Rotation.inner (x y : E) : ⟪J.op x, J.op y⟫ = ⟪x, y⟫ := by
  rw [J.skew, J.sq, inner_neg_right, neg_neg]

theorem Rotation.norm (x : E) : ‖J.op x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, J.inner]

theorem bracket_self (x : E) : bracket J x x = 0 := by
  have h := J.skew x x
  rw [real_inner_comm (J.op x)] at h
  unfold bracket
  linarith

theorem bracket_normal (x : E) : bracket J x (J.op x) = ‖x‖ ^ 2 := by
  rw [bracket, J.inner, real_inner_self_eq_norm_sq]

theorem abs_bracket_le (y x : E) : |bracket J y x| ≤ ‖y‖ * ‖x‖ := by
  simpa only [bracket, J.norm] using abs_real_inner_le_norm (J.op y) x

@[simp]
theorem generator_apply (κ : ℝ) (H : E →L[ℝ] E) (x : E) :
    generator J κ H x = κ • J.op (H x) := rfl

theorem bracket_cancel {H : E →L[ℝ] E} (h : Symmetric H) (κ : ℝ) (y x : E) :
    bracket J y (generator J κ H x) + bracket J (generator J κ H y) x = 0 := by
  unfold bracket
  rw [generator_apply, generator_apply, map_smul, J.sq, real_inner_smul_right,
    real_inner_smul_left, inner_neg_left, J.inner, h]
  ring

theorem energy_cancel (H : E →L[ℝ] E) (κ : ℝ) (x : E) :
    ⟪H x, generator J κ H x⟫ = 0 := by
  rw [generator_apply, real_inner_smul_right, real_inner_comm]
  exact mul_eq_zero_of_right _ (bracket_self J (H x))

theorem energy_upper {H : E →L[ℝ] E} {N : ℝ} (hH : ‖H‖ ≤ N) (x : E) :
    energy H x ≤ N * ‖x‖ ^ 2 := by
  calc
    _ ≤ ‖x‖ * ‖H x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (N * ‖x‖) := mul_le_mul_of_nonneg_left (H.le_of_opNorm_le hH _) (norm_nonneg _)
    _ = _ := by ring

/-- The moving operators on a compact time interval. The sign of `b` is only
needed for the growth estimates, so the frozen case `b = 0` is included. -/
structure Evolution (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a t b : ℝ) where
  J : Rotation E
  κ : ℝ → ℝ
  H : ℝ → E →L[ℝ] E
  contκ : ContinuousOn κ (Icc a t)
  contH : ContinuousOn H (Icc a t)
  symm : ∀ s ∈ Icc a t, Symmetric (H s)
  decreasing : Decreasing H a t b

variable {a t b N s u : ℝ}

namespace Evolution

variable (S : Evolution E a t b)

def A (s : ℝ) : E →L[ℝ] E := generator S.J (S.κ s) (S.H s)

theorem contA : ContinuousOn S.A (Icc a t) :=
  S.contκ.smul (continuousOn_const.clm_comp S.contH)

/-- Restriction does not change either operator or the rotation. -/
def restrict (hs : a ≤ s) (hu : u ≤ t) : Evolution E s u b where
  J := S.J
  κ := S.κ
  H := S.H
  contκ := S.contκ.mono (Icc_subset_Icc hs hu)
  contH := S.contH.mono (Icc_subset_Icc hs hu)
  symm r hr := S.symm r (Icc_subset_Icc hs hu hr)
  decreasing r hr v hv := S.decreasing r (Icc_subset_Icc hs hu hr) v (Icc_subset_Icc hs hu hv)

/-- The quantitative hypotheses of `ev:hyper`. -/
structure Bounds (N : ℝ) : Prop where
  pos : 0 < b
  one : 1 ≤ N
  normA : ∀ s ∈ Icc a t, ‖S.A s‖ ≤ N
  normH : ∀ s ∈ Icc a t, ‖S.H s‖ ≤ N

theorem Bounds.restrict {S : Evolution E a t b} (h : S.Bounds N)
    (hs : a ≤ s) (hu : u ≤ t) : (S.restrict hs hu).Bounds N :=
  ⟨h.pos, h.one, fun r hr => h.normA r (Icc_subset_Icc hs hu hr),
    fun r hr => h.normH r (Icc_subset_Icc hs hu hr)⟩

/-- Nonnegativity of the quadratic form along the bracket kernel at one time. -/
def NonnegOnPlane (s : ℝ) (y : E) : Prop :=
  ∀ x, bracket S.J y x = 0 → 0 ≤ energy (S.H s) x

/-- A path with an integrable source. The derivative is only used almost everywhere. -/
def Orbit (F X : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval X a t ∧
    ∀ᵐ s, s ∈ Icc a t → HasDerivAt X (S.A s (X s) + F s) s

theorem Orbit.continuous {S : Evolution E a t b} {X F : ℝ → E} (h : S.Orbit F X) :
    ContinuousOn X (Icc a t) :=
  h.1.continuousOn.mono Icc_subset_uIcc

theorem Orbit.restrict {S : Evolution E a t b} {X F : ℝ → E} (h : S.Orbit F X)
    (hs : a ≤ s) (hu : u ≤ t) (hsu : s ≤ u) : (S.restrict hs hu).Orbit F X := by
  refine ⟨h.1.mono ?_, ?_⟩
  · rw [uIcc_of_le hsu]
    exact (Icc_subset_Icc hs hu).trans Icc_subset_uIcc
  · filter_upwards [h.2] with r hr hr'
    exact hr (Icc_subset_Icc hs hu hr')

end Evolution

/-- The real square-sum product for the two components. -/
abbrev Pair (V : Type*) := WithLp 2 (V × V)

def pairRotation (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Rotation (Pair V) where
  op :=
    let i := WithLp.prodContinuousLinearEquiv 2 ℝ V V
    let j := (ContinuousLinearMap.snd ℝ V V).prod (-(ContinuousLinearMap.fst ℝ V V))
    i.symm.toContinuousLinearMap.comp (j.comp i.toContinuousLinearMap)
  sq := by
    intro x
    change WithLp.toLp 2 (-x.fst, -x.snd) = -x
    rfl
  skew := by
    intro x y
    change ⟪x.snd, y.fst⟫ + ⟪-x.fst, y.snd⟫ = -(⟪x.fst, y.snd⟫ + ⟪x.snd, -y.fst⟫)
    rw [inner_neg_left, inner_neg_right]
    ring

def block (D K : E →L[ℝ] E) : Pair E →L[ℝ] Pair E :=
  let i := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  i.symm.toContinuousLinearMap.comp ((D.prodMap K).comp i.toContinuousLinearMap)

theorem pair_bracket (y x : Pair E) :
    bracket (pairRotation E) y x = ⟪y.snd, x.fst⟫ - ⟪y.fst, x.snd⟫ := by
  change ⟪y.snd, x.fst⟫ + ⟪-y.fst, x.snd⟫ = _
  rw [inner_neg_left, sub_eq_add_neg]

theorem block_symmetric {D K : E →L[ℝ] E} (hD : Symmetric D) (hK : Symmetric K) :
    Symmetric (block D K) := by
  intro x y
  exact congrArg₂ (· + ·) (hD x.fst y.fst) (hK x.snd y.snd)

theorem block_energy (D K : E →L[ℝ] E) (x : Pair E) :
    energy (block D K) x = energy D x.fst + energy K x.snd := rfl

theorem block_generator (D K : E →L[ℝ] E) (κ : ℝ) (x : Pair E) :
    generator (pairRotation E) κ (block D K) x =
      WithLp.toLp 2 (κ • K x.snd, κ • (-D x.fst)) := rfl

theorem block_decreasing {D K : ℝ → E →L[ℝ] E}
    (hD : Decreasing D a t b) (hK : Decreasing K a t b) :
    Decreasing (fun s => block (D s) (K s)) a t b := by
  intro s hs u hu hsu x
  rw [block_energy, block_energy, WithLp.prod_norm_sq_eq_of_L2]
  linarith only [hD s hs u hu hsu x.fst, hK s hs u hu hsu x.snd]

end GsqgSingular.Hyperplane
