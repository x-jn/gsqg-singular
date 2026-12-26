/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentJets
public import GsqgSingular.BareTangentGeometry

@[expose] public section

/-!
# The scaled Poisson bracket in anisotropic directions

The long tangent and its transverse companion are fixed before using
Leibniz. The same determinant identity holds at every spatial point
for this fixed pair. The resulting derivative estimate therefore
differentiates neither the frame nor the transverse one-form.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace GsqgSingular.BareTangent

def bracket (δ : ℝ) (f g : Field) : Field :=
  δ^2 • (d f (1,0) * d g (0,1) - d f (0,1) * d g (1,0))

/-- The loss of one derivative on each of the two factors. -/
def cost (α h B C A : ℝ) (m : ℕ) :=
  6 * (1+B) * C * h ^ (1-α) * A^2 * (m : ℝ)^8

variable {S : Set Point} {V : Point → Set Point}
variable {f g : Field} {δ h B C A α M N : ℝ} {k m : ℕ} {z : Point}

theorem bracket_eq (δ : ℝ) (f g : Field) (x : Point) :
    bracket δ f g x = δ^2 * fderiv ℝ g x (Synthesis.rotatedGradient f x) := by
  rw [eval_dual (fderiv ℝ g x)]
  simp only [bracket, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul,
    dual, Synthesis.rotatedGradient, d]
  ring

theorem bracket_smooth (δ : ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (bracket δ f g) :=
  (((d_smooth hf (1,0)).mul (d_smooth hg (0,1))).sub
    ((d_smooth hf (0,1)).mul (d_smooth hg (1,0)))).const_smul (δ^2)

theorem bracket_regular (δ : ℝ) (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    SmoothPeriodic (bracket δ f g) := by
  refine ⟨bracket_smooth δ hf.1 hg.1, ?_⟩
  intro x q
  simp only [bracket, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, d,
    Quotient.periodic_fderiv hf.2 x q, Quotient.periodic_fderiv hg.2 x q]

theorem bracket_zero_on_const {a : ℝ} (δ : ℝ) (f : Field)
    (hg : g =ᶠ[𝓝 z] (fun _ => a)) : bracket δ f g z = 0 := by
  rw [bracket_eq, hg.fderiv_eq]
  simp

theorem tsupport_bracket (δ : ℝ) (f g : Field) :
    tsupport (bracket δ f g) ⊆ tsupport g := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hg
  apply hx
  rw [bracket_eq, fderiv_of_notMem_tsupport ℝ hg]
  simp

theorem bracket_frame {u v : Point} (hh : 0 < h) (hB : 0 ≤ B)
    (he : det u v = h * δ^2 / (1+B)) (f g : Field) :
    bracket δ f g = ((1+B) / h) • (d f u * d g v - d f v * d g u) := by
  funext x
  let ξ := fderiv ℝ f x
  let ζ := fderiv ℝ g x
  change δ^2 * det (dual ξ) (dual ζ) =
    ((1+B)/h) * (ξ u * ζ v - ξ v * ζ u)
  rw [← det_covectors, he]
  have hp : 0 < 1+B := by positivity
  field_simp

theorem bound_frame (hh : 0 < h) (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hm : 1 ≤ m) (hframe : HasFrame S V δ h B)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hF : PosBound S V A m f M) (hG : PosBound S V A m g N) :
    Bound S V A (m-1) (bracket δ f g) (6 * (1+B) / h * A^2 * (m : ℝ)^8 * M * N) := by
  intro k hk z hz v hv
  obtain ⟨T,hT,L,hL,he⟩ := hframe z hz
  have h₁ := product_of_directions hA hM hN hf hg hF hG (by omega : k+1 ≤ m) hz hT hL v hv
  have h₂ := product_of_directions hA hM hN hf hg hF hG (by omega : k+1 ≤ m) hz hL hT v hv
  have h₃ : ContDiff ℝ ∞ (d f T * d g L) := (d_smooth hf T).mul (d_smooth hg L)
  have h₄ : ContDiff ℝ ∞ (d f L * d g T) := (d_smooth hf L).mul (d_smooth hg T)
  have h₅ : ContDiff ℝ ∞ (d f T * d g L - d f L * d g T) := h₃.sub h₄
  rw [bracket_frame hh hB he, iteratedFDeriv_const_smul_apply
      ((h₅.of_le (by simp)).contDiffAt),
    smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < (1+B)/h),
    iteratedFDeriv_sub_apply (h₃.of_le (by simp)).contDiffAt (h₄.of_le (by simp)).contDiffAt,
    sub_apply]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₁ h₂))
    (show 0 ≤ (1+B)/h by positivity)).trans_eq (by ring)

theorem cost_nonneg (α : ℝ) (hh : 0 < h) (hB : 0 ≤ B) (hC : 0 ≤ C) (A : ℝ) (m : ℕ) :
    0 ≤ cost α h B C A m := by unfold cost; positivity

/-- Conversion of the positive-order potential estimate into the
small bilinear bound. No zeroth-order estimate on the potential occurs. -/
theorem bracket_bound (hh : 0 < h) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hN : 0 ≤ N) (hm : 1 ≤ m)
    (hframe : HasFrame S V δ h B) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hF : PosBound S V A m f (C * h ^ (2-α) * M)) (hG : Bound S V A m g N) :
    Bound S V A (m-1) (bracket δ f g) (cost α h B C A m * M * N) := by
  have h₀ := bound_frame hh hB hA (by positivity) hN hm hframe hf hg hF hG.pos
  have he : h ^ (1-α) = h ^ (2-α) / h := by
    rw [← Real.rpow_sub_one hh.ne', show (2-α)-1 = 1-α by ring]
  convert h₀ using 1
  unfold cost
  rw [he]
  ring

end GsqgSingular.BareTangent
