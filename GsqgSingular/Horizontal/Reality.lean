/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Physical
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-!
# Real graphs from symmetric Fourier paths

Negation preserves all three frequency measures. Hermitian symmetry
therefore gives a measurable real graph on both bands, with the
representative at all spatial points determined by inversion.
-/

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate
namespace GsqgSingular.Horizontal
open VerticalJet StarProduct Weights

namespace Mixed

theorem atoms_neg (g : ℤ ↪ ℝ) (hg : ∀ n, g (-n) = -g n) :
    (atoms g).map Neg.neg = atoms g := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, atoms, Measure.sum_apply_of_countable,
    Measure.sum_apply_of_countable]
  refine (tsum_congr (g := fun n : ℤ => Measure.dirac (g (-n)) s) ?_).trans
    ((Equiv.neg ℤ).tsum_eq (fun n => Measure.dirac (g n) s))
  intro n
  rw [hg, ← Measure.map_apply measurable_neg hs, Measure.map_dirac' measurable_neg]

instance : mixed.IsNegInvariant where
  neg_eq_self := by
    rw [Measure.neg_def, mixed, Measure.map_add _ _ measurable_neg,
      Measure.map_neg_eq_self volume, atoms_neg integers (by simp)]

instance (N : ℕ) (hN : 0 < N) : (first N hN).IsNegInvariant where
  neg_eq_self := atoms_neg _ (by simp [neg_div])

end Mixed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {μ : Measure ℝ}

theorem StarProduct.synth_continuous {f : ℝ → X} (hf : Integrable f μ) :
    Continuous (synth μ f) := by
  refine continuous_of_dominated (F := fun x k => Complex.exp (↑(k * x) * Complex.I) • f k)
    (fun x => (Push.integrable_phase (S := id) hf measurable_id x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun k => ?_) hf.norm (ae_of_all _ fun k => ?_)
  · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · fun_prop

namespace KernelData

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {m : ℕ} {ε : ℝ} {W : Weights T}

/-- Only the values of the zeroth jet enter the symmetry condition. -/
def Hermitian (u : Strip W μ ε m) : Prop :=
  ∀ᵐ k ∂μ, ∀ (t : T) (y : domain ε),
    value 0 (coeff u (-k) t) y = conj (value 0 (coeff u k t) y)

/-- Use the zero extension outside the bands. -/
def graph (u : Strip W μ ε m) (t : T) : Field :=
  fun x => (value 0 (synth μ (atTime u t) x.1) x.2).re

theorem graph_measurable (u : Strip W μ ε m) (t : T) : Measurable (graph u t) := by
  have h := synth_continuous ((atTime_data u t).integrable (W.ω_pos t).le)
  have hs := (component _ _ 0).continuous.comp h
  exact Complex.continuous_re.measurable.comp (GraphKernel.rep_uncurry hs.stronglyMeasurable)

theorem Hermitian.represents [μ.IsNegInvariant] {u : Strip W μ ε m} (hu : Hermitian u)
    (t : T) : GraphKernel.Represents μ (atTime u t) (graph u t) := by
  intro x hx
  let a := atTime u t
  let F := fun k => GraphKernel.phase (k*x.1) * value 0 (a k) x.2
  have he : (∫ k, F k ∂μ) = value 0 (synth μ a x.1) x.2 :=
    GraphKernel.synth_value ((atTime_data u t).integrable (W.ω_pos t).le) 0 x.1 x.2
  unfold graph
  rw [← he]
  apply Eq.symm
  apply Complex.conj_eq_iff_re.mp
  rw [← integral_conj]
  refine (integral_congr_ae ?_).trans (integral_neg_eq_self F μ)
  filter_upwards [hu] with k hk
  have hv : value 0 (a (-k)) x.2 = conj (value 0 (a k) x.2) := hk t ⟨x.2,hx⟩
  simp only [F, hv, map_mul, GraphKernel.phase, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, neg_mul, mul_neg, Complex.ofReal_neg]

end KernelData
end GsqgSingular.Horizontal
