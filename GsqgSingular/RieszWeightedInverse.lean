/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszGraphOperator

@[expose] public section

/-!
# The literal signed periodic graph resolvent in weighted L²
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped RealInnerProductSpace Topology ComplexConjugate
namespace GsqgSingular.Riesz
open Band (Scales Bump density both)
open Hyperplane (FullGraph ShiftBound)

variable {ν : Measure ℝ}
  {α R ε k L δ C B ζ : ℝ} {n : ℤ} {φ : ℝ → ℝ} {f g f' g' : ℝ → ℂ}

def GraphResolvent (ν : Measure ℝ) (α L k ζ : ℝ) (g f : ℝ → ℂ) : Prop :=
  ∀ᵐ t ∂both ν, Integrable (foldedRow α L k f t) (both ν) ∧
    (ζ:ℂ)*f t - graphAction ν α L k f t = g t

theorem GraphResolvent.congr (h : GraphResolvent ν α L k ζ g f)
    (hg : g' =ᵐ[both ν] g) (hf : f' =ᵐ[both ν] f) :
    GraphResolvent ν α L k ζ g' f' := by
  filter_upwards [h,hg,hf] with z hz hg' hf'
  have hr : foldedRow α L k f' z =ᵐ[both ν] foldedRow α L k f z :=
    hf.mono fun y hy => by rw [foldedRow,foldedRow,hy]
  exact ⟨hz.1.congr hr.symm,by
    rw [hg',← hz.2,graphAction,graphAction,hf',integral_congr_ae hr]⟩

theorem foldedRow_neg_frequency (α L k : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    foldedRow α L (-k) f t = foldedRow α L k f t := by
  funext z
  simp only [foldedRow,periodicBlock,periodFold,block,abs_neg]

theorem graphAction_neg_frequency (ν : Measure ℝ) (α L k : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    graphAction ν α L (-k) f t = -graphAction ν α L k f t := by
  rw [graphAction,graphAction,foldedRow_neg_frequency,Complex.ofReal_neg,mul_neg,neg_mul]

def WeightedInverse (ν : Measure ℝ) (α L k ζ C : ℝ) : Prop :=
  ∀ g : FullGraph ν, ∃ f : FullGraph ν,
    GraphResolvent ν α L k ζ g f ∧ ‖f‖ ≤ C*‖g‖ ∧
      ∀ w : FullGraph ν, GraphResolvent ν α L k ζ g w → w = f

theorem WeightedInverse.weaken (h : WeightedInverse ν α L k ζ C) (hc : C ≤ B) :
    WeightedInverse ν α L k ζ B := by
  intro g
  obtain ⟨f,hf,hb,hu⟩ := h g
  exact ⟨f,hf,hb.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg g)),hu⟩

theorem GraphResolvent.flip (h : GraphResolvent ν α L k ζ g f) :
    GraphResolvent ν α L (-k) (-ζ) (-g) f := by
  filter_upwards [h] with z hz
  rw [foldedRow_neg_frequency,graphAction_neg_frequency,Complex.ofReal_neg,
    Pi.neg_apply,← hz.2]
  exact ⟨hz.1,by ring⟩

theorem WeightedInverse.flip (h : WeightedInverse ν α L k ζ C) :
    WeightedInverse ν α L (-k) (-ζ) C := by
  intro g
  obtain ⟨f,hf,hb,hu⟩ := h (-g)
  rw [norm_neg] at hb
  refine ⟨f,hf.flip.congr ?_ .rfl,hb,?_⟩
  · filter_upwards [Lp.coeFn_neg g] with z hz
    rw [Pi.neg_apply,hz,Pi.neg_apply,neg_neg]
  intro w hw
  have hh := hw.flip
  rw [neg_neg,neg_neg] at hh
  exact hu w (hh.congr (Lp.coeFn_neg g) .rfl)

variable [IsProbabilityMeasure (density φ)]

theorem Operators.equation (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hk : 0 < δ*n)
    (H : Operators (density φ) α L (δ*n)) (g f : FullGraph (density φ)) :
    GraphResolvent (density φ) α L (δ*n) ζ g f ↔ ζ • f - H.full s p.profile f = g := by
  have h : GraphResolvent (density φ) α L (δ*n) ζ (ζ • f - H.full s p.profile f : FullGraph
      (density φ)) f := by
    filter_upwards [H.full_ae ha hu s p hL hδ hper hk f,
      Lp.coeFn_sub (ζ • f) (H.full s p.profile f),Lp.coeFn_smul ζ f] with z hz he hf
    refine ⟨hz.1,?_⟩
    rw [he,Pi.sub_apply,hf,Pi.smul_apply,Complex.real_smul,hz.2]
  constructor
  · intro he
    apply Lp.ext
    filter_upwards [he,h] with z hz hw
    exact hw.2.symm.trans hz.2
  · rintro rfl
    exact h

theorem Operators.inverse (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hk : 0 < δ*n)
    (H : Operators (density φ) α L (δ*n)) (hC : 0 ≤ C) (h : ShiftBound H.generator ζ C) :
    WeightedInverse (density φ) α L (δ*n) ζ C := by
  intro g
  obtain ⟨f,hf,hb,hv⟩ := H.full_bound s p.profile h hC g
  exact ⟨f,(H.equation ha hu s p hL hδ hper hk g f).mpr hf,hb,
    fun w hw => hv w ((H.equation ha hu s p hL hδ hper hk g w).mp hw)⟩

theorem inverse_at_lattice (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hk : 0 < k)
    (he : δ*n = k) (H : Operators (density φ) α L k)
    (hC : 0 ≤ C) (h : ShiftBound H.generator ζ C) :
    WeightedInverse (density φ) α L k ζ C := by
  subst k
  exact H.inverse ha hu s p hL hδ hper hk hC h

end GsqgSingular.Riesz
