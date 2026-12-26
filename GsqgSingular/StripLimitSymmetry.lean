/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitSteps
public import GsqgSingular.FlowReflection

@[expose] public section

/-!
# Symmetry of the selected solution and the terminal traces

Evenness is required only of the approximating initial data. The
centered limit datum is even by smooth convergence. Uniqueness and
pointwise trace convergence propagate both symmetries to the endpoint.
-/

noncomputable section
open Set Filter
open scoped Topology NNReal
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit

variable {α S : ℝ} {f : ℕ → Smooth} {θ : ℕ → Path}

/-- The physical initial datum and a single trajectory, with no
reference to the auxiliary finite rows. -/
def SymmetricSingularity (α S : ℝ) : Prop :=
  ∃ f₀ : Field, BlowupAt α S f₀ ∧ Function.Even f₀ ∧
  ∃ (χ : Path) (v : Velocity) (z : Field) (M : ℝ) (A B : ℝ → ℝ),
    Maximal α f₀ χ v ∧ Diverges α χ S ∧
    (∀ t ∈ Icc 0 S, Function.Even (closeScalar S χ z t) ∧ Function.Odd (v t)) ∧
    VelocityTrace S v (Ioo 0 1) M B ∧
    ContDiff ℝ 1 z ∧ Periodic z ∧ TendstoUniformly χ z (𝓝[<] S) ∧
    TendstoUniformly (fun t => fderiv ℝ (χ t)) (fderiv ℝ z) (𝓝[<] S) ∧
    (∀ β ∈ Ioo 0 (α - 1), ∀ x y,
      dist (gradient z x) (gradient z y) ≤ A β * dist x y ^ β) ∧
    (∀ β ∈ Ioo 0 (α - 1), ∀ γ : ℝ, 0 ≤ γ → γ < β →
      SmoothTrace.SeminormLimit S γ (fun t => gradient (χ t)) (gradient z)) ∧
    (∀ x, z x ≤ z 0) ∧ ¬ CriticalAtZero α z ∧
    VelocityLaw α z (v S) ∧
    (∀ x, HasDerivWithinAt (fun t => closeScalar S χ z t x)
      (-(fderiv ℝ z x (v S x))) (Iic S) S) ∧
    (∀ W ∈ 𝓝 (0 : Point), ∀ L : ℝ≥0, ¬ LipschitzOnWith L (v S) W) ∧
    DivergesAtZero α S χ v ∧ Orders α S χ ∧ PhysicalOrders S v ∧
    FlatMaximum S χ ∧ (∀ t ∈ Ico 0 S, χ t 0 = f₀ 0) ∧ z 0 = f₀ 0 ∧ MatrixOrders S v

theorem SingularLimit.even (h : SingularLimit α S f θ) (ha : 1 < α) (hu : α ≤ 2)
    (hf : ∀ n, Function.Even (f n).val) : SymmetricSingularity α S := by
  obtain ⟨p,φ,_,hlim,hbl,χ,v,hm,hd,A,M,B,z,hv,hz,pz,h₀,h₁,hh,hsem,_,
    hmax,hcrit,hl,ht,hn,hlocal,ho,hphys,hflat,hvalue,hz'⟩ := h
  have hc (x : Point) : Tendsto (fun n => (f (φ n)).val x) atTop (𝓝 (p.val x)) :=
    (Schauder.continuous_value x).continuousAt.tendsto.comp hlim
  have he : Function.Even (center p.val) := by
    intro x
    have he' : p.val (-x) = p.val x := tendsto_nhds_unique (hc (-x))
      ((hc x).congr' (Eventually.of_forall fun n => (hf (φ n) x).symm))
    exact congrArg (· - mean p.val) he'
  refine ⟨center p.val,hbl,he,χ,v,z,M,A,B,hm,hd,?_,hv,hz,pz,h₀,h₁,hh,hsem,
    hmax,hcrit,hl,ht,hn,hlocal,ho,hphys,hflat,hvalue,hz'⟩
  have hS := hbl.2.1
  have hsym (t : ℝ) (ht : t ∈ Ico 0 S) (x : Point) :
      χ t (-x) = χ t x ∧ v t (-x) = -v t x := by
    obtain ⟨s,hts,hst⟩ := exists_between ht.2
    have hs := hm.solves s (ht.1.trans_lt hts)
      (((ENNReal.ofReal_lt_ofReal_iff hS).mpr hst).trans_eq hbl.2.2.1.symm)
    exact FlowReflection.symmetry ha hu hs he ⟨ht.1,hts.le⟩ x
  intro t h
  rcases h.2.eq_or_lt with heq|h'
  · subst t
    rw [show closeScalar S χ z S = z by simp [closeScalar]]
    constructor
    · intro x
      refine tendsto_nhds_unique (h₀.tendsto_at (-x)) ((h₀.tendsto_at x).congr' ?_)
      filter_upwards [Ico_mem_nhdsLT hS] with s hs
      exact (hsym s hs x).1.symm
    · intro x
      have hvel := hv.2.2.2.2.2.2.1
      refine tendsto_nhds_unique (hvel.tendsto_at (-x)) ((hvel.tendsto_at x).neg.congr' ?_)
      filter_upwards [Ico_mem_nhdsLT hS] with s hs
      exact (hsym s hs x).2.symm
  · rw [show closeScalar S χ z t = χ t from ite_eq_left h']
    exact ⟨fun x => (hsym t ⟨h.1,h'⟩ x).1, fun x => (hsym t ⟨h.1,h'⟩ x).2⟩

end GsqgSingular.StripLimit
