/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeRows
public import GsqgSingular.LateAnalyticBalance
public import GsqgSingular.LateAnalyticExact

@[expose] public section

/-!
# From the actual nonlinear operator to the physical primitive

Both the background and the total graph use the derivative scale λ
in the kernel series. The row equation and the source continue to use
the scale of the moving norm. The proof needs agreement of the two
physical graphs only on the closed bands.
-/

noncomputable section
open Set
open scoped ENNReal ComplexConjugate
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open LateGraph LateIteration

variable {P : Moving} {G : Grid} {K α ε Δ ν β l : ℝ} {m : ℕ}
    {hK : 0 ≤ K} {κ : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {s : P.Time}
    {z b Ψ Ψb : Field} {f v : P.Paths G K (domain ε) m}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

theorem plain_hermitian (S : Moving.Stretch P) (hf : Capped.Hermitian f) :
    Capped.Hermitian (S.toPlain f) := by
  intro j t y
  rw [S.coeff_toPlain,S.coeff_toPlain]
  exact hf j t y

theorem sum_hermitian (hf : Capped.Hermitian f) (hv : Capped.Hermitian v) :
    Capped.Hermitian (f+v) := by
  intro j t y
  rw [coeff_add,coeff_add,add_apply,add_apply,value_add,value_add,Pi.add_apply,
    Pi.add_apply,map_add,hf j t y,hv j t y]

theorem plain_eq (S : Moving.Stretch P) (u : P.Paths G K (domain ε) m) (s : P.Time) :
    Capped.field (S.toPlain u) s = Capped.field u s := by
  apply read_congr P.interval
  intro i
  rw [S.coeff_toPlain]

theorem plain_on (S : Moving.Stretch P)
    (h : ∀ x, ∀ y ∈ bands ε, b (x,y) = Capped.field f s (x,y)) :
    EqOn b (Capped.field (S.toPlain f) s) (univ ×ˢ domain ε) := by
  rw [plain_eq]
  rintro ⟨x,y⟩ hy
  exact h x y ((bands_eq_domain ε).symm ▸ hy.2)

variable (w : Propagator.StripProfile α ε φ) (hr : P.r₀ ≤ 1)
    (A : KernelData ε m) (B Bhat : C(P.Time,ℝ))
    {E₀ E₁ : P.Paths G K (domain ε) m → P.Paths G K (domain ε) m}

theorem trace_increment (hf : Capped.Hermitian f) (hv : Capped.Hermitian v)
    (hβ : β = ν * Bhat s) (he : LateAnalytic.Exterior s l ν E₀ E₁ f v Ψ Ψb)
    (hz : ∀ x, ∀ y ∈ bands ε, z (x,y) = Capped.field (f+v) s (x,y))
    (hb : ∀ x, ∀ y ∈ bands ε, b (x,y) = Capped.field f s (x,y)) :
    TraceDifference z b (LateAnalytic.increment w hr Bhat E₀ E₁ f v) s l ν β Ψ Ψb := by
  intro x y
  have hy : y.val ∈ bands ε := (bands_eq_domain ε).symm ▸ y.property
  rw [hz x y hy,hb x y hy,read_eq P.interval,read_eq P.interval,read_eq P.interval]
  exact LateAnalytic.increment_exact w hr Bhat hf hv hβ he x y

variable (S : Scheme P G (domain ε) m hK Δ)
    (hcut : S.cut = S.scale.operator A (Moving.shear w m B))
    (hN : S.N = LateAnalytic.nonlinear w hr S.scale A B Bhat E₀ E₁ f)
    (hq : A.q = fun y => (signedDensity φ y : ℂ)) (hκ : GraphKernel.Agrees κ A.α A.c A.χ)

include hcut hN hq hκ

theorem read_nonlinear
    (hf : Capped.Hermitian f) (hv : Capped.Hermitian v)
    (h₀ : ‖S.scale.toPlain f‖ ≤ 1/32) (h₁ : ‖S.scale.toPlain (f+v)‖ ≤ 1/32)
    (hlam : S.scale.lam s = l) (hν : ν ≠ 0) (hβ : β = ν * Bhat s)
    (he : LateAnalytic.Exterior s l ν E₀ E₁ f v Ψ Ψb)
    (hz : ∀ x, ∀ y ∈ bands ε, z (x,y) = Capped.field (f+v) s (x,y))
    (hb : ∀ x, ∀ y ∈ bands ε, b (x,y) = Capped.field f s (x,y)) :
    ReadsSource S v s κ (signedDensity φ) l ν β z b Ψ Ψb := by
  subst l
  have hH : S.potential v = S.scale.total A (f+v) - S.scale.total A f +
      LateAnalytic.increment w hr Bhat E₀ E₁ f v := by
    rw [Scheme.potential,hcut,hN]
    exact LateAnalytic.source_eq w hr S.scale A B Bhat E₀ E₁
      (by linarith only [h₀]) (by linarith only [h₁])
  have hi := trace_increment w hr Bhat hf hv hβ he hz hb
  intro x y hy
  exact bracket_increment P.interval w.bump A hq hκ S.scale.plain_le h₀ h₁
    (plain_hermitian _ hf) (plain_hermitian _ (sum_hermitian hf hv))
    (plain_on S.scale hz) (plain_on S.scale hb)
    (D := S.scale.total A (f+v)) (D₀ := S.scale.total A f)
    (fun i => by rw [S.scale.coeff_total]) (fun i => by rw [S.scale.coeff_total]) hi hH hν
    x ⟨y,bands_eq_domain ε ▸ hy⟩

/-- The initial residual and each update are equalities of actual
physical potentials at each point of the central cell. -/
theorem nonlinear_rows (r : Row P G K (domain ε) m) {N : ℕ} {C c : ℝ}
    {Z : ℕ → Field} {D : Field}
    (hinit : SeedEquation S r)
    (hη : ∀ i < N, CutBound G Δ (i+1) m K P.base C c)
    (hf : Capped.Hermitian f)
    (hv : ∀ i ≤ N, Capped.Hermitian (S.run r i).v)
    (h₀ : ‖S.scale.toPlain f‖ ≤ 1/32)
    (h₁ : ∀ i ≤ N, ‖S.scale.toPlain (f + (S.run r i).v)‖ ≤ 1/32)
    (hlam : S.scale.lam s = l) (hν : ν ≠ 0) (hβ : β = ν * Bhat s)
    (he : ∀ i ≤ N, LateAnalytic.Exterior s l ν E₀ E₁ f (S.run r i).v Ψ Ψb)
    (hz : ∀ i ≤ N, ∀ x, ∀ y ∈ bands ε,
      Z i (x,y) = Capped.field (f + (S.run r i).v) s (x,y))
    (hb : ∀ x, ∀ y ∈ bands ε, b (x,y) = Capped.field f s (x,y))
    (hD : ∀ x, ∀ y ∈ bands ε, D (x,y) = ν * Capped.field r.d s (x,y))
    (R : ℝ) :
    (∀ x, |x| ≤ R → ∀ y ∈ bands ε, Capped.field (S.run r 0).f s (x,y) =
      LateProfile.Primitive.error κ (signedDensity φ) l ν β (Z 0) b Ψ Ψb D (x,y)) ∧
    (∀ i < N, ∀ x, |x| ≤ R → ∀ y ∈ bands ε, Capped.field (S.run r (i+1)).f s (x,y) =
      LateProfile.Primitive.source κ (signedDensity φ) l ν β (Z (i+1)) b Ψ Ψb (x,y) -
      LateProfile.Primitive.source κ (signedDensity φ) l ν β (Z i) b Ψ Ψb (x,y) -
      eta G Δ (i+1) x * linearValue S r i s (x,y)) := by
  refine read_rows S r hinit hlam hν hη (Z := Z) ?_ hD R
  intro i hi
  exact read_nonlinear w hr A B Bhat S hcut hN hq hκ hf (hv i hi) h₀ (h₁ i hi)
    hlam hν hβ (he i hi) (hz i hi) hb

end GsqgSingular.GraphLevel.Lattice
