/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeAnalytic
public import GsqgSingular.LateProfileSheet
public import GsqgSingular.LateIterationResidual

@[expose] public section

/-!
# The two source equalities in the finite physical graph equation

The primitive and its rate are evaluated in the true clock. The identity
relating the differentiated primitive to the perturbation is required on
the lattice, before reconstruction.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open LateGraph LateIteration
open LateProfile.Lattice (sheet rate)

variable {P : Moving} {G : Grid} {K α ε Δ l β t : ℝ} {m : ℕ}
    {hK : 0 ≤ K} {κ : ℝ → ℝ → ℝ} {φ σ ν : ℝ → ℝ}
    {b : Event → ℝ} {Ψ Ψb Ψper : Field} {f : P.Paths G K (domain ε) m}

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000

theorem seed_iff (S : Scheme P G (domain ε) m hK Δ) (r : Row P G K (domain ε) m) :
    SeedEquation S r ↔ S.residual r = r.f := eq_comm

theorem seed_initial (S : Scheme P G (domain ε) m hK Δ)
    (u v d : P.Paths G K (domain ε) m) :
    SeedEquation S (S.initial u v d) := rfl

/-- A repeated exterior potential is only needed while evaluating
its lattice representation. On the central cell the physical source
uses the single packet. -/
theorem source_cell {x : ℝ} (h : ∀ y, Ψper (x/l,y) = Ψ (x/l,y))
    (κ : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (v β : ℝ) (z b Ψb : Field) (y : ℝ) :
    LateProfile.Primitive.source κ p l v β z b Ψper Ψb (x,y) =
      LateProfile.Primitive.source κ p l v β z b Ψ Ψb (x,y) := by
  unfold LateProfile.Primitive.source bracket
  rw [h]

theorem error_cell {x : ℝ} (h : ∀ y, Ψper (x/l,y) = Ψ (x/l,y))
    (κ : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (v β : ℝ) (z b Ψb D : Field) (y : ℝ) :
    LateProfile.Primitive.error κ p l v β z b Ψper Ψb D (x,y) =
      LateProfile.Primitive.error κ p l v β z b Ψ Ψb D (x,y) := by
  unfold LateProfile.Primitive.error
  rw [Pi.sub_apply,Pi.sub_apply,source_cell h]

theorem sheet_rows (w : Propagator.StripProfile α ε φ) (hr : P.r₀ ≤ 1)
    (A : KernelData ε m) (B Bhat : C(P.Time,ℝ))
    {E₀ E₁ : P.Paths G K (domain ε) m → P.Paths G K (domain ε) m}
    (S : Scheme P G (domain ε) m hK Δ)
    (hcut : S.cut = S.scale.operator A (Moving.shear w m B))
    (hN : S.N = LateAnalytic.nonlinear w hr S.scale A B Bhat E₀ E₁ f)
    (hq : A.q = fun y => (signedDensity φ y : ℂ)) (hκ : GraphKernel.Agrees κ A.α A.c A.χ)
    (r : Row P G K (domain ε) m) {N : ℕ} {C c : ℝ}
    (hinit : S.residual r = r.f)
    (hη : ∀ i < N, CutBound G Δ (i+1) m K P.base C c)
    (hf : Capped.Hermitian f)
    (hv : ∀ i ≤ N, Capped.Hermitian (S.run r i).v)
    (h₀ : ‖S.scale.toPlain f‖ ≤ 1/32)
    (h₁ : ∀ i ≤ N, ‖S.scale.toPlain (f + (S.run r i).v)‖ ≤ 1/32)
    (hs : σ t ∈ Icc P.a 0)
    (hlam : S.scale.lam ⟨σ t,hs⟩ = l) (hν : ν t ≠ 0) (hβ : β = ν t * Bhat ⟨σ t,hs⟩)
    (he : ∀ i ≤ N, LateAnalytic.Exterior ⟨σ t,hs⟩ l (ν t) E₀ E₁ f (S.run r i).v Ψper Ψb)
    (hx : ∀ i ≤ N, ∀ j, LateGraph.symbol (G.freq j) • coeff (S.run r i).u j =
      coeff (S.run r i).v j)
    (hb : ∀ x, ∀ y ∈ bands ε, b ((t,x),y) = Capped.field f ⟨σ t,hs⟩ (x,y))
    (R : ℝ) (hΨ : ∀ x, |x| ≤ R → ∀ y, Ψper (x/l,y) = Ψ (x/l,y)) :
    let s : P.Time := ⟨σ t,hs⟩
    let U := fun i => sheet σ (S.run r i).u
    let Z := fun i => slice (LateProfile.Primitive.graph b (U i)) t
    let D := slice (rate σ ν (S.run r 0).d) t
    (∀ x, |x| ≤ R → ∀ y ∈ bands ε, Capped.field (S.run r 0).f s (x,y) =
      LateProfile.Primitive.error κ (signedDensity φ) l (ν t) β (Z 0) (slice b t) Ψ Ψb D (x,y)) ∧
    (∀ i < N, ∀ x, |x| ≤ R → ∀ y ∈ bands ε, Capped.field (S.run r (i+1)).f s (x,y) =
      LateProfile.Primitive.source κ (signedDensity φ) l (ν t) β (Z (i+1)) (slice b t) Ψ Ψb (x,y) -
      LateProfile.Primitive.source κ (signedDensity φ) l (ν t) β (Z i) (slice b t) Ψ Ψb (x,y) -
      eta G Δ (i+1) x * linearValue S r i s (x,y)) := by
  intro s U Z D
  have hz (i : ℕ) (hi : i ≤ N) (x : ℝ) (y : ℝ) (hy : y ∈ bands ε) :
      Z i (x,y) = Capped.field (f + (S.run r i).v) s (x,y) :=
    LateProfile.Lattice.graph_eq A.order hs (hx i hi) hb x hy
  have hd (x y : ℝ) (_ : y ∈ bands ε) : D (x,y) = ν t * Capped.field r.d s (x,y) := by
    change ν t * sheet σ (S.run r 0).d ((t,x),y) = _
    rw [S.start,LateProfile.Lattice.sheet_eq _ hs]
  have h := nonlinear_rows w hr A B Bhat S hcut hN hq hκ r (Z := Z) (D := D) (b := slice b t)
    ((seed_iff S r).mpr hinit) hη hf hv h₀ h₁ hlam hν hβ he hz hb hd R
  constructor
  · intro x hx' y hy
    exact (h.1 x hx' y hy).trans (error_cell (hΨ x hx') _ _ _ _ _ _ _ _ _)
  · intro i hi x hx' y hy
    rw [h.2 i hi x hx' y hy,source_cell (hΨ x hx'),source_cell (hΨ x hx')]

end GsqgSingular.GraphLevel.Lattice
