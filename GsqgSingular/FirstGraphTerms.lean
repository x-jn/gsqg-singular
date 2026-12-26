/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphAtoms

@[expose] public section

/-!
# Symmetry of each coefficient and of the exact source

The argument applies to each degree on the whole first lattice.
Passing to the nonlinear response uses convergence in the original
Banach space and closedness of the parity constraints.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000
open Set MeasureTheory
open scoped ComplexConjugate
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.Capped (Grid)
open GraphLevel GraphLevel.ErrorMode

variable (p : Scale) {G : Grid} {ε : ℝ} {M : ℕ}
    {ι : Type*} [Fintype ι]

theorem coefficient_symmetry {u : ι → p.Layer G ε M}
    (hu : ∀ i, u i ∈ p.symmetric (-1) G ε M)
    {v : p.Layer G ε M} {F : (ι → ℝ) → C(p.J,Jet (domain ε) M)}
    (hi : Integrable F (GraphKernel.frequencies ι G.measure))
    (ht : Tests (GraphKernel.frequencies ι G.measure) (fun k => ∑ j, k j) F G.measure (coeff v))
    (K : ℝ → (ι → ℝ) → (ι → ℝ → ℂ) → ℝ → ℂ)
    (hK : ∀ (k : ι → ℤ) t (y : domain ε), value 0 (F (fun j => G.freq (k j)) t) y =
      K (p.W.ω t) (fun j => G.freq (k j)) (fun j => value 0 (p.raw (u j) (k j) t)) y)
    (hC : ∀ ω (k : ι → ℝ) (g : ι → ℝ → ℂ) y, K ω (-k) (fun i t => conj (g i t)) y = conj (K ω k g y))
    (hR : ∀ ω (k : ι → ℝ) (g : ι → ℝ → ℂ) y, K ω (-k) (fun i => GraphKernel.oddInput (g i)) (-y) = K ω k g y) :
    v ∈ p.symmetric 1 G ε M := by
  have he (k : ι → ℤ) : (fun j => G.freq ((-k) j)) = -(fun j => G.freq (k j)) :=
    funext fun j => G.freq_neg _
  apply p.symmetric_sum (F := fun k => F (fun j => G.freq (k j)))
    (fun i => atom_sum (G := G) hi ht i)
  · intro k t y
    rw [hK,hK,he,(p.symmetric_inputs hu k t).1,hC]
  · intro k t y
    rw [hK (-k) t ⟨-y.val,domain_reflect y.property⟩,hK k t y,he,
      (p.symmetric_inputs hu k t).2]
    exact hR _ _ _ _

variable {D : Family ε M} (R : D.TorusResponse p.W G.measure)
    {q : ℝ → ℝ}

theorem plane_term (hq : D.q = fun y => (q y : ℂ))
    (hodd : Function.Odd q) (hχ : Function.Even D.χ)
    (n : ℕ) (u : Fin (n+2) → p.Layer G ε M)
    (hu : ∀ i, u i ∈ p.symmetric (-1) G ε M) :
    R.plane.p (n+2) u ∈ p.symmetric 1 G ε M := by
  obtain ⟨hi,ht⟩ := R.plane.nonlinear.coefficient n u
  refine p.coefficient_symmetry hu hi ht
    (GraphKernel.mode D.α D.c D.χ (fun t => (q t : ℂ))) ?_
    (line_mode_conj _ _ _ _) (line_mode_reflect hχ hodd _ _)
  intro k t y
  rw [value,Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le _),← hq]
  exact (D.toKernelData.tuple (p.W.ω_pos t).le (fun j => G.freq (k j))
    (fun i => p.raw (u i) (k i) t)).output_apply y

theorem periodic_term (hq : D.q = fun y => (q y : ℂ))
    (hodd : Function.Odd q)
    (n : ℕ) (u : Fin (n+1) → p.Layer G ε M)
    (hu : ∀ i, u i ∈ p.symmetric (-1) G ε M) :
    R.series (n+1) u ∈ p.symmetric 1 G ε M := by
  obtain ⟨hi,ht⟩ := R.correction.coefficient n u
  refine p.coefficient_symmetry hu hi ht
    (ErrorMode.mode D.α D.L D.δ (fun t => (q t : ℂ))) ?_
    (periodic_mode_conj _ _ _ _) (periodic_mode_reflect hodd _ _ _)
  intro k t y
  rw [value,Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le _),← hq]
  exact ErrorMode.output_apply (D.tuple (p.W.ω_pos t).le (fun j => G.freq (k j))
    (fun i => p.raw (u i) (k i) t)) D.period y

theorem even_sum {f : ℕ → p.Layer G ε M} {u : p.Layer G ε M}
    (h : HasSum f u) (hm : ∀ n, f n ∈ p.symmetric 1 G ε M) :
    u ∈ p.symmetric 1 G ε M := by
  refine (p.symmetric_closed (G := G) (ε := ε) (M := M) (c := 1)).mem_of_tendsto h (Filter.Eventually.of_forall fun s => ?_)
  change (∑ i ∈ s, f i) ∈ p.symmetric 1 G ε M
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact p.symmetric_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact p.symmetric_add (hm _) ih

theorem plane_even (hq : D.q = fun y => (q y : ℂ))
    (hodd : Function.Odd q) (hχ : Function.Even D.χ)
    {u : p.Layer G ε M} (hu : u ∈ p.symmetric (-1) G ε M) (hn : 8 * ‖u‖ < 1) :
    R.plane.p.sum u ∈ p.symmetric 1 G ε M := by
  apply p.even_sum (R.plane.p.hasSum (x := u) (by
    rw [Metric.mem_eball,edist_zero_right]
    exact R.plane.nonlinear.bounds.in_radius hn))
  intro n
  match n with
  | 0 => rw [R.plane.nonlinear.zero]; exact p.symmetric_zero
  | 1 => rw [R.plane.nonlinear.one]; exact p.symmetric_zero
  | n+2 => exact p.plane_term R hq hodd hχ n _ (fun _ => hu)

theorem periodic_even (hq : D.q = fun y => (q y : ℂ))
    (hodd : Function.Odd q)
    {u : p.Layer G ε M} (hu : u ∈ p.symmetric (-1) G ε M) (hn : 8 * ‖u‖ < 1) :
    R.series.sum u ∈ p.symmetric 1 G ε M := by
  apply p.even_sum (R.series.hasSum (x := u) (by
    rw [Metric.mem_eball,edist_zero_right]
    exact R.correction.bounds.in_radius hn))
  intro n
  match n with
  | 0 => rw [R.correction.zero]; exact p.symmetric_zero
  | n+1 => exact p.periodic_term R hq hodd n _ (fun _ => hu)

/-- Exact source of the potential for a Hermitian odd graph. -/
theorem source_even (hq : D.q = fun y => (q y : ℂ))
    (hodd : Function.Odd q) (hχ : Function.Even D.χ)
    {w z g e : p.Layer G ε M} (hw : w ∈ p.symmetric (-1) G ε M)
    (hz : z ∈ p.symmetric (-1) G ε M)
    (hg : g ∈ p.symmetric 1 G ε M) (he : e ∈ p.symmetric 1 G ε M)
    (hn : 8 * ‖w‖ < 1) (hn' : 8 * ‖w+z‖ < 1) :
    R.source w z g e ∈ p.symmetric 1 G ε M := by
  have hu := p.symmetric_add hw hz
  have h₀ := p.plane_even R hq hodd hχ hw hn
  have h₁ := p.plane_even R hq hodd hχ hu hn'
  have h₂ := p.periodic_even R hq hodd hu hn'
  exact p.symmetric_project (p.symmetric_add (p.symmetric_add
    (p.symmetric_add (p.symmetric_sub h₁ h₀) h₂) hg) he)

end GsqgSingular.FirstGraph.Scale
