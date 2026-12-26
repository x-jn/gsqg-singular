/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeSlice
public import GsqgSingular.GraphLevelResponseEquation
public import GsqgSingular.Horizontal.LatticeTime

@[expose] public section

/-!
# The physical source after subtraction of the slow equation

Each Green potential uses the full profile. The common flat value
cancels exactly. The exterior trace enters as a difference, so the old
potential itself need not belong to the weighted path space.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {a ε l ν β : ℝ} {m : ℕ} {G : Grid} {K J : ℝ≥0∞}
    {V W : Weights (Window a)} {κ : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {f z Ψ Ψb : Field} {s : Window a}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

theorem read_eq (ha : a ≤ 0) (u : Space G K W (domain ε) m)
    (s : Window a) (x y : ℝ) :
    Capped.field u s (x,y) = graph ha u ((s,x),y) :=
  congrFun (slice_eq ha u s).symm (x,y)

theorem read_add (ha : a ≤ 0) (u v : Space G K W (domain ε) m)
    (s : Window a) (x y : ℝ) :
    Capped.field (u+v) s (x,y) = Capped.field u s (x,y) + Capped.field v s (x,y) := by
  rw [read_eq ha,read_eq ha,read_eq ha,graph_add]

theorem read_sub (ha : a ≤ 0) (u v : Space G K W (domain ε) m)
    (s : Window a) (x y : ℝ) :
    Capped.field (u-v) s (x,y) = Capped.field u s (x,y) - Capped.field v s (x,y) := by
  rw [eq_sub_iff_add_eq,← read_add ha,sub_add_cancel]

theorem read_congr (ha : a ≤ 0) {u : Space G K W (domain ε) m}
    {v : Space G J V (domain ε) m} (h : ∀ i, coeff u i s = coeff v i s) :
    Capped.field u s = Capped.field v s := by
  funext p
  exact (read_eq ha u s p.1 p.2).trans ((graph_congr ha h p.1 p.2).trans
    (read_eq ha v s p.1 p.2).symm)

theorem read_clock (ha : a ≤ 0) (u : Space G K W (domain ε) m)
    (σ : C(Window a,ℂ)) (hs : σ s = (l:ℂ)) (x : ℝ) (y : domain ε) :
    Capped.field ((clock G K W (domain ε) m σ).map u) s (x,y) =
      l * Capped.field u s (x,y) := by
  rw [read_eq ha,read_eq ha,← graph_smul]
  apply graph_congr
  intro i
  rw [clock_coeff,coeff_smul,smul_apply,hs]

theorem read_reciprocal (ha : a ≤ 0) (u : Space G K W (domain ε) m)
    (σ : C(Window a,ℝ)) (hσ : ∀ t, 0 < σ t) (s : Window a) (x : ℝ) (y : domain ε) :
    Capped.field ((clock G K W (domain ε) m (reciprocal σ hσ)).map u) s (x,y) =
      (σ s)⁻¹ * Capped.field u s (x,y) :=
  read_clock ha u (reciprocal σ hσ) (s := s) (l := (σ s)⁻¹)
    (Complex.ofReal_inv _).symm x y

theorem read_series (ha : a ≤ 0) (hφ : Band.Bump ε φ) (A : KernelData ε m)
    (hq : A.q = fun y => (signedDensity φ y : ℂ)) (hκ : GraphKernel.Agrees κ A.α A.c A.χ)
    (hw : ∀ t, V.w t ≤ 1) {v : Space G J V (domain ε) m}
    (hv : ‖v‖ ≤ 1/32) (hr : Capped.Hermitian v)
    (he : EqOn z (Capped.field v s) (univ ×ˢ domain ε))
    {D : Space G K W (domain ε) m}
    (hd : ∀ i, coeff D i s = coeff (((Capped.graph G V A hw).series J).sum v) i s)
    (x : ℝ) (y : domain ε) :
    Capped.field D s (x,y) = graphPotential κ (V.ω s) (signedDensity φ) z (x,y) -
      graphPotential κ (V.ω s) (signedDensity φ) 0 (x,y) := by
  rw [read_congr ha hd,read_eq ha,graph_series ha A hq hκ hw hv hr,
    slice_eq,ErrorMode.graph_congr hφ he κ _ x y.property]

def TraceDifference (z b : Field) (B : Space G K W (domain ε) m) (s : Window a)
    (l ν β : ℝ) (Ψ Ψb : Field) : Prop :=
  ∀ x (y : domain ε), -(β/2) * (y.val + z (x,y))^2 + Ψ (x/l,y.val + z (x,y)) -
    (-(β/2) * (y.val + b (x,y))^2 + Ψb (x/l,y.val + b (x,y))) =
      ν * Capped.field B s (x,y)

theorem bracket_increment (ha : a ≤ 0) (hφ : Band.Bump ε φ) (A : KernelData ε m)
    (hq : A.q = fun y => (signedDensity φ y : ℂ)) (hκ : GraphKernel.Agrees κ A.α A.c A.χ)
    (hw : ∀ t, V.w t ≤ 1) {b v : Space G J V (domain ε) m}
    (hb : ‖b‖ ≤ 1/32) (hv : ‖v‖ ≤ 1/32)
    (hrb : Capped.Hermitian b) (hrv : Capped.Hermitian v)
    (he : EqOn z (Capped.field v s) (univ ×ˢ domain ε))
    (he' : EqOn f (Capped.field b s) (univ ×ˢ domain ε))
    {D D₀ B H : Space G K W (domain ε) m}
    (hd : ∀ i, coeff D i s = coeff (((Capped.graph G V A hw).series J).sum v) i s)
    (hd' : ∀ i, coeff D₀ i s = coeff (((Capped.graph G V A hw).series J).sum b) i s)
    (hinc : TraceDifference z f B s (V.ω s) ν β Ψ Ψb)
    (hH : H = D - D₀ + B) (hν : ν ≠ 0) (x : ℝ) (y : domain ε) :
    Capped.field H s (x,y) = ν⁻¹ * (bracket κ (signedDensity φ) (V.ω s) ν β z Ψ y x -
      bracket κ (signedDensity φ) (V.ω s) ν β f Ψb y x) := by
  rw [hH,read_add ha,read_sub ha,read_series ha hφ A hq hκ hw hv hrv he hd,
    read_series ha hφ A hq hκ hw hb hrb he' hd']
  apply mul_left_cancel₀ hν
  rw [mul_inv_cancel_left₀ hν,mul_add,← hinc x y]
  unfold bracket
  ring

end GsqgSingular.GraphLevel.Lattice
