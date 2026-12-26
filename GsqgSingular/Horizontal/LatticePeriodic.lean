/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeReal
public import GsqgSingular.Horizontal.LatticeLinear
public import GsqgSingular.GraphLevelModeLinear

@[expose] public section

/-!
# The periodic graph as a single expansion on the lattice

Adding the correction to the full kernel at the level of the symbols
gives one expansion. The weighted remainder, frequency projections and
degree-tail estimates then apply to the true periodic response.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet GraphLevel
open GraphLevel.ErrorMode (periodicShear periodicBlockIntegral)

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {U : ι → Weights T}
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {a b c ε : ℝ}

def Family.plus (F H : Family G U W E m) : Family G U W E m where
  symbol k := F.symbol k + H.symbol k
  cost := F.cost + H.cost
  nonneg := add_nonneg F.nonneg H.nonneg
  radius := F.radius
  time := F.time
  bound k v t := by
    rw [add_mul]
    exact (A_add (W.ω_pos t).le _ _ _).trans (add_le_add (F.bound k v t) (H.bound k v t))

theorem Family.plus_apply (F H : Family G U W E m) (u : ∀ i, Space G K (U i) E m) :
    (F.plus H).operator K u = F.operator K u + H.operator K u := by
  have hs := (F.plus H).hasSum u
  have ht := (F.hasSum u).add (H.hasSum u)
  have he : (F.plus H).term u = F.term u + H.term u := by
    funext k
    simp only [term, plus, add_apply, map_add, Pi.add_apply]
  rw [he] at hs
  exact hs.unique ht

namespace Expansion
variable (F : Expansion G W E m b a) (H : Expansion G W E m c a)

def plus : Expansion G W E m (b+c) a where
  family n := (F.family n).plus (H.family n)
  B_nonneg := add_nonneg F.B_nonneg H.B_nonneg
  A_nonneg := F.A_nonneg
  bound n := by
    rw [add_mul,add_mul]
    exact add_le_add (F.bound n) (H.bound n)

theorem plus_sum {u : Space G K W E m} (hu : a*‖u‖ < 1) :
    ((F.plus H).series K).sum u = (F.series K).sum u + (H.series K).sum u := by
  have hs := (F.plus H).hasSum hu
  simp only [plus,Family.plus_apply] at hs
  exact hs.unique ((F.hasSum hu).add (H.hasSum hu))

theorem plus_linear (u : Space G K W E m) :
    fderiv ℂ ((F.plus H).series K).sum 0 u =
      fderiv ℂ (F.series K).sum 0 u + fderiv ℂ (H.series K).sum 0 u := by
  rw [derivative_zero, derivative_zero, derivative_zero]
  exact Family.plus_apply _ _ _

omit [CompactSpace T] in
theorem Local.plus {F : Expansion G W E m b a} {H : Expansion G W E m c a}
    (h : F.Local) (h' : H.Local) : (F.plus H).Local := by
  intro n k v z t he
  exact congrArg₂ (· + ·) (h n k v z t he) (h' n k v z t he)

end Expansion

variable [FirstCountableTopology T] (D : ErrorMode.Family ε m) (hw : ∀ t, W.w t ≤ 1)

def periodicGraph (G : Grid) (W : Weights T) (D : ErrorMode.Family ε m)
    (hw : ∀ t, W.w t ≤ 1) :
    Expansion G W (domain ε) m (D.toKernelData.full.cost + D.operatorCost) 8 :=
  (graph G W D.toKernelData.full hw).plus (correction G W D hw)

omit [CompactSpace T] in
theorem periodic_local (G : Grid) : (periodicGraph G W D hw).Local :=
  (graph_local G W D.toKernelData.full hw).plus (correction_local G W hw D)

theorem correction_linear_mode (u : Space G K W (domain ε) m) (j : ℤ) (t : T) (y : domain ε) :
    coord (domain ε) m 0 (coeff (fderiv ℂ ((correction G W D hw).series K).sum 0 u) j t) y =
      ErrorMode.mode D.α D.L D.δ D.q (W.ω t) (fun _ : Fin 1 => G.freq j)
        (fun _ => value 0 (coeff u j t)) y := by
  rw [Expansion.linear_coeff]
  exact ErrorMode.output_apply (D.tuple (W.ω_pos t).le (fun _ : Fin 1 => G.freq j)
    (fun _ => coeff u j t)) D.period y

theorem periodic_frozen {φ : ℝ → ℝ} (hφ : Band.Bump ε φ)
    (hc : D.c = GraphKernel.greenConstant D.α) (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (u : Space G K W (domain ε) m) (j : ℤ) (t : T) (y : domain ε) :
    let a := value 0 (coeff u j t)
    let b := fun z => (signedDensity φ z : ℂ) * a z
    coord (domain ε) m 0
      (coeff (fderiv ℂ ((periodicGraph G W D hw).series K).sum 0 u) j t) y =
      -periodicShear D.α D.L D.δ φ y * a y +
        periodicBlockIntegral D.α D.L D.δ (W.ω t * G.freq j) y b := by
  intro a b
  rw [periodicGraph, Expansion.plus_linear, coeff_add, add_apply, map_add, add_apply,
    graph_linear_mode, correction_linear_mode]
  have hc' : D.toKernelData.full.c = GraphKernel.greenConstant D.α := hc
  have hq' : D.toKernelData.full.q = fun y => (signedDensity φ y : ℂ) := hq
  rw [hc', hq', hq]
  exact (ErrorMode.periodic_linear D.period hφ D.upper y.property (W.ω t)
    (fun _ : Fin 1 => G.freq j) (fun _ => value 0 (coeff u j t))
    (GraphKernel.value_measurable _ _) (fun _ => value_le _ _ _)).2

set_option maxHeartbeats 1400000 in
/-- The complete expansion realizes the actual periodic increment and
its difference from the full-plane graph has the small-periodic bound. -/
theorem periodic_pair (G : Grid) (K : ℝ≥0∞) {q : ℝ → ℝ}
    (hc : D.c = GraphKernel.greenConstant D.α) (hq : D.q = fun y => (q y : ℂ)) :
    PeriodicPair D.α D.L D.δ q (ErrorMode.Family.lipschitzCost m D.α D.Q (1/32))
      ((graph G W D.toKernelData.full hw).series K).sum ((periodicGraph G W D hw).series K).sum := by
  let F := graph G W D.toKernelData.full hw
  let H := periodicGraph G W D hw
  have he (u : Space G K W (domain ε) m) (hu : ‖u‖ ≤ 1/32) :
      (H.series K).sum u = (F.series K).sum u + ((correction G W D hw).series K).sum u :=
    F.plus_sum (correction G W D hw) (by linarith)
  refine ⟨?_,?_,?_⟩
  · intro u hu
    exact ⟨F.analytic (by linarith),H.analytic (by linarith)⟩
  · intro u hu hs t x hx
    have hκ : GraphKernel.Agrees (Riesz.G D.α) D.α D.c (fun _ => 1) := by
      rw [hc]
      exact GraphKernel.agrees_full _ _
    have hF := graph_physical D.toKernelData.full (q := q) hq hκ hw hu
      (field_measurable u t) (hs.represents t) x hx
    have hE := correction_physical D hq hw hu (field_measurable u t) (hs.represents t) x hx
    refine ⟨hF,?_⟩
    rw [he u hu,map_add]
    refine (congrArg₂ (· + ·) hF hE).trans ?_
    simp only [ErrorMode.errorPotential,Complex.ofReal_sub]
    ring
  · intro u v hu hv s σ
    rw [he u hu,he v hv,add_sub_cancel_left,add_sub_cancel_left]
    exact periodic_weighted hw D σ s (by norm_num) hu hv

end GsqgSingular.Horizontal.Capped
