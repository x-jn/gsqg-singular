/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphBracket
public import GsqgSingular.Horizontal.LatticeInverse

@[expose] public section

/-!
# Uniqueness from the physical equation on the bands

The Fourier inverse and uniqueness of the closed-band jet imply that
a graph determines the entire weighted path. A real odd graph in the
ball solving the physical equation therefore solves the fixed point
equation too. This permits comparison at different vertical orders.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphLevel (bracket GraphEquation Event slice)

variable {T ε r a B : ℝ} {C : Clock T} {G : Grid} {m : ℕ}
    {κ : ℝ → ℝ → ℝ} {q : ℝ → ℝ} {Ψ : Time T → Field} {β ν : Scalar T}
    {D : KernelData ε m} {V : Rows C G ε m} {u v : C.Paths G (domain ε) m}

theorem evaluation_ext (he : 0 < ε) (hu : ε ≤ 1/10)
    (h : ∀ t x (y : domain ε),
      evaluation G C.weights m x t y u = evaluation G C.weights m x t y v) : u = v :=
  Capped.ext_synth fun x t => coord_zero_injective _ _ (domain_geometry he hu).1
    (domain_geometry he hu).2 (ContinuousMap.ext fun y => h t x y)

theorem graphPath_ext (he : 0 < ε) (hu : ε ≤ 1/10) (ho : RealOdd u) (ho' : RealOdd v)
    (h : ∀ t : Time T, ∀ x (y : domain ε),
      graphPath u ((t,x),y) = graphPath v ((t,x),y)) : u = v := by
  refine evaluation_ext he hu fun t x y => Complex.ext ?_ ?_
  · have hx := h t x y
    change plane u (C.clip t) (x,y) = plane v (C.clip t) (x,y) at hx
    rwa [clip_val, plane_mem u _ _ y.property, plane_mem v _ _ y.property] at hx
  · exact (ho t x y).1.trans (ho' t x y).1.symm

def fullScale (C : Clock T) (s : ℝ) := C.scale (C.clip s)

@[simp] theorem fullScale_val (C : Clock T) (t : Time T) :
    C.fullScale t = C.scale t := by rw [fullScale,clip_val]

def PhysicalEquation (κ : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (ν β : Scalar T) (Ψ : Time T → Field)
    (u : C.Paths G (domain ε) m) :=
  ∀ t : Time T, GraphEquation (Icc 0 T) ε κ q C.fullScale (graphPath u) t (ν t) (β t) (Ψ t)


namespace Budget
variable (h : Budget D (complexify ν) V r a B)
    (hk : Kernel D κ q) (hm : V.Models β Ψ)
include h hk hm

theorem physical : PhysicalEquation κ q ν β Ψ h.solution :=
  fun t => h.equation hk hm t (C.fullScale_val t)

theorem fixed_of_physical (hu : ‖u‖ ≤ r) (ho : RealOdd u)
    (h₀ : ∀ x y, graphPath u ((0,x),y) = 0) (he : PhysicalEquation κ q ν β Ψ u) :
    iterate D (complexify ν) V u = u := by
  let P := increment D (complexify ν) V
  let v := step V.force P u
  have hov : RealOdd v := by
    refine realOdd_step fun t => ?_
    refine ⟨fun X y => bracket κ q (C.scale t) (ν t) (β t) (plane u t) (Ψ t)
      y (C.scale t * X), ?_, bracket_dx hk hm h.distorted hu ho ν t⟩
    exact fun X y => bracket_even hk (hm.even t) (ho.plane_odd t) X y
  refine graphPath_ext D.small D.upper hov ho fun t x y => ?_
  let g := fun w : C.Paths G (domain ε) m => fun s : Time T => plane w s (x,y)
  have hd₁ (s : Time T) : HasDerivWithinAt (fun l => g v (C.clip l))
      (speed V.force (P u) s x y).re (Icc 0 T) s.val := by
    have hd := eval_dt V.force u P x s y
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ hd).congr_of_mem
      (fun l _ => ?_) s.property
    exact plane_mem v (C.clip l) x y.property
  have hd₂ (s : Time T) : HasDerivWithinAt (fun l => g u (C.clip l))
      (speed V.force (P u) s x y).re (Icc 0 T) s.val := by
    have ht := he s x y ((bands_eq_domain ε).symm ▸ y.property)
    rw [fullScale_val, slice_eq,
      (bracket_deriv hk hm h.distorted hu ho ν s x y).deriv,
      mul_div_cancel₀ _ (C.pos s).ne'] at ht
    exact ht

  have hzero : g v C.start = g u C.start := by
    have h₁ : g v C.start = 0 := by
      unfold g
      rw [plane_mem v C.start x y.property]
      exact congrArg Complex.re (step_initial V.force u P x y)
    have h₂ := h₀ x y
    change plane u (C.clip 0) (x,y) = 0 at h₂
    rw [C.clip_eq (left_mem_Icc.mpr C.time.le)] at h₂
    exact h₁.trans h₂.symm
  have heq := constant_time C (f := fun s => g v s - g u s)
    (fun s => ((hd₁ s).sub (hd₂ s)).congr_deriv (sub_self _)) t
  rw [hzero, sub_self] at heq
  change g v (C.clip t) = g u (C.clip t)
  rw [clip_val]
  exact sub_eq_zero.mp heq

theorem unique_physical (hu : ‖u‖ ≤ r) (ho : RealOdd u)
    (h₀ : ∀ x y, graphPath u ((0,x),y) = 0) (he : PhysicalEquation κ q ν β Ψ u) :
    u = h.solution :=
  h.contract.unique hu h.solves.small (h.fixed_of_physical hk hm hu ho h₀ he) h.contract.fixed

end Budget
end GsqgSingular.SlowGraph.Clock
