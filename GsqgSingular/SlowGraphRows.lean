/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphExterior
public import GsqgSingular.SlowGraphTaylor

@[expose] public section

/-!
# Exact representation of the prescribed forcing and increment

The force has the horizontal derivative on the prescribed field before
integration. Every other exterior term is an ordinary full convolution.
Its Taylor expansion is evaluated at the actual graph displacement.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 920000
open Set
open scoped ContDiff ENNReal
namespace GsqgSingular.SlowGraph.Clock.Exterior
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet
open PreparedOld (mixedHat mixed)

variable {T ε : ℝ} {C : Clock T} {G : Grid}
    (L : Exterior C G) (m : ℕ) (he : ε ≤ 1/10) (β : Scalar T)

theorem phase_identity (C : Clock T) (G : Grid) (t : Time T) (X : ℝ) (p : ℤ) :
    Capped.phase G p (C.scale t * X) = PreparedOld.phase (spacing C G t) p X := by
  have h := PreparedOld.graph_phase G (C.pos t) p (C.scale t * X)
  rw [mul_div_cancel_left₀ _ (C.pos t).ne'] at h
  exact h.symm

theorem entry_eval {i j : ℕ} (h : 0 < i+j) (t : Time T) (X : ℝ) (y : domain ε) :
    evaluation G C.weights m (C.scale t*X) t y (L.entry m he h).path =
      (mixed i j (L.stream t) (X,y) : ℂ) / (Nat.factorial j : ℂ) := by
  have h₁ := (coordCLM (domain ε) m 0 y).hasSum
    (synth_hasSum (L.entry m he h).path (C.scale t*X) t)
  have h₂ := (PreparedOld.plane_mixed_hasSum (L.data t).slice L.cutoff.pos
    (spacing_pos C G t) i j X y).div_const (Nat.factorial j : ℂ)
  refine h₁.unique ?_
  refine h₂.congr_fun fun p => ?_
  rw [wave, map_smul, smul_eq_mul, coordCLM_apply, L.entry_coeff, phase_identity]
  change PreparedOld.phase _ _ _ * (mixedHat L.N L.Ξ (spacing C G t)
    (L.jets t) p i (0+j) y / (Nat.factorial j : ℂ)) =
    mixedHat L.N L.Ξ (spacing C G t) (L.jets t) p i j y *
      PreparedOld.phase (spacing C G t) p X / (Nat.factorial j : ℂ)
  rw [zero_add]
  ring

def rows : Rows C G ε m where
  force := (L.entry m he (i := 1) (j := 0) (by decide)).path
  degree := L.N + 2
  row i := (L.entry m he (i := 0) (j := i+1) (by omega)).path - C.shear G ε m β i

def rowCost := L.size m + (m+1:ℝ) * (‖β‖*2)

theorem rowControl : (L.rows m he β).Control 1 (L.rowCost m β) := by
  refine ⟨zero_le_one,add_nonneg (L.size_nonneg m) (by positivity), fun i _ => ?_⟩
  rw [one_pow,mul_one]
  exact (norm_sub_le _ _).trans (add_le_add (L.entry_bound m he _) (C.shear_bound G he m β i))

theorem force_bound : ‖(L.rows m he β).force‖ ≤ L.size m :=
  L.entry_bound m he _

theorem force_mean : coeff (L.rows m he β).force 0 = 0 := L.zero_force m he


theorem force_derivative (t : Time T) (X : ℝ) (y : domain ε) :
    HasDerivAt (fun z => (L.stream t (z,y) : ℂ))
      (evaluation G C.weights m (C.scale t*X) t y (L.rows m he β).force) X := by
  have hs : ContDiff ℝ ∞ (fun z => L.stream t (z,y)) :=
    (L.stream_smooth t).comp (contDiff_id.prodMk contDiff_const)
  simp only [rows, L.entry_eval, Nat.factorial_zero, Nat.cast_one, div_one,
    PreparedOld.mixed_slice (L.stream_smooth t), iteratedDeriv_zero, iteratedDeriv_one]
  exact (hs.differentiable (by simp) X).hasDerivAt.ofReal_comp

def sliceCoefficients (t : Time T) (X : ℝ) (j : ℕ) :=
  PreparedOld.low L.Ξ (spacing C G t) (L.jets t j) X

theorem stream_series (t : Time T) (X y : ℝ) :
    (L.stream t (X,y) : ℂ) = PreparedOld.series (L.N+1) (L.sliceCoefficients t X) y :=
  PreparedOld.plane_repr _ _ _ _ _ _

theorem stream_derivs (t : Time T) (X y : ℝ) (j : ℕ) :
    (mixed 0 j (L.stream t) (X,y) : ℂ) =
      iteratedDeriv j (PreparedOld.series (L.N+1) (L.sliceCoefficients t X)) y := by
  rw [PreparedOld.series_deriv_iter]
  have h := PreparedOld.plane_mixed (φ := PreparedOld.potential (L.input t))
    (L.data t).slice L.cutoff.pos (spacing_pos C G t) 0 j X y
  simpa only [iteratedDeriv_zero,stream,sliceCoefficients,jets] using h


theorem vertical_expansion (t : Time T) (X : ℝ) (y : domain ε) (z : ℝ) :
    (∑ i ∈ Finset.range (L.N+2), evaluation G C.weights m (C.scale t*X) t y
      (L.entry m he (i := 0) (j := i+1) (by omega)).path * (z : ℂ)^(i+1)) =
        ((L.stream t (X,y.val+z) - L.stream t (X,y) : ℝ) : ℂ) := by
  simp only [L.entry_eval, L.stream_derivs, Complex.ofReal_sub, L.stream_series,
    Complex.ofReal_add]
  exact positive_series_padded L.N _ _ _

theorem models : (L.rows m he β).Models β L.stream := by
  refine ⟨L.stream_even,L.force_derivative m he β,?_⟩
  intro t X y z
  simp only [rows, map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [L.vertical_expansion, C.shear_sum, ← Complex.ofReal_sub]

theorem budget (D : KernelData ε m) (ν : Scalar T) {r : ℝ}
    (hr : 0 ≤ r) (hs : C.distortion^m*r ≤ 1/32)
    (hp : 2*productCost m*r ≤ 1) (hf : T * L.size m ≤ r/2)
    (hc : C.cost * (selfCost D (complexify ν) C + 4*productCost m*L.rowCost m β) ≤ 1/2) :
    Budget D (complexify ν) (L.rows m he β) r 1 (L.rowCost m β) :=
  ⟨L.rowControl m he β,hr,hs,by simpa using hp,
    (mul_le_mul_of_nonneg_left (L.force_bound m he β) C.time.le).trans hf,hc⟩

end GsqgSingular.SlowGraph.Clock.Exterior
