/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeReal
public import GsqgSingular.Horizontal.LatticeMean

@[expose] public section

/-!
# Transport of real graphs on a capped lattice

The physical horizontal derivative costs one total order. It commutes
with the time multipliers, kills the output mean and carries the same
small periodic discrepancy as the undifferentiated potential.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet GraphLevel

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {E : Set ℝ} [CompactSpace E]
    {m n : ℕ} {ε α L δ C a b r : ℝ}

def gradient (hn : n+1 ≤ m) : Space G K W E m →L[ℂ] Space G K W E n :=
  (diff G K W E (by omega : 0+n+1 ≤ m)).map

theorem gradient_contract (hn : n+1 ≤ m) (u : Space G K W E m) :
    ‖gradient hn u‖ ≤ ‖u‖ := diff_contract (by omega : 0+n+1 ≤ m) u

theorem gradient_coeff (hn : n+1 ≤ m) (u : Space G K W E m) (j : ℤ) (t : T) :
    coeff (gradient hn u) j t = (↑(G.freq j * W.ω t) * Complex.I) •
      derivativeCLM E m (by omega : 0+n ≤ m) (coeff u j t) := by
  rw [gradient, diff_coeff, pow_one]

@[simp] theorem gradient_zero (hn : n+1 ≤ m) (u : Space G K W E m) :
    coeff (gradient hn u) 0 = 0 := by
  refine ContinuousMap.ext fun t => ?_
  simp [gradient_coeff]

theorem gradient_removeMean (hn : n+1 ≤ m) (u : Space G K W E m) :
    gradient hn (removeMean G K W E m u) = gradient hn u := by
  refine Capped.ext fun j => ?_
  by_cases hj : j = 0
  · subst j; simp
  refine ContinuousMap.ext fun t => ?_
  rw [gradient_coeff, gradient_coeff, removeMean_eq, coeff_sub, coeff_place,
    ite_eq_right hj, sub_zero]

theorem gradient_clock (hn : n+1 ≤ m) (σ : C(T, ℂ)) (u : Space G K W E m) :
    (clock G K W E n σ).map (gradient hn u) =
      gradient hn ((clock G K W E m σ).map u) := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [clock_coeff, gradient_coeff, gradient_coeff, clock_coeff, map_smul, smul_comm]

theorem gradient_observation (hn : n+1 ≤ m) (u : Space G K W (domain ε) m)
    (t : T) (y : domain ε) (f : ℝ → ℝ) (c : ℝ)
    (he : ∀ x, observe G K W m t x y u = ((f x - c : ℝ) : ℂ)) (X : ℝ) :
    HasDerivAt (fun s => (f (W.ω t * s) : ℂ))
      (observe G K W n t (W.ω t * X) y (gradient hn u)) X := by
  have h := synth_diff (by omega : 0+n+1 ≤ m) u t 0 X
  simp only [zero_add, component_eq _ _ (Nat.zero_le m)] at h
  have hd := ((ContinuousMap.evalCLM ℝ y).hasFDerivAt.comp_hasDerivAt X h).add_const (c : ℂ)
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  have hs := he (W.ω t * s)
  rw [Complex.ofReal_sub] at hs
  exact (sub_add_cancel _ (c : ℂ)).symm.trans (congrArg (· + (c : ℂ)) hs.symm)

theorem Expansion.Local.gradient_lipschitz {F : Expansion G W E m b a} (h : F.Local)
    (hn : n+1 ≤ m) (σ : C(T, ℂ)) (hr : a*r < 1) {u v : Space G K W E m}
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖(clock G K W E n σ).map (gradient hn ((F.series K).sum u - (F.series K).sum v))‖ ≤
      Series.majorant (m+1) (b * 2^m * a) a r * ‖(clock G K W E m σ).map (u-v)‖ := by
  rw [gradient_clock]
  exact (gradient_contract hn _).trans (h.lipschitz σ hr hu hv)

theorem Expansion.Local.gradient_remainder {F : Expansion G W E m b a} (h : F.Local)
    (hn : n+1 ≤ m) (σ τ : C(T, ℂ)) (hr : a*r < 1)
    (x u v : Space G K W E m) (hx : ‖x‖ + (‖u‖ + ‖v‖) ≤ r) :
    let Q := (F.nonlinear K).sum
    ‖(clock G K W E n (σ*τ)).map (gradient hn
      (Q (x+u) - Q (x+v) - fderiv ℂ Q x (u-v)))‖ ≤
      Series.constant m b a r *
        (‖(clock G K W E m σ).map u‖ + ‖(clock G K W E m σ).map v‖) *
        ‖(clock G K W E m τ).map (u-v)‖ := by
  intro Q
  rw [gradient_clock]
  exact (gradient_contract hn _).trans (h.weighted σ τ hr x u v hx)

theorem project_univ (u : Space G K W E m) : (project G K W univ).map E m u = u := by
  refine Capped.ext fun j => ?_
  rw [project_coeff, indicator_of_mem (mem_univ _)]

namespace PeriodicPair
variable {q : ℝ → ℝ}
    {F H : Space G K W (domain ε) m → Space G K W (domain ε) m}
    (h : PeriodicPair α L δ q C F H)

include h in
theorem derivatives (hn : n+1 ≤ m) {u : Space G K W (domain ε) m}
    (hu : ‖u‖ ≤ 1/32) (hs : Hermitian u) (t : T) (X : ℝ) (y : domain ε) :
    let J := onPeriod L (periodicKernel α δ)
    HasDerivAt (fun s => (graphPotential (Riesz.G α) (W.ω t) q (field u t) (W.ω t*s,y) : ℂ))
      (observe G K W n t (W.ω t*X) y (gradient hn (F u))) X ∧
    HasDerivAt (fun s => (graphPotential J (W.ω t) q (field u t) (W.ω t*s,y) : ℂ))
      (observe G K W n t (W.ω t*X) y (gradient hn (H u))) X := by
  intro J
  exact ⟨gradient_observation hn (F u) t y
    (fun x => graphPotential (Riesz.G α) (W.ω t) q (field u t) (x,y))
    (graphPotential (Riesz.G α) (W.ω t) q 0 (0,y))
    (fun x => (h.physical u hu hs t (x,y) y.property).1) X,
    gradient_observation hn (H u) t y
    (fun x => graphPotential J (W.ω t) q (field u t) (x,y))
    (graphPotential J (W.ω t) q 0 (0,y))
    (fun x => (h.physical u hu hs t (x,y) y.property).2) X⟩

include h in
theorem gradient_difference (hn : n+1 ≤ m) (σ : C(T, ℂ))
    {u v : Space G K W (domain ε) m} (hu : ‖u‖ ≤ 1/32) (hv : ‖v‖ ≤ 1/32) :
    ‖(clock G K W (domain ε) n σ).map
      (gradient hn ((H u - F u) - (H v - F v)))‖ ≤
      C * L^(1-α) * ‖(clock G K W (domain ε) m σ).map (u-v)‖ := by
  rw [gradient_clock]
  have he := h.estimate u v hu hv univ σ
  simp only [project_univ] at he
  exact (gradient_contract hn _).trans he

end PeriodicPair
end GsqgSingular.Horizontal.Capped
