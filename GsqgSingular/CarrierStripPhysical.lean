/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripParity
public import GsqgSingular.CarrierSynthesis
public import GsqgSingular.GraphLevelResponseSymmetry

@[expose] public section

/-!
# Real physical displacement and symmetries of the lifted wave
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open GraphLevel.ErrorMode
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {α ε ω μ : ℝ} {m p : ℕ} {ν : Measure ℝ} {W : Weights T} {Z : Coeff}
    {φ : ℝ → ℝ} {f : ℝ → ℂ}

section Spatial
variable (V : Weights T) (hν : Integers ν) (M : ℕ) (hZ : ∀ j k, Regular ε (Z j k))
    (r : C(T, ℝ))

theorem sample_wave (p : ℕ) (t : T) (x : ℝ) (y : domain ε) :
    sample V ν M t x y (wave V hν M hZ r p) = polynomial p Z (r t) x y := by
  rw [wave, map_sum, polynomial]
  exact Finset.sum_congr rfl fun j _ => sample_shellWave V hν M hZ r j _ _ _

theorem sample_pair (s : Solution α ε ω μ φ f p Z) (t : T) (x : ℝ) (y : domain ε) :
    sample V ν M t x y (wave V hν M s.regular r 1) =
      (r t:ℂ) * GraphKernel.firstWave f (x,y) := by
  rw [sample_wave, polynomial, Finset.Icc_self, Finset.sum_singleton, pow_one,
    s.first_wave x y.property]

theorem represents_wave (s : Solution α ε ω μ φ f p Z)
    (H : Region α ε ω φ) (R : Resolves α ε ω μ φ)
    (hf : Band.SmoothWave ε φ (α-1) ω μ f) (t : T) :
    GraphKernel.Represents ν (atTime (wave V hν M s.regular r p) t)
      (displacement p Z (r t)) := by
  rintro ⟨x,y⟩ hy
  rw [synth_atTime, ← sample_eq _ _ _ ⟨y,hy⟩, sample_wave, s.real H R hf]

theorem solution_hermitian [ν.IsNegInvariant] (s : Solution α ε ω μ φ f p Z)
    (H : Region α ε ω φ) (R : Resolves α ε ω μ φ)
    (hf : Band.SmoothWave ε φ (α-1) ω μ f) (d : ℕ) :
    KernelData.Hermitian (wave V hν M s.regular r d) :=
  hermitian_wave V hν M s.regular r (fun j => (s.symmetry H R hf j).1) d

theorem solution_odd [ν.IsNegInvariant] (s : Solution α ε ω μ φ f p Z)
    (H : Region α ε ω φ) (R : Resolves α ε ω μ φ)
    (hf : Band.SmoothWave ε φ (α-1) ω μ f) (d : ℕ) :
    Reflected (-1) (wave V hν M s.regular r d) := by
  apply reflected_wave
  intro j k y
  rw [(s.symmetry H R hf j).2, (s.symmetry H R hf j).1]
  simp

end Spatial

section Time
variable {S : ℝ} (V : Weights (Time.J S)) (hν : Integers ν) (M : ℕ)
    (s : Solution α ε ω μ φ f p Z) (r : C(Time.J S, ℝ))

theorem column_wave (h : 0 ≤ S) (t : Time.J S) (x : ℝ) {y : ℝ}
    (hy : y ∈ GraphLevel.bands ε) :
    Time.column h (wave V hν M s.regular r p) 0 ((t,x),y) =
      displacement p Z (r t) (x,y) := by
  let z : domain ε := ⟨y, bands_eq_domain ε ▸ hy⟩
  rw [Time.column_eq h _ t x z]
  exact congrArg Complex.re (sample_wave V hν M s.regular r p t x z)

theorem column_pair (h : 0 ≤ S) (t : Time.J S) (x : ℝ) {y : ℝ}
    (hy : y ∈ GraphLevel.bands ε) :
    Time.column h (wave V hν M s.regular r 1) 0 ((t,x),y) =
      r t * GraphKernel.firstWave f (x,y) := by
  let z : domain ε := ⟨y, bands_eq_domain ε ▸ hy⟩
  rw [Time.column_eq h _ t x z]
  have he := congrArg Complex.re (sample_pair V hν M r s t x z)
  rw [← Complex.ofReal_mul, Complex.ofReal_re] at he
  exact he

theorem Reflected.oddAt {V : Weights (Time.J S)} {u : Strip V ν ε m}
    (h : Reflected (-1) u) (t : Time.J S) : Time.OddAt u t := by
  filter_upwards [h] with l hl y hy
  simpa only [neg_one_mul] using hl t ⟨y,hy⟩

end Time

end GsqgSingular.Carrier.Lift
