/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripLattice
public import GsqgSingular.CarrierStripPrimitive

@[expose] public section

/-!
# Reality and central parity of the actual lattice coefficients

The nonlinear potential, the frozen linear response and the primitive
are centrally even. Their horizontal derivatives are centrally odd.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {α ε ω μ : ℝ} {m p : ℕ} {G : Capped.Grid} {K : ℝ≥0∞} {W : Weights T}
    {Z U : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ} {σ : ℂ}

def TableSigns (σ : ℂ) (Z : Coeff) : Prop :=
  (∀ j k y, Z j (-k) y = conj (Z j k y)) ∧
    (∀ j k y, Z j (-k) (-y) = σ * Z j k y)

theorem TableSigns.add (h : TableSigns σ Z) (h' : TableSigns σ U) : TableSigns σ (Z+U) := by
  constructor
  · intro j k y
    simp only [Pi.add_apply,h.1,h'.1,map_add]
  · intro j k y
    simp only [Pi.add_apply,h.2,h'.2,mul_add]

section
variable (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (R : Resolves α ε ω μ φ) (hf : Band.SmoothWave ε φ (α-1) ω μ f)

include s H R hf

theorem displacement_signs : TableSigns (-1) Z := by
  refine ⟨fun j => (s.symmetry H R hf j).1,?_⟩
  intro j k y
  rw [(s.symmetry H R hf j).2,(s.symmetry H R hf j).1]
  simp

theorem form_signs : TableSigns 1 (form α ε ω φ p Z) := by
  refine ⟨fun j => H.form_conj (fun i _ => s.regular i)
    (fun i _ => (s.symmetry H R hf i).1),?_⟩
  intro j k y
  rw [H.form_reflect (fun i _ => s.regular i) (fun i _ => (s.symmetry H R hf i).2),
    H.form_conj (fun i _ => s.regular i) (fun i _ => (s.symmetry H R hf i).1)]
  simp

theorem line_signs : TableSigns 1 (line α ε ω φ Z) := by
  have hc (j : ℕ) (k : ℤ) (y : ℝ) :
      line α ε ω φ Z j (-k) y = conj (line α ε ω φ Z j k y) :=
    H.term_conj (v := singleton j k) (Z := Z) (by decide)
      (fun _ => s.regular j k) (fun _ => (s.symmetry H R hf j).1 k) y
  refine ⟨hc,?_⟩
  intro j k y
  have hr : line α ε ω φ Z j k (-y) = conj (line α ε ω φ Z j k y) :=
    H.term_reflect (v := singleton j k) (Z := Z) (by decide)
      (fun _ => s.regular j k) (fun _ => (s.symmetry H R hf j).2 k) y
  rw [hc,hr]
  simp

theorem bundle_signs : TableSigns 1 (bundle α ε ω φ p Z) :=
  (line_signs s H R hf).add (form_signs s H R hf)

theorem prim_signs : TableSigns 1 (prim α ε ω μ φ p Z) := by
  have hb := bundle_signs s H R hf
  constructor
  · intro j k y
    by_cases hj : j = 0 <;> simp [prim,hj,hb.1]
  · intro j k y
    by_cases hj : j = 0 <;> simp [prim,hj,hb.2]

end


def Signs (σ : ℂ) (u : Capped.Space G K W (domain ε) m) : Prop :=
  (∀ (i : ℤ) (t : T) (y : domain ε),
    value 0 (Capped.coeff u (-i) t) y = conj (value 0 (Capped.coeff u i t) y)) ∧
  ∀ (t : T) (i : ℤ), ∀ y ∈ domain ε,
    value 0 (Capped.coeff u (-i) t) (-y) = σ * value 0 (Capped.coeff u i t) y

theorem Signs.sub {u v : Capped.Space G K W (domain ε) m}
    (hu : Signs σ u) (hv : Signs σ v) : Signs σ (u-v) := by
  constructor
  · intro i t y
    simp only [Capped.coeff_sub,sub_apply,value_sub,Pi.sub_apply,hu.1 i t y,hv.1 i t y,map_sub]
  · intro t i y hy
    simp only [Capped.coeff_sub,sub_apply,value_sub,Pi.sub_apply,hu.2 t i y hy,hv.2 t i y hy,
      mul_sub]

theorem Signs.odd {u : Capped.Space G K W (domain ε) m} (hu : Signs (-1) u) (t : T)
    (i : ℤ) (y : ℝ) (hy : y ∈ domain ε) :
    value 0 (Capped.coeff u (-i) t) (-y) = -value 0 (Capped.coeff u i t) y := by
  rw [hu.2 t i y hy,neg_one_mul]

theorem Signs.even {u : Capped.Space G K W (domain ε) m} (hu : Signs 1 u) (t : T)
    (i : ℤ) (y : ℝ) (hy : y ∈ domain ε) :
    value 0 (Capped.coeff u (-i) t) (-y) = value 0 (Capped.coeff u i t) y := by
  rw [hu.2 t i y hy,one_mul]

theorem signs_of_coeff {V : Weights T} {u : Strip V G.measure ε m}
    (v : Capped.Space G K W (domain ε) m)
    (he : ∀ i, Capped.coeff v i = coeff u (G.freq i))
    (hu : KernelData.Hermitian u) (hv : Reflected σ u) : Signs σ v := by
  constructor
  · intro i t y
    rw [he,he,G.freq_neg]
    exact (Capped.ae_iff (G := G)).mp hu i t y
  · intro t i y hy
    rw [he,he,G.freq_neg]
    exact (Capped.ae_iff (G := G)).mp hv i t ⟨y,hy⟩

theorem lattice_signs (G : Capped.Grid) (K : ℝ≥0∞) (W : Weights T) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (p : ℕ)
    (he : TableSigns σ Z) : Signs σ (lattice G K W m hZ r p) :=
  signs_of_coeff _ (toGrid_coeff (wave W (integers G) m hZ r p))
    (hermitian_wave W (integers G) m hZ r he.1 p)
    (reflected_wave W (integers G) m hZ r he.2 p)

theorem rest_signs (G : Capped.Grid) (K : ℝ≥0∞) (W : Weights T) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (p : ℕ)
    (he : TableSigns σ Z) : Signs σ (rest G K W m hZ r p) :=
  (lattice_signs G K W m hZ r p he).sub (lattice_signs G K W m hZ r 1 he)

end GsqgSingular.Carrier.Lift
