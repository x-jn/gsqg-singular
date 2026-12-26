/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripGrid
public import GsqgSingular.CarrierStripBound
public import GsqgSingular.CarrierSynthesis

@[expose] public section

/-!
# Absolute convergence in the strip norm of the omitted potential

Each shell is summed after the temporal supremum. The sum carries
the zero horizontal mode and the actual vertical jet representative.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {W : Weights T}
    {ν : Measure ℝ} {Z : Coeff} {p m N : ℕ} {hN : 0 < N} {r : C(T, ℝ)}
    {α ε ω μ Ω ρ B K r₀ L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}

def omitted (V : Weights T) (hν : Integers ν) (M : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (r : C(T, ℝ))
    (i : ℕ) :=
  shellWave V hν M (s.potential H) r (i+(p+1))

theorem omitted_bound (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hB : 1 ≤ B) (hr₀ : 0 ≤ r₀) (hw : ∀ t, W.w t = 1)
    (hr : ∀ t, |r t| ≤ r₀)
    (hs : Summable (remainderMass p ε ρ B r₀ m m (form α ε ω φ p Z))) :
    Summable (fun i => ‖omitted W hν m s H r i‖) ∧
      ‖∑' i, omitted W hν m s H r i‖ ≤
        (1+Ω)^m * ∑' i, remainderMass p ε ρ B r₀ m m (form α ε ω φ p Z) i := by
  let a := remainderMass p ε ρ B r₀ m m (form α ε ω φ p Z)
  have hb (i : ℕ) : ‖omitted W hν m s H r i‖ ≤ (1+Ω)^m * a i :=
    norm_weighted_degree hν m (s.potential H) H.small H.upper hω hΩ hρ hB hr₀
      (weight_one hw hr _)
  have hsum := hs.mul_left ((1+Ω)^m)
  have hu := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb hsum
  exact ⟨hu,(norm_tsum_le_tsum_norm hu).trans
    ((hu.tsum_le_tsum hb hsum).trans_eq (tsum_mul_left ..))⟩

theorem omitted_eq (hν : Integers ν)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (t : T)
    (x : ℝ) (y : domain ε) (i : ℕ) :
    sample W ν m t x y (omitted W hν m s H r i) =
      (r t:ℂ)^(i+(p+1)) * synth (form α ε ω φ p Z) (i+(p+1)) x y :=
  sample_shellWave W hν m (s.potential H) r _ _ _ _

theorem omitted_value (hν : Integers ν)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (t : T)
    (x : ℝ) (y : domain ε) {u : Strip W ν ε m} {b : ℂ}
    (hs : HasSum (omitted W hν m s H r) u)
    (hp : HasSum (fun i => (r t:ℂ)^(i+(p+1)) *
      synth (form α ε ω φ p Z) (i+(p+1)) x y) b) :
    sample W ν m t x y u = b :=
  ((sample W ν m t x y).hasSum hs).unique
    (hp.congr_fun fun i => omitted_eq hν s H t x y i)

theorem omitted_hermitian [ν.IsNegInvariant] (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (R : Resolves α ε ω μ φ) (hf : Band.SmoothWave ε φ (α-1) ω μ f)
    (W : Weights T) (r : C(T, ℝ)) (i : ℕ) :
    KernelData.Hermitian (omitted W hν m s H r i) :=
  hermitian_shellWave W hν m (s.potential H) r
    (H.form_conj (fun j _ => s.regular j) (fun j _ => (s.symmetry H R hf j).1))

theorem omitted_even [ν.IsNegInvariant] (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (R : Resolves α ε ω μ φ) (hf : Band.SmoothWave ε φ (α-1) ω μ f)
    (W : Weights T) (r : C(T, ℝ)) (i : ℕ) :
    Reflected 1 (omitted W hν m s H r i) := by
  apply reflected_shellWave
  intro k y
  rw [H.form_reflect (fun j _ => s.regular j) (fun j _ => (s.symmetry H R hf j).2),
    H.form_conj (fun j _ => s.regular j) (fun j _ => (s.symmetry H R hf j).1)]
  simp

theorem symmetry_omitted_first (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (R : Resolves α ε ω μ φ) (hf : Band.SmoothWave ε φ (α-1) ω μ f)
    {u : Strip W (Mixed.first N hN) ε m}
    (hs : HasSum (omitted W (first N hN) m s H r) u) :
    KernelData.Hermitian u ∧ Reflected 1 u :=
  ⟨hermitian_sum hs (omitted_hermitian _ m s H R hf W r),
    reflected_sum hs (omitted_even _ m s H R hf W r)⟩

end GsqgSingular.Carrier.Lift
