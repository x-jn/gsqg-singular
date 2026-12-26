/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripProject
public import GsqgSingular.Horizontal.Linear

@[expose] public section

/-!
# Exact frozen response on a lifted carrier

The identity is proved separately on each continuous path at an
integer atom, then summed. No smallness is needed for the linear part.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open GraphLevel.ErrorMode
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {α ε ω μ S : ℝ} {m p : ℕ} {ν : Measure ℝ} {W : Weights T}
    {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ} {D : KernelData ε m}

theorem frozen_mul (α : ℝ) (φ : ℝ → ℝ) (κ : ℝ) (a : ℝ → ℂ) (y : ℝ) (c : ℂ) :
    GraphKernel.frozen α φ κ (fun z => c * a z) y = c * GraphKernel.frozen α φ κ a y := by
  unfold GraphKernel.frozen GraphKernel.blockIntegral GraphKernel.blockDensity
  rw [mul_add,← integral_const_mul]
  congr 1
  · ring
  · apply integral_congr_ae
    exact ae_of_all _ fun z => by ring

theorem frozen_zero (α : ℝ) (φ : ℝ → ℝ) (κ y : ℝ) :
    GraphKernel.frozen α φ κ 0 y = 0 := by
  simp [GraphKernel.frozen, GraphKernel.blockIntegral, GraphKernel.blockDensity]

section
variable (hν : Integers ν) (A : D.Response W ν)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hα : D.α = α) (hc : D.c = GraphKernel.greenConstant α)
    (hχ : D.χ = fun _ => 1) (hq : D.q = fun y => (GraphLevel.signedDensity φ y : ℂ))
    (hω : ∀ t, W.ω t = ω) (r : C(T, ℝ))

include hα hc hχ hq hω

theorem linear_atom (j : ℕ) (k : ℤ) :
    A.L (atom W hν k (pulse m r j (s.regular j k))) =
      atom W hν k (pulse m r j (s.line_regular H j k)) := by
  have hc' : D.c = GraphKernel.greenConstant D.α := by rw [hα,hc]
  let u := atom W hν k (pulse m r j (s.regular j k))
  apply eq_of_coeff_ae
  filter_upwards [A.frozen H.profile hc' hχ hq u,coeff_atom W hν k (pulse m r j (s.regular j k)),
    coeff_atom W hν k (pulse m r j (s.line_regular H j k))] with l hl hu hv
  apply ContinuousMap.ext
  intro t
  obtain ⟨hp,hd⟩ := domain_geometry H.small H.upper
  apply coord_zero_injective (domain ε) m hp hd
  apply ContinuousMap.ext
  intro y
  have ha := hl t y
  rw [GraphKernel.linearSymbol,atTime,hα,hω t] at ha
  refine ha.trans ?_
  dsimp only [u]
  rw [hu,hv,spike_eq,spike_eq,← value_inside _ y.property]
  by_cases he : l = (k:ℝ)
  · subst l
    have hu' : value 0 (pulse m r j (s.regular j k) t) =
        fun z => (r t:ℂ)^j * Z j k z := funext (pulse_value m r j (s.regular j k) t)
    simp only [↓reduceIte,hu',pulse_value]
    rw [frozen_mul,H.line_eq (s.regular j k) y.property]
  · simp only [he,↓reduceIte,_root_.zero_apply,Carrier.value_zero,frozen_zero,
      Pi.zero_apply]

theorem linear_wave (d : ℕ) :
    A.L (wave W hν m s.regular r d) = wave W hν m (s.line_regular H) r d := by
  rw [wave,wave,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [shellWave,shellWave,map_sum]
  exact Finset.sum_congr rfl fun k _ => linear_atom hν A s H hα hc hχ hq hω r j k

theorem linear_pair :
    A.L (wave W hν m s.regular r 1) = wave W hν m (s.bundle_regular H) r 1 := by
  have he : line α ε ω φ Z 1 = bundle α ε ω φ p Z 1 := by
    funext k
    rw [bundle,Pi.add_apply,Pi.add_apply,form_low (by decide : 1 < 2),add_zero]
  rw [linear_wave hν A s H hα hc hχ hq hω,wave_one,wave_one]
  apply eq_of_coeff_ae
  filter_upwards [coeff_shellWave W hν m (s.line_regular H) r 1,
    coeff_shellWave W hν m (s.bundle_regular H) r 1] with l hu hv
  apply ContinuousMap.ext
  intro t
  obtain ⟨hp,hd⟩ := domain_geometry H.small H.upper
  apply coord_zero_injective (domain ε) m hp hd
  apply ContinuousMap.ext
  intro y
  rw [← value_inside _ y.property,← value_inside _ y.property,hu t y,hv t y]
  simp only [harmonic,he]

end

theorem split_tail {V : Weights T} (hν : Integers ν) (A : D.Response V ν)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hα : D.α = α) (hc : D.c = GraphKernel.greenConstant α)
    (hχ : D.χ = fun _ => 1) (hq : D.q = fun y => (GraphLevel.signedDensity φ y : ℂ))
    (hω : ∀ t, V.ω t = ω) (r : C(T, ℝ)) :
    tail V hν m (s.bundle_regular H) r p =
      A.L (tail V hν m s.regular r p) +
        (A.p.sum (wave V hν m s.regular r p) - defect hν A s H r) := by
  rw [tail,tail,map_sub,linear_pair hν A s H hα hc hχ hq hω r,
    defect,KernelData.Response.apply]
  abel

end GsqgSingular.Carrier.Lift
