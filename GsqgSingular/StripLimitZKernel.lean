/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimit
public import GsqgSingular.PVCommutator

@[expose] public section

/-!
# The contribution to minus curl from one strip

On the lift the plateau removes the core of the deficit integral.
The area bound and the open plateau give two-sided estimates depending
only on the exponent and the geometric constants. The upper bound
uses a half-sized closed core, so no assertion at the edge is needed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real
namespace GsqgSingular.StripLimit
open Terminal

variable {α r R δ T : ℝ} {f : Field}

/-- An area deficit, an oscillation bound and a plateau. -/
def FlatDrop (f : Field) (δ r R : ℝ) : Prop :=
  AreaDrop f 1 δ r R ∧ (∀ x, f 0 - f x ≤ 1) ∧
    ∀ x, PV.radius x < r * δ → f x = f 0

def plateauConstant (α r : ℝ) := PV.farMass (1+α) (r/2) / PV.normal α

theorem plateauConstant_pos (ha : 1 < α) (hu : α < 2) (hr : 0 < r) :
    0 < plateauConstant α r :=
  div_pos (PV.farMass_pos (by linarith) (by positivity)) (PV.normal_pos ha hu)

theorem FlatDrop.upper (h : FlatDrop f δ r R) (ha : 1 < α) (hu : α < 2)
    (hd : 0 < δ) (hr : 0 < r) (hf : SmoothPeriodic f) :
    Z α f ≤ plateauConstant α r * δ ^ (-α) := by
  let D := (r/2) * δ
  have hD : 0 < D := by unfold D; positivity
  have hl : 1 < 1+α := by linarith
  have hi := (integrable_indicator_iff (PV.exterior_measurable D)).mpr
    (PV.far_integrable hl hD)
  have hb (z : Point) : deficit α f z ≤
      (PV.exterior D).indicator (fun y => PV.radius y ^ (-1 - (1 + α))) z := by
    by_cases hz : z ∈ PV.exterior D
    · rw [indicator_of_mem hz, deficit, show -2 - α = -1 - (1+α) by ring]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (PV.radius_nonneg z) _) (h.2.1 z)
    · have hz' : PV.radius z ≤ D := le_of_not_gt hz
      have hz'' : PV.radius z < r * δ :=
        hz'.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hr) hd)
      rw [indicator_of_notMem hz, deficit, h.2.2 z hz'', sub_self, mul_zero]
  have hle := integral_mono (deficit_integrable ha hu hf h.1.1) hi hb
  rw [deficit_integral ha hu hf h.1.1, integral_indicator (PV.exterior_measurable D),
    PV.far_integral hl hD] at hle
  apply le_of_mul_le_mul_left _ (PV.normal_pos ha hu)
  refine hle.trans_eq ?_
  rw [plateauConstant, ← mul_assoc, mul_div_cancel₀ _ (PV.normal_pos ha hu).ne',
    PV.farMass, PV.farMass, show 1 - (1+α) = -α by ring]
  unfold D
  rw [Real.mul_rpow (by positivity : 0 ≤ r/2) hd.le]
  ring

theorem FlatDrop.bounds (h : FlatDrop f δ r R) (ha : 1 < α) (hu : α < 2)
    (hd : 0 < δ) (hr : 0 < r) (hR : 0 < R) (hf : SmoothPeriodic f) :
    areaConstant α r R * δ ^ (-α) ≤ Z α f ∧ Z α f ≤ plateauConstant α r * δ ^ (-α) := by
  refine ⟨?_, h.upper ha hu hd hr hf⟩
  simpa only [one_mul] using h.1.le_Z ha hu hf hr hR hd one_pos

variable {a : Amplitude} {q : Profile} {θ : ℕ → Path}

/-- Signed amplitudes are allowed for the identity. Positivity enters
only when estimating the summands. -/
theorem Expansion.Z_sum (he : Expansion T a q θ) (ha : 1 < α) (hu : α < 2)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (hθ : SmoothPeriodic (θ n t)) :
    Z α (θ n t) = ∑ i ∈ Finset.range (n+1), a n i * Z α (q n i t) := by
  let s := Finset.range (n+1)
  have hq (i : ℕ) (hi : i ∈ s) := he.1 n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) t ht
  have hi (i : ℕ) (h : i ∈ s) :=
    (density_integrable ha hu (hq i h) 0).const_mul (a n i)
  have heq : density α (θ n t) 0 =
      fun z => ∑ i ∈ s, a n i * density α (q n i t) 0 z := by
    funext z
    simp only [density, he.2 n t ht, s, ← Finset.sum_add_distrib, Finset.sum_div,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  apply mul_left_cancel₀ (PV.normal_pos ha hu).ne'
  change PV.normal α * fractional α (θ n t) 0 =
    PV.normal α * ∑ i ∈ s, a n i * Z α (q n i t)
  rw [← density_integral ha hu hθ, heq, integral_finsetSum s hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [integral_const_mul, density_integral ha hu (hq i hi'), Z]
  ring

end GsqgSingular.StripLimit
