/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentYoung
public import GsqgSingular.PreparedYoungVector

@[expose] public section

/-!
# Removing the vertical window inside the material derivative

Graph estimates may use an auxiliary vertical multiplier. It drops
out of the scalar transport wherever the profile is constant.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.BareTangent

open PreparedYoung (vector vector_smul velocity ζ_one)
open BareGlue (advect material accurate)

variable {α d ν R M : ℝ} {f : Field} {x : Point}

theorem flat_vertical
    (h₀ : ∀ y : Point, |y.2| ≤ 7/10 → f y = 1)
    (h₁ : ∀ y : Point, 13/10 ≤ |y.2| → f y = 0)
    (hx : |x.2| < 7/10 ∨ 13/10 < |x.2|) : fderiv ℝ f x = 0 := by
  rcases hx with hx|hx
  · have h : f =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
      exact h₀ y hy.le
    simp [h.fderiv_eq]
  · have h : f =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [continuous_snd.abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      exact h₁ y hy.le
    simp [h.fderiv_eq]

theorem material_on_bands (α d ν : ℝ) {U V : Point → Point} (p : Field)
    (h₀ : ∀ y : Point, |y.2| ≤ 7/10 → f y = 1)
    (h₁ : ∀ y : Point, 13/10 ≤ |y.2| → f y = 0)
    (he : ∀ y : Point, 7/10 ≤ |y.2| → |y.2| ≤ 13/10 → U y = V y) :
    material α d ν U f p = material α d ν V f p := by
  funext y
  by_cases hy : 7/10 ≤ |y.2| ∧ |y.2| ≤ 13/10
  · simp only [material,advect,Pi.add_apply,he y hy.1 hy.2]
  have hx := flat_vertical (x := y) h₀ h₁ (by
    rcases lt_or_ge |y.2| (7/10) with h|h
    · exact Or.inl h
    · exact Or.inr (lt_of_not_ge (fun h' => hy ⟨h,h'⟩)))
  simp [material,advect,hx]

theorem accurate_vector_iff (α d ν R M : ℝ) (U : Point → Point) (g p : Field)
    (h₀ : ∀ y : Point, |y.2| ≤ 7/10 → f y = 1)
    (h₁ : ∀ y : Point, 13/10 ≤ |y.2| → f y = 0) :
    accurate α d ν R M (U + vector α d g) f p ↔
    accurate α d ν R M (U + velocity α d g) f p := by
  have he (y : Point) (h : 7/10 ≤ |y.2|) (h' : |y.2| ≤ 13/10) :
      (U + vector α d g) y = (U + velocity α d g) y := by
    rw [Pi.add_apply,vector_smul,ζ_one h h',one_smul,Pi.add_apply]
  unfold accurate
  rw [material_on_bands α d ν p h₀ h₁ he]

end GsqgSingular.BareTangent
