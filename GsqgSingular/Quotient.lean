/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Quotient.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Spec
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section

/-!
# Lifts, representatives, and the shape of the datum

The lift convention in §6 identifies the physical torus in
`in:eq` with two copies of the **angular** additive circle. We use a half-open
square to pick representatives and the closed square for extrema. Section 7
requires the exclusion of one point on the torus from the strict comparison.
Its preimage in the plane is the whole lattice.
-/

noncomputable section

open Set
open scoped ENNReal
namespace GsqgSingular.Quotient

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

abbrev Circle := AddCircle (2 * Real.pi)
abbrev Torus := Circle × Circle

/-- The canonical map from the plane to the two circles. -/
def project : Point →+ Torus where
  toFun x := ((x.1 : Circle), (x.2 : Circle))
  map_add' _ _ := rfl
  map_zero' := rfl

theorem project_quotient : IsOpenQuotientMap project := by
  have h : IsOpenQuotientMap ((↑) : ℝ → Circle) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact h.prodMap h

theorem project_zero_iff (x : Point) : project x = 0 ↔ x ∈ range lattice := by
  change ((x.1 : Circle), (x.2 : Circle)) = (0, 0) ↔ _
  rw [Prod.mk.injEq, AddCircle.coe_eq_zero_iff, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨(m, n), Prod.ext ?_ ?_⟩
    · exact (mul_comm _ _).trans hm
    · exact (mul_comm _ _).trans hn
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k.1, mul_comm _ _⟩, ⟨k.2, mul_comm _ _⟩⟩

theorem project_eq_iff (x y : Point) : project x = project y ↔ x - y ∈ range lattice := by
  rw [← project_zero_iff, map_sub, sub_eq_zero]

@[simp] theorem project_lattice (k : Mode) : project (lattice k) = 0 :=
  (project_zero_iff _).mpr ⟨k, rfl⟩

private theorem upper_corner : -Real.pi + 2 * Real.pi = Real.pi := by
  rw [two_mul, neg_add_cancel_left]

/-- The representative in [-π,π)². -/
def rep (z : Torus) : Point :=
  ((AddCircle.equivIco (2 * Real.pi) (-Real.pi) z.1).val,
   (AddCircle.equivIco (2 * Real.pi) (-Real.pi) z.2).val)

@[simp] theorem project_rep (z : Torus) : project (rep z) = z :=
  Prod.ext (AddCircle.coe_equivIco (a := -Real.pi) (y := z.1))
    (AddCircle.coe_equivIco (a := -Real.pi) (y := z.2))

theorem rep_mem (z : Torus) : rep z ∈ cell := by
  have h (w : Circle) :
      (AddCircle.equivIco (2 * Real.pi) (-Real.pi) w).val ∈ Ico (-Real.pi) Real.pi := by
    simpa only [upper_corner] using (AddCircle.equivIco (2 * Real.pi) (-Real.pi) w).property
  exact ⟨⟨(h z.1).1, (h z.2).1⟩, ⟨(h z.1).2.le, (h z.2).2.le⟩⟩

theorem exists_cell (x : Point) : ∃ y ∈ cell, ∃ k, x = y + lattice k := by
  obtain ⟨k, hk⟩ := (project_eq_iff x _).mp (project_rep (project x)).symm
  exact ⟨_, rep_mem (project x), k, (sub_eq_iff_eq_add'.mp hk.symm)⟩

variable {E : Type*}

theorem periodic_on_fibres {f : Point → E} (hf : Periodic f) {x y : Point}
    (h : project x = project y) : f x = f y := by
  obtain ⟨k, hk⟩ := (project_eq_iff x y).mp h
  rw [sub_eq_iff_eq_add'.mp hk.symm, hf]

/-- Descent using the selected square. Periodicity guarantees agreement
with every representative, including the other side of each seam. -/
def descend (f : Point → E) : Torus → E := f ∘ rep

theorem descend_project {f : Point → E} (hf : Periodic f) (x : Point) :
    descend f (project x) = f x := periodic_on_fibres hf (project_rep _)

theorem pull_periodic (g : Torus → E) : Periodic (g ∘ project) := by
  intro x k
  simp [Function.comp]

def liftEquiv (E : Type*) : (Torus → E) ≃ {f : Point → E // Periodic f} where
  toFun g := ⟨g ∘ project, pull_periodic g⟩
  invFun f := descend f.val
  left_inv g := funext fun z => congrArg g (project_rep z)
  right_inv f := Subtype.ext (funext (descend_project f.property))

theorem continuous_descend_iff [TopologicalSpace E] {f : Point → E} (hf : Periodic f) :
    Continuous (descend f) ↔ Continuous f := by
  have e : descend f ∘ project = f := funext (descend_project hf)
  rw [← project_quotient.continuous_comp_iff, e]

theorem even_iff {f : Point → E} (hf : Periodic f) :
    (∀ x, f (-x) = f x) ↔ ∀ z, descend f (-z) = descend f z := by
  constructor
  · intro he z
    exact (periodic_on_fibres hf (x := rep (-z)) (y := -rep z) (by simp)).trans (he _)
  · intro he x
    rw [← descend_project hf (-x), ← descend_project hf x, map_neg, he]

theorem strict_iff {f : Field} (hf : Periodic f) :
    (∀ x, x ∉ range lattice → f x < f 0) ↔
    ∀ z : Torus, z ≠ 0 → descend f z < descend f 0 := by
  have e : descend f 0 = f 0 := by simpa using descend_project hf 0
  constructor
  · intro hs z hz
    rw [e]
    exact hs (rep z) (by rwa [← project_zero_iff, project_rep])
  · intro hs x hx
    rw [← e, ← descend_project hf x]
    exact hs (project x) (fun h => hx ((project_zero_iff x).mp h))

section Derivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point → F}

theorem periodic_fderiv (hf : Periodic f) : Periodic (fderiv ℝ f) := by
  intro x k
  have e : (fun y => f (y + lattice k)) = f := funext fun y => hf y k
  rw [← fderiv_comp_add_right, e]

theorem periodic_iterated (hf : Periodic f) (n : ℕ) : Periodic (iteratedFDeriv ℝ n f) := by
  intro x k
  have e : (fun y => f (y + lattice k)) = f := funext fun y => hf y k
  rw [← iteratedFDeriv_comp_add_right, e]

end Derivatives

end GsqgSingular.Quotient
