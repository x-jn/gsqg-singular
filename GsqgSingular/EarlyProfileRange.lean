/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileResult
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Exact range on the early interval

Every trajectory can be continued in either direction to the end of
the interval. Hence every value of the prescribed trace is realized
at each time.
-/

noncomputable section
open Set
open scoped NNReal

namespace GsqgSingular.EarlyProfile

variable {S t r : ℝ} {W : Path} {v : Velocity} {n : ℕ} {K : ℝ≥0}

theorem Transport.range_eq (h : Transport S v W) (hs : Spatial S (n+1) W)
    (hv : Drift S K v) (ht : t ∈ Icc 0 S) (hr : r ∈ Icc 0 S) :
    Set.range (W t) = Set.range (W r) := by
  have hsub {a b : ℝ} (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) :
      Set.range (W a) ⊆ Set.range (W b) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨X,hX,hx⟩ := hv.through ⟨a,ha⟩ x
    refine ⟨X b,?_⟩
    have he := h.constant_path hs hX hb ha
    rw [show X a = x from hx] at he
    exact he
  exact Subset.antisymm (hsub ht hr) (hsub hr ht)

theorem Transport.range_Icc (h : Transport S v W) (hs : Spatial S (n+1) W)
    (hv : Drift S K v) (ha : Admissible S W) (ht : t ∈ Icc 0 S)
    (h₀ : 0 ∈ Set.range (W S)) (h₁ : 1 ∈ Set.range (W S)) :
    Set.range (W t) = Icc (0:ℝ) 1 := by
  have hS := right_mem_Icc.mpr (ht.1.trans ht.2)
  rw [h.range_eq hs hv ht hS]
  refine Subset.antisymm (range_subset_iff.mpr (ha.range S hS)) ?_
  obtain ⟨x,hx⟩ := h₀
  obtain ⟨y,hy⟩ := h₁
  simpa only [hx,hy] using intermediate_value_univ x y (ha.slice hS)

end GsqgSingular.EarlyProfile
