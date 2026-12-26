/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphActual
public import GsqgSingular.LateGraphSlice

@[expose] public section

/-!
# A common power of Q for the three norms and both generators

The diagonal operator acts on each of the two time intervals before
their prices are added. This gives the same bound on the sum as on
each interval.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 760000
open Set Real Filter
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet Capped Propagator StripTimes
open scoped Moving

variable {P : Moving} {K E α ε Q : ℝ} {m : ℕ} {G : Grid}
  {φ : ℝ → ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem Moving.Diagonal.work_bound {V : Set ℝ} [CompactSpace V]
    (D : Moving.Diagonal P V m) (u : P.Paths G K V m) :
    P.workMass (D.act G K u) ≤ D.cost * P.workMass u := by
  rw [Moving.workMass,Moving.workMass,mul_add]
  exact add_le_add (D.slice_bound P.I u) (D.slice_bound P.J u)

namespace Range

theorem Bounded.maximum {I : Range} {x y : Price E} (hx : I.Bounded x) (hy : I.Bounded y) :
    I.Bounded (fun l A => max (x l A) (y l A)) := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  refine ⟨max n m,?_⟩
  filter_upwards [hn,hm] with l hl hl' A hA
  obtain ⟨ha,hx⟩ := hl A hA
  have hy := (hl' A hA).2
  exact ⟨ha.trans (le_max_left _ _),max_le
    (hx.trans (pow_le_pow_right₀ (q_ge_one _) (le_max_left _ _)))
    (hy.trans (pow_le_pow_right₀ (q_ge_one _) (le_max_right _ _)))⟩

theorem common_price (I : Range) (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (b c : ℕ) :
    ∃ n : ℕ, ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi →
      ∀ (O : Observation (domain ε) m H) {G : Grid} {K : ℝ}
        (u : (A.clock α b c).Paths G K (domain ε) m),
        let P := A.clock α b c
        let C := q l ^ n
        (P.Z O).mass u ≤ C * P.workMass u ∧
        P.workMass u ≤ C * (P.Z O).mass u ∧
        P.Y O u ≤ C * P.workMass u ∧
        P.workMass u ≤ C * P.Y O u ∧
        P.workMass ((A.full w hm hp b c).act G K u) ≤ C * P.workMass u ∧
        ∀ {χ : ℝ → ℝ} (hχ : GraphKernel.Window χ) (d : ℝ),
          P.workMass ((A.cut w hm hp b c hχ d).act G K u) ≤ C * P.workMass u := by
  have h₁ := I.bound_const (E := E) (by positivity : 0 ≤ √2 + ((m:ℝ)+1))
  have h₂ := (I.bound_const (E := E) (by norm_num : (0:ℝ) ≤ 2)).mul (I.bound_jet α b c m)
  have h₃ := I.bound_source (E := E) α b c m
  have h₄ := I.bound_work (E := E) α b c m
  have h₅ := I.bound_operator (E := E) w hm hp b c
  obtain ⟨n,h⟩ := ((h₁.maximum h₂).maximum (h₃.maximum h₄)).maximum h₅
  refine ⟨n,?_⟩
  filter_upwards [h] with l hl A hA O G K u
  let P := A.clock α b c
  have hx := (hl A hA).2
  simp only [max_le_iff] at hx
  have hW := (norm_nonneg _).trans (P.workMass_compare u).1
  obtain ⟨ha,hb,hc,hd⟩ := P.compare O u
  refine ⟨ha.trans (mul_le_mul_of_nonneg_right hx.1.1.1 hW),
    hb.trans (mul_le_mul_of_nonneg_right hx.1.1.2 ((P.Z O).mass_nonneg u)),
    hc.trans (mul_le_mul_of_nonneg_right hx.1.2.1 hW),
    hd.trans (mul_le_mul_of_nonneg_right hx.1.2.2 (P.Y_nonneg O u)),
    ((A.full w hm hp b c).work_bound u).trans (mul_le_mul_of_nonneg_right hx.2 hW),?_⟩
  intro χ hχ d
  have he : (A.cut w hm hp b c hχ d).cost = (A.full w hm hp b c).cost :=
    (A.stretch α b c).same_cost w hm hp A.shearPath hχ d
  exact ((A.cut w hm hp b c hχ d).work_bound u).trans
    (mul_le_mul_of_nonneg_right (he.trans_le hx.2) hW)

end Range
end GsqgSingular.LateGraph
