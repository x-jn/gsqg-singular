/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphMass
public import GsqgSingular.FirstGraphShift

@[expose] public section

/-!
# Source controls for the first-strip solver

The ordinary comparison is sufficient for the periodic and exterior
errors and for the quadratic remainder. For the tangent to the
nonlinear potential the shifted estimate must be used instead.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Propagator WeightedStep
open Horizontal.Capped (Grid)

variable (p : Scale) {G : Grid} {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : Jet E M →L[ℝ] H) {C : ℝ}

def a (u : p.Path G E M) (i : ℤ) := p.L^78 * p.energy ι (G.freq i) (p.mode u i)

def aj (u : p.Path G E M) (i : ℤ) (j : ℕ) :=
  p.L^78 * p.jet (G.freq i) (p.mode u i) j

def line (u : p.Path G E M) (i : ℤ) :=
  price M p.L 1 0 (G.freq i) (p.a ι u i) 0 (p.aj u i)

def bill (u : p.Path G E M) := ∑' i, p.line ι u i

def sourceCost (M : ℕ) (C : ℝ) := p.L^78 * p.upperCost M C

theorem a_nonneg (u : p.Path G E M) (i : ℤ) : 0 ≤ p.a ι u i :=
  mul_nonneg (pow_nonneg p.pos.le _) (p.energy_nonneg _ _ _)

theorem aj_nonneg (u : p.Path G E M) (i : ℤ) (j : ℕ) : 0 ≤ p.aj u i j :=
  mul_nonneg (pow_nonneg p.pos.le _) (p.jet_nonneg _ _ _)

theorem line_nonneg (u : p.Path G E M) (i : ℤ) : 0 ≤ p.line ι u i :=
  price_nonneg p.pos zero_le_one le_rfl (p.a_nonneg _ _ _) le_rfl (fun _ _ => p.aj_nonneg _ _ _)

theorem bill_nonneg (u : p.Path G E M) : 0 ≤ p.bill ι u :=
  tsum_nonneg (p.line_nonneg _ _)

theorem sourceCost_nonneg (M : ℕ) (hc : 0 ≤ C) : 0 ≤ p.sourceCost M C :=
  mul_nonneg (pow_nonneg p.pos.le _) (p.upperCost_nonneg _ hc)

theorem a_add (u v : p.Path G E M) (i : ℤ) :
    p.a ι (u+v) i ≤ p.a ι u i + p.a ι v i := by
  rw [a,a,a,p.mode_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (p.energy_add _ _ _ _) (pow_nonneg p.pos.le _)

theorem aj_add (u v : p.Path G E M) (i : ℤ) (j : ℕ) :
    p.aj (u+v) i j ≤ p.aj u i j + p.aj v i j := by
  rw [aj,aj,aj,p.mode_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (p.jet_add _ _ _ _) (pow_nonneg p.pos.le _)

theorem line_add (u v : p.Path G E M) (i : ℤ) :
    p.line ι (u+v) i ≤ p.line ι u i + p.line ι v i := by
  have hl := p.pos
  simp only [line,price,zero_mul,add_zero]
  rw [add_add_add_comm (_ * _) _ (_ * _),← mul_add,
    ← mul_add (1 / p.L^37),← Finset.sum_add_distrib]
  exact add_le_add (mul_le_mul_of_nonneg_left (p.a_add _ _ _ _) (rate_nonneg p.pos _))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => p.aj_add _ _ _ _)) (by positivity))

section

variable (hc : 0 ≤ C) (hι : Dominated ι C)
include hc hι

theorem controls (u : p.Path G E M) :
    Summable (fun i => p.a ι u i + ∑ j ∈ Finset.range (M+1), p.aj u i j) ∧
    (∑' i, (p.a ι u i + ∑ j ∈ Finset.range (M+1), p.aj u i j)) ≤ p.sourceCost M C * ‖u‖ := by
  have h (i : ℤ) : p.a ι u i + (∑ j ∈ Finset.range (M+1), p.aj u i j) ≤
      p.sourceCost M C * p.W.envelope (G.freq i) (p.raw u i) := by
    unfold a aj sourceCost mode
    rw [← Finset.mul_sum,← mul_add,mul_assoc (_ ^ _) (p.upperCost M C)]
    exact mul_le_mul_of_nonneg_left (p.all_bound ι hc hι _ _) (pow_nonneg p.pos.le _)
  have hs := (p.ordinary u).mul_left (p.sourceCost M C)
  have hi := Summable.of_nonneg_of_le (fun i => add_nonneg (p.a_nonneg _ u i)
    (Finset.sum_nonneg fun _ _ => p.aj_nonneg _ _ _)) h hs.summable
  exact ⟨hi,hasSum_le h hi.hasSum hs⟩

theorem price_bounds (u : p.Path G E M) :
    Summable (p.line ι u) ∧ p.bill ι u ≤ p.sourceCost M C * ‖u‖ :=
  price_plain G p.one_le (p.a_nonneg ι u) (fun i j _ => p.aj_nonneg u i j)
    (p.controls ι hc hι u).1 (p.controls ι hc hι u).2

theorem bill_add (u v : p.Path G E M) :
    p.bill ι (u+v) ≤ p.bill ι u + p.bill ι v :=
  hasSum_le (p.line_add ι u v) (p.price_bounds ι hc hι (u+v)).1.hasSum
    ((p.price_bounds ι hc hι u).1.hasSum.add (p.price_bounds ι hc hι v).1.hasSum)

theorem bill_sub_le (u v : p.Path G E M) :
    p.bill ι u ≤ p.bill ι v + p.sourceCost M C * ‖u-v‖ := by
  have h := p.bill_add ι hc hι v (u-v)
  rw [add_comm v,sub_add_cancel] at h
  exact h.trans (add_le_add le_rfl (p.price_bounds ι hc hι _).2)

theorem jet_controls (u : p.Path G E M) :
    Summable (fun i => ∑ j ∈ Finset.range (M+1), p.aj u i j) := by
  exact Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => p.aj_nonneg _ _ _)
    (fun i => le_add_of_nonneg_left (p.a_nonneg ι u i)) (p.controls ι hc hι u).1

theorem shifted {A B D : ℝ} (hA : 0 ≤ A) (u z : p.Path G E M) {e : ℤ → ℝ}
    (he : ∀ i, 0 ≤ e i) (hs : Summable e) (he' : (∑' i, e i) ≤ D * p.mass ι z)
    (hen : ∀ i, p.a ι u i ≤ A *
      (p.energy ι (G.freq (i-G.N)) (p.mode z (i-G.N)) +
       p.energy ι (G.freq (i+G.N)) (p.mode z (i+G.N))) + e i)
    (hj : (∑' i, ∑ j ∈ Finset.range (M+1), p.aj u i j) ≤ B * p.mass ι z) :
    p.bill ι u ≤ slope p.L A D B * p.mass ι z :=
  (price_pair p.large hA (p.hasSum ι hc hι z)
    (fun i => ⟨p.energy_nonneg ι (G.freq i) (p.mode z i),p.discounted_le _ _ _⟩)
    (fun i => ⟨p.a_nonneg ι u i,hen i⟩) he hs he' (fun i j _ => p.aj_nonneg u i j)
    (p.jet_controls ι hc hι u) hj).2

end

end GsqgSingular.FirstGraph.Scale
