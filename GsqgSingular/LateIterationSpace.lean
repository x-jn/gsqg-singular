/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphCompare
public import GsqgSingular.Horizontal.VerticalSmooth

@[expose] public section

/-!
# A common coefficient space for varying clocks

Each path is extended constantly to the left of its own start.
The ambient norm sums the uniform total-order jet bounds. There is
no additional time or analytic weight in the target.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open scoped ComplexConjugate

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {W : Weights T}
  {G : Grid} {m : ℕ} {ε K : ℝ} {E : Set ℝ} [CompactSpace E]
  {P : Moving} {A : Type*} [TopologicalSpace A]

def Parity {J : ℝ≥0∞} (σ : ℂ) (u : Space G J W (domain ε) m) : Prop :=
  (∀ (j : ℤ) (t : T) (y : domain ε),
    value 0 (coeff u (-j) t) y = conj (value 0 (coeff u j t) y)) ∧
  ∀ (j : ℤ) (t : T) (y : domain ε),
    value 0 (coeff u (-j) t) (-(y:ℝ)) = σ * value 0 (coeff u j t) y

def uniform (T : Type*) [TopologicalSpace T] : Weights T where
  ω := 1
  ρ := 0
  w := 1
  ω_pos _ := zero_lt_one
  ρ_nonneg _ := le_rfl
  w_pos _ := zero_lt_one

abbrev Common (I : Set ℝ) [CompactSpace I] (G : Grid) (E : Set ℝ) [CompactSpace E] (m : ℕ) :=
  Space G 0 (uniform I) E m

variable (I : Set ℝ) [CompactSpace I]

def clamp (P : Moving) : C(I,P.Time) :=
  ⟨fun t => projIcc P.a 0 P.interval t,continuous_projIcc.comp continuous_subtypeVal⟩

theorem allowance_bound (P : Moving) (t : P.Time) : P.allowance t ≤ P.r₀ := by
  refine (P.allowance_mono t.property.2).trans_eq ?_
  rw [P.allowance_late (neg_nonpos.mpr P.Spos.le)]
  simp [Moving.r,Propagator.amplitude]

theorem pad_weight (k : ℝ) (u : C(P.Time,Jet E m)) :
    weight (uniform I) 0 k (u.comp (clamp I P)) ≤ P.r₀ * weight P.W (ENNReal.ofReal K) k u := by
  refine Weights.envelope_le _ _ _ (mul_nonneg P.rpos.le (weight_nonneg ..)) fun t => ?_
  let s := clamp I P t
  rw [factor_eq]
  change Real.exp (0 * height 0 k) / 1 * Horizontal.A 1 k (u s) ≤ _
  rw [zero_mul,Real.exp_zero,div_one,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.work_le K k u s) P.rpos.le)
  rw [Moving.work,← mul_assoc]
  refine le_mul_of_one_le_left (A_nonneg zero_le_one k _) ?_
  rw [← mul_div_assoc,one_le_div (P.allowance_pos _)]
  exact (allowance_bound P s).trans (le_mul_of_one_le_right P.rpos.le
    (Real.one_le_exp (mul_nonneg (P.W.ρ_nonneg _) (height_nonneg _ _))))

theorem pad_finite (u : P.Paths G K E m) :
    Capped.Finite G 0 (uniform I) (fun j => (coeff u j).comp (clamp I P)) :=
  Summable.of_nonneg_of_le (fun _ => weight_nonneg ..) (fun _ => pad_weight I ..)
    ((hasSum_weight u).summable.mul_left P.r₀)

def pad (u : P.Paths G K E m) : Common I G E m := (pad_finite I u).toSpace

theorem pad_coeff (u : P.Paths G K E m) (j : ℤ) :
    coeff (pad I u) j = (coeff u j).comp (clamp I P) := by
  rw [pad,Capped.Finite.coefficient]

theorem pad_apply (u : P.Paths G K E m) (j : ℤ) (t : I) :
    coeff (pad I u) j t = coeff u j (projIcc P.a 0 P.interval t) := by
  rw [pad_coeff]
  rfl

def Tracked {Q : A → Moving} (u : ∀ a, (Q a).Paths G K E m) : Prop :=
  Continuous (fun a => pad I (u a))

end GsqgSingular.LateIteration
