/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphParity
public import GsqgSingular.FirstGraphReflect

@[expose] public section

/-!
# Single-frequency identities for the product pushforward

The resolution of a test at a lattice point is an ordinary summable
series over all tuples. Horizontal reflection acts by negating every
integer of that tuple, including the zero tuple.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped ComplexConjugate
namespace GsqgSingular.FirstGraph
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.Capped (Grid)

variable {ι : Type*} [Fintype ι] {G : Grid}

theorem atom_sum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {F : (ι → ℝ) → X} {g : ℝ → X}
    (hi : Integrable F (GraphKernel.frequencies ι G.measure))
    (ht : Tests (GraphKernel.frequencies ι G.measure) (fun k => ∑ j, k j) F G.measure g)
    (i : ℤ) :
    HasSum (fun k : ι → ℤ => if ∑ j, k j = i then F (fun j => G.freq (k j)) else 0)
      (g (G.freq i)) := by
  let : NormedSpace ℝ X := .restrictScalars ℝ ℂ X
  let a := G.freq i
  let φ : ℝ → ℂ := ({a} : Set ℝ).indicator (fun _ => 1)
  let s := {k : ι → ℝ | ∑ j, k j = a}
  have ha : G.measure {a} = 1 := Mixed.atoms_singleton (Mixed.firstGrid G.N G.positive) i
  have hm : Measurable φ := measurable_const.indicator (measurableSet_singleton _)
  have hb : ∀ t, ‖φ t‖ ≤ 1 := by
    intro t
    by_cases h : t = a <;> simp [φ,h]
  have hs : MeasurableSet s :=
    measurableSet_eq_fun (by fun_prop : Measurable fun k : ι → ℝ => ∑ j, k j) measurable_const
  have he : (fun k => φ (∑ j, k j) • F k) = s.indicator F := by
    funext k
    by_cases h : ∑ j, k j = a <;> simp [φ,s,h]

  have hg : (fun t => φ t • g t) = ({a} : Set ℝ).indicator g := by
    funext t
    by_cases h : t = a <;> simp [φ,h]
  have ht' := ht φ hm hb
  rw [he,hg,integral_indicator (measurableSet_singleton _),integral_singleton,
    measureReal_def,ha] at ht'
  simp only [ENNReal.toReal_one,one_smul] at ht'
  have h := G.tuples (hi.indicator hs)
  rw [ht'] at h
  simpa only [indicator_apply,s,mem_ofPred_eq,a,← G.freq_sum,G.freq_injective.eq_iff] using h

namespace Scale

variable (p : Scale) {ε : ℝ} {M : ℕ}

theorem domain_reflect {y : ℝ} (hy : y ∈ domain ε) : -y ∈ domain ε := by
  rcases hy with h | h
  · exact Or.inr ⟨by linarith only [h.2],by linarith only [h.1]⟩
  · exact Or.inl ⟨by linarith only [h.2],by linarith only [h.1]⟩

theorem value_map {ι : Type*} {f : ι → C(p.J,Jet (domain ε) M)}
    {x : C(p.J,Jet (domain ε) M)} (h : HasSum f x) (t : p.J) {y : ℝ} (hy : y ∈ domain ε) :
    HasSum (fun k => value 0 (f k t) y) (value 0 (x t) y) := by
  simp only [value,Compactness.rep_of_mem _ hy]
  let L := (ContinuousMap.evalCLM ℂ (⟨y,hy⟩ : domain ε)).comp
    ((component (domain ε) M 0).comp (ContinuousMap.evalCLM ℂ t))
  exact L.hasSum h

theorem symmetric_sum {F : (ι → ℤ) → C(p.J,Jet (domain ε) M)}
    {u : p.Layer G ε M}
    (h : ∀ i, HasSum (fun k : ι → ℤ => if ∑ j, k j = i then F k else 0) (p.raw u i))
    (hc : ∀ k t (y : domain ε), value 0 (F (-k) t) y = conj (value 0 (F k t) y))
    (hr : ∀ k t (y : domain ε), value 0 (F (-k) t) (-y.val) = value 0 (F k t) y) :
    u ∈ p.symmetric 1 G ε M := by
  intro i t y
  have hi := (Equiv.neg (ι → ℤ)).hasSum_iff.mpr (h (-i))
  have h₀ := p.value_map (h i) t y.property
  constructor
  · have h₁ := p.value_map hi t y.property
    have h₂ := Complex.conjCLE.toContinuousLinearMap.hasSum h₀
    refine h₁.tsum_eq.symm.trans (Eq.trans (tsum_congr fun k => ?_) h₂.tsum_eq)
    have he : (∑ j, (-k) j) = -∑ j, k j := by simp
    simp only [Function.comp_apply,Equiv.neg_apply,he,neg_inj]
    split
    · exact hc _ _ _
    · simp [value_zero]
  · rw [one_mul]
    have h₁ := p.value_map hi t (domain_reflect y.property)
    refine h₁.tsum_eq.symm.trans (Eq.trans (tsum_congr fun k => ?_) h₀.tsum_eq)
    have he : (∑ j, (-k) j) = -∑ j, k j := by simp
    simp only [Function.comp_apply,Equiv.neg_apply,he,neg_inj]
    split
    · exact hr _ _ _
    · simp [value_zero]

omit [Fintype ι] in
theorem symmetric_inputs {u : ι → p.Layer G ε M}
    (h : ∀ i, u i ∈ p.symmetric (-1) G ε M) (k : ι → ℤ) (t : p.J) :
    let x := fun i => value 0 (p.raw (u i) (k i) t)
    let y := fun i => value 0 (p.raw (u i) ((-k) i) t)
    y = (fun i r => conj (x i r)) ∧ y = (fun i => GraphKernel.oddInput (x i)) := by
  intro x y
  constructor
  · funext i r
    by_cases hr : r ∈ domain ε
    · exact (h i (k i) t ⟨r,hr⟩).1
    · simp [x,y,value,Compactness.rep,hr]
  · funext i r
    by_cases hr : -r ∈ domain ε
    · have he := (h i (k i) t ⟨-r,hr⟩).2
      simp only [neg_neg,neg_one_mul] at he
      exact he
    · have hr' : r ∉ domain ε := fun hi => hr (domain_reflect hi)
      simp [x,y,GraphKernel.oddInput,value,Compactness.rep,hr,hr']

end Scale
end GsqgSingular.FirstGraph
