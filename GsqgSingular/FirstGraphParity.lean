/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphSource
public import GsqgSingular.GraphLevelResponseSymmetry
public import GsqgSingular.WeightedStepConj

@[expose] public section

/-!
# Symmetry and the mean in the correction space

Central reflection reverses both the horizontal frequency and the
vertical variable. The sign is positive for a potential and negative
for a graph. The selected response changes this sign while preserving
Hermitian symmetry. Only the zeroth jet is tested.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped ComplexConjugate
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Horizontal.Weights
open Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)
open Horizontal.KernelData (Hermitian)

variable (p : Scale) {G : Grid} {ε : ℝ} {M : ℕ} {c : ℂ}
    {u v : p.Layer G ε M}

def symmetric (c : ℂ) (G : Grid) (ε : ℝ) (M : ℕ) : Set (p.Layer G ε M) :=
  {u | ∀ (i : ℤ) (t : p.J) (y : domain ε),
    value 0 (p.raw u (-i) t) y = conj (value 0 (p.raw u i t) y) ∧
    value 0 (p.raw u (-i) t) (-y.val) = c * value 0 (p.raw u i t) y}

theorem value_zero (y : ℝ) : value 0 (0 : Jet (domain ε) M) y = 0 := by
  simpa only [sub_self,Pi.sub_apply] using congrFun
    (value_sub 0 (0 : Jet (domain ε) M) 0) y

theorem symmetric_zero : (0 : p.Layer G ε M) ∈ p.symmetric c G ε M := by
  intro i t y
  simp [p.raw_zero,value_zero]

theorem continuous_value (i : ℤ) (t : p.J) (y : ℝ) :
    Continuous (fun u : p.Layer G ε M => value 0 (p.raw u i t) y) := by
  by_cases hy : y ∈ domain ε
  · simp only [value,Compactness.rep_of_mem _ hy]
    exact ((component (domain ε) M 0).continuous.comp
      ((p.continuous_raw (G := G) (E := domain ε) (M := M) i).eval continuous_const)).eval continuous_const
  · simp [value,Compactness.rep,hy]
    exact continuous_const

theorem symmetric_closed : IsClosed (p.symmetric c G ε M) := by
  simp only [symmetric,ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro y
  rw [ofPred_and]
  exact (isClosed_eq (p.continuous_value (G := G) (ε := ε) (M := M) (-i) t y) (Complex.continuous_conj.comp
    (p.continuous_value (G := G) (ε := ε) (M := M) i t y))).inter
    (isClosed_eq (p.continuous_value (G := G) (ε := ε) (M := M) (-i) t (-y.val))
      ((continuous_const (y := c)).mul (p.continuous_value (G := G) (ε := ε) (M := M) i t y)))

theorem symmetric_add (hu : u ∈ p.symmetric c G ε M) (hv : v ∈ p.symmetric c G ε M) :
    u+v ∈ p.symmetric c G ε M := by
  intro i t y
  simp only [p.raw_add,add_apply,value_add,Pi.add_apply,
    (hu i t y).1,(hu i t y).2,(hv i t y).1,(hv i t y).2,map_add,mul_add,and_self]

theorem symmetric_sub (hu : u ∈ p.symmetric c G ε M) (hv : v ∈ p.symmetric c G ε M) :
    u-v ∈ p.symmetric c G ε M := by
  intro i t y
  simp only [p.raw_sub,sub_apply,value_sub,Pi.sub_apply,
    (hu i t y).1,(hu i t y).2,(hv i t y).1,(hv i t y).2,map_sub,mul_sub,and_self]

theorem raw_project (u : p.Layer G ε M) (i : ℤ) :
    p.raw (project u) i = if G.freq i = 0 then 0 else p.raw u i := by
  have h : coeff (project u) (G.freq i) = Mixed.nonzero (coeff u) (G.freq i) :=
    Mixed.ae_atoms_iff.mp (project_coeff u) i
  rw [raw,h]
  split
  next hz => rw [hz,Mixed.nonzero_zero]
  next hn => exact Mixed.nonzero_apply _ hn

theorem symmetric_project (hu : u ∈ p.symmetric c G ε M) :
    project u ∈ p.symmetric c G ε M := by
  intro i t y
  by_cases h : G.freq i = 0
  · simp [p.raw_project,G.freq_neg,h,value_zero]
  · simpa only [p.raw_project,G.freq_neg,neg_eq_zero,ite_eq_right h] using hu i t y

theorem symmetric_iff :
    u ∈ p.symmetric c G ε M ↔ Hermitian u ∧
      ∀ t : p.J, ∀ᵐ k ∂G.measure, ∀ y ∈ domain ε,
        value 0 (coeff u (-k) t) (-y) = c * value 0 (coeff u k t) y := by
  constructor
  · intro h
    constructor
    · apply Mixed.ae_atoms_iff.mpr
      intro i t y
      change value 0 (coeff u (-G.freq i) t) y = _
      rw [← G.freq_neg]
      exact (h i t y).1
    · intro t
      apply Mixed.ae_atoms_iff.mpr
      intro i y hy
      change value 0 (coeff u (-G.freq i) t) (-y) = _
      rw [← G.freq_neg]
      exact (h i t ⟨y,hy⟩).2
  · rintro ⟨h₁,h₂⟩ i t y
    unfold raw
    rw [G.freq_neg]
    exact ⟨(Mixed.ae_atoms_iff.mp h₁) i t y,(Mixed.ae_atoms_iff.mp (h₂ t)) i y y.property⟩

theorem odd_iff : u ∈ p.symmetric (-1) G ε M ↔ Hermitian u ∧
    ∀ t, Time.OddAt u t := by
  rw [p.symmetric_iff]
  simp only [neg_one_mul,Time.OddAt]

theorem even_iff : u ∈ p.symmetric 1 G ε M ↔ Hermitian u ∧
    ∀ t : p.J, ∀ᵐ k ∂G.measure, ∀ y ∈ domain ε,
      value 0 (coeff u (-k) t) (-y) = value 0 (coeff u k t) y := by
  rw [p.symmetric_iff]
  simp only [one_mul]

theorem mode_symmetric (hu : u ∈ p.symmetric c G ε M) (i : ℤ) (s : p.I) (y : domain ε) :
    value 0 (p.mode u (-i) s) y = conj (value 0 (p.mode u i s) y) ∧
    value 0 (p.mode u (-i) s) (-y.val) = c * value 0 (p.mode u i s) y :=
  hu i (p.clock s) y

theorem bar_value (z : Jet (domain ε) M) (y : domain ε) :
    value 0 (barJet z) y = conj (value 0 z y) := by
  rw [value,value,Compactness.rep_of_mem _ y.property,Compactness.rep_of_mem _ y.property]
  exact component_barJet _ _ _

theorem mode_bar (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (hu : u ∈ p.symmetric c G ε M) (i : ℤ) :
    p.mode u (-i) = barPath (p.mode u i) := by
  obtain ⟨hP,hD⟩ := domain_geometry hε hε'
  refine ContinuousMap.ext fun s => coord_zero_injective _ _ hP hD
    (ContinuousMap.ext fun y => ?_)
  have h := (p.mode_symmetric hu i s y).1
  rw [← bar_value] at h
  rw [value,value,Compactness.rep_of_mem _ y.property,Compactness.rep_of_mem _ y.property,
    component_eq _ _ (Nat.zero_le _)] at h
  exact h

theorem mode_even (hu : u ∈ p.symmetric 1 G ε M) (i : ℤ) :
    ∀ s : p.I, ∀ y ∈ domain ε,
      value 0 (p.mode u i s) (-y) = conj (value 0 (p.mode u i s) y) := by
  intro s y hy
  have h := (p.mode_symmetric hu (-i) s ⟨y,hy⟩).2
  rw [neg_neg,one_mul] at h
  exact h.trans (p.mode_symmetric hu i s ⟨y,hy⟩).1

theorem solver_symmetry (hε : 0 < ε) (hε' : ε ≤ 1/10)
    {F : p.Modes (domain ε) M}
    (hb : ∀ k g, F (-k) (barPath g) = barPath (F k g))
    (ho : ∀ k (g : C(p.I,Jet (domain ε) M)), (∀ t, ∀ y ∈ domain ε,
      value 0 (g t) (-y) = conj (value 0 (g t) y)) →
      ∀ t, ∀ y ∈ domain ε, value 0 (F k g t) (-y) = -conj (value 0 (F k g t) y))
    (hv : ∀ i, p.mode v i = F (G.freq i) (p.mode u i))
    (hu : u ∈ p.symmetric 1 G ε M) :
    v ∈ p.symmetric (-1) G ε M := by
  intro i t y
  obtain ⟨s,rfl⟩ := p.clock.surjective t
  change value 0 (p.mode v (-i) s) y = conj (value 0 (p.mode v i s) y) ∧
    value 0 (p.mode v (-i) s) (-y.val) = (-1:ℂ) * value 0 (p.mode v i s) y
  have he : value 0 (p.mode v (-i) s) y = conj (value 0 (p.mode v i s) y) := by
    rw [hv,hv,G.freq_neg,p.mode_bar hε hε' hu,hb,barPath_apply,bar_value]
  refine ⟨he,?_⟩
  have h := ho (G.freq (-i)) _ (p.mode_even hu (-i)) s y y.property
  rw [← hv] at h
  simp [h,he]

end GsqgSingular.FirstGraph.Scale
