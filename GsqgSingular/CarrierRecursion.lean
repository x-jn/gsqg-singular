/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierHomology

@[expose] public section

/-!
# The finite polynomial of the growing displacement

The defining equations contain the nonlinear potential of the *final*
table of coefficients. Their triangularity is proved from the amplitude
degree of a tuple. In particular the highest retained order can be
extended without changing any lower coefficient.
-/

noncomputable section
namespace GsqgSingular.Carrier
open Finset
open scoped ComplexConjugate

/-- The coefficient equations for a finite polynomial with prescribed seed.
The frequency support, reality and odd symmetry will be consequences. -/
structure Solution (α ε ω μ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℂ) (p : ℕ) (Z : Coeff) :
    Prop where
  initial : Z 0 = 0
  first : Z 1 = seed ε f
  finite : ∀ j, p < j → Z j = 0
  regular : ∀ j k, Regular ε (Z j k)
  equation : ∀ j ∈ Icc 1 p, ∀ k, Equation α ε ω μ φ j k (form α ε ω φ p Z j k) (Z j k)

variable {α ε ω μ : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {p q j : ℕ} {k : ℤ} {Z V : Coeff}

theorem form_agree (hp : j-1 ≤ p) (hq : j-1 ≤ q)
    (he : ∀ i < j, Z i = V i) :
    form α ε ω φ p Z j k = form α ε ω φ q V j k := by
  rw [form_stable hp, form_stable hq (Z := V)]
  exact form_congr fun i hi l => congrFun (he i hi) l

namespace Solution

variable (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (r : Resolves α ε ω μ φ)

include s

theorem potential (H : Region α ε ω φ) (j : ℕ) (k : ℤ) :
    Regular ε (form α ε ω φ p Z j k) :=
  H.form_regular fun i _ => s.regular i

include H r

/-- Two finite choices with the same seed agree up to the lower cutoff. -/
theorem agree (t : Solution α ε ω μ φ f q V) (hj : j ≤ p) (hj' : j ≤ q) :
    Z j = V j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hz : j = 0
    · rw [hz,s.initial,t.initial]
    by_cases h₁ : j = 1
    · rw [h₁,s.first,t.first]
    funext l
    have eq := t.equation j (mem_Icc.mpr ⟨by omega,hj'⟩) l
    have he : form α ε ω φ p Z j l = form α ε ω φ q V j l :=
      form_agree (by omega) (by omega) fun i hi => ih i hi (by omega) (by omega)
    rw [← he] at eq
    exact (r j (by omega) l _ (s.potential H j l)).unique
      ⟨s.regular j l, s.equation j (mem_Icc.mpr ⟨by omega,hj⟩) l⟩
      ⟨t.regular j l, eq⟩

theorem unique (t : Solution α ε ω μ φ f p V) : Z = V := by
  funext j
  by_cases hj : j ≤ p
  · exact s.agree H r t hj hj
  · rw [s.finite j (by omega),t.finite j (by omega)]

theorem support (hk : k ∉ harmonics j) : Z j k = 0 := by
  by_cases hz : j = 0
  · rw [hz,s.initial]; rfl
  by_cases h₁ : j = 1
  · subst j
    rw [s.first,seed_out hk]
  by_cases hp : p < j
  · rw [s.finite j hp]; rfl
  have he : Equation α ε ω μ φ j k (form α ε ω φ p Z j k) 0 := by
    by_cases h : k = 0
    · subst k
      exact Equation.mean α ε ω μ φ j _
    have h' : k ∉ shell j := fun hi => hk (mem_harmonics.mpr ⟨h,hi⟩)
    rw [form_zero h']
    exact Equation.zero α ε ω μ φ j k
  exact (r j (by omega) k _ (s.potential H j k)).unique
    ⟨s.regular j k, s.equation j (mem_Icc.mpr ⟨by omega,by omega⟩) k⟩
    ⟨Regular.zero ε,he⟩

theorem band (hne : Z j k ≠ 0) :
    1 ≤ j ∧ j ≤ p ∧ k ≠ 0 ∧ |k| ≤ (j : ℤ) ∧ k ≡ (j : ℤ) [ZMOD 2] := by
  have hk : k ∈ harmonics j := Classical.byContradiction fun h => hne (s.support H r h)
  obtain ⟨h₁,h₂⟩ := mem_harmonics.mp hk
  obtain ⟨h₃,h₄⟩ := mem_shell.mp h₂
  refine ⟨?_,?_,h₁,h₃,h₄⟩
  · rw [abs_le] at h₃
    omega
  · exact le_of_not_gt fun hj => hne (by rw [s.finite j hj]; rfl)

theorem mean (j : ℕ) : Z j 0 = 0 :=
  s.support H r fun h => (mem_harmonics.mp h).1 rfl

theorem no_quadratic_fundamental (hk : |k| = 1) : Z 2 k = 0 := by
  apply s.support H r
  rw [harmonics_two]
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl) <;> norm_num at hk

theorem symmetry (hf : Band.SmoothWave ε φ (α-1) ω μ f) (j : ℕ) :
    (∀ k y, Z j (-k) y = conj (Z j k y)) ∧
      (∀ k y, Z j k (-y) = -conj (Z j k y)) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hz : j = 0
    · simp [hz,s.initial]
    by_cases h₁ : j = 1
    · rw [h₁,s.first]
      exact ⟨seed_conj ε f,Region.seed_reflect hf⟩
    by_cases hp : p < j
    · simp [s.finite j hp]
    have hj : j ∈ Icc 1 p := mem_Icc.mpr ⟨by omega,by omega⟩
    have hreg : ∀ i < j, ∀ l, Regular ε (Z i l) := fun i _ => s.regular i
    have hconj (k : ℤ) (y : ℝ) :
        form α ε ω φ p Z j (-k) y = conj (form α ε ω φ p Z j k y) :=
      H.form_conj hreg (fun i hi => (ih i hi).1) k y
    have hreflect (k : ℤ) (y : ℝ) :
        form α ε ω φ p Z j k (-y) = conj (form α ε ω φ p Z j k y) :=
      H.form_reflect hreg (fun i hi => (ih i hi).2) k y
    have hu (k : ℤ) (g : ℝ → ℂ) (hg : Regular ε g)
        (he : Equation α ε ω μ φ j (-k) (form α ε ω φ p Z j (-k)) g) :
        Z j (-k) = g :=
      (r j (by omega) (-k) _ (s.potential H j (-k))).unique
        ⟨s.regular j (-k),s.equation j hj (-k)⟩ ⟨hg,he⟩
    have hr (k : ℤ) : Z j (-k) = fun y => conj (Z j k y) := by
      apply hu k _ ((s.regular j k).conjugate H.small H.upper)
      rw [funext (hconj k)]
      exact (s.equation j hj k).conjugate
    refine ⟨fun k y => congrFun (hr k) y, fun k y => ?_⟩
    have ho : Z j (-k) = fun t => -Z j k (-t) := by
      apply hu k _ ((s.regular j k).reflect H.small H.upper).neg
      have he : form α ε ω φ p Z j (-k) = fun t => form α ε ω φ p Z j k (-t) :=
        funext fun t => (hconj k t).trans (hreflect k t).symm
      rw [he]
      exact (s.equation j hj k).reflect
    exact neg_eq_iff_eq_neg.mp (congrFun (ho.symm.trans (hr k)) y)

end Solution

/-- Extension by one coefficient at *all* frequencies. No support,
reality, or reflection constraints are imposed on the inverse. -/
theorem extend_solution (H : Region α ε ω φ) (r : Resolves α ε ω μ φ)
    (hp : 1 ≤ p) (s : Solution α ε ω μ φ f p Z) :
    ∃ V, Solution α ε ω μ φ f (p+1) V ∧ (∀ j ≤ p, V j = Z j) := by
  choose g hg using fun k => (r (p+1) (by omega) k _ (s.potential H (p+1) k)).exists
  let V : Coeff := fun j => if j = p+1 then g else Z j
  have he (j : ℕ) (h : j ≤ p) : V j = Z j := ite_eq_right (by omega)
  refine ⟨V,⟨(he 0 (by omega)).trans s.initial,(he 1 hp).trans s.first,?_,?_,?_⟩,he⟩
  · intro j hj
    unfold V
    rw [ite_eq_right (by omega : j ≠ p+1),s.finite j (by omega)]
  · intro j k
    unfold V
    split
    · exact (hg k).1
    · exact s.regular _ _
  · intro j hj k
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    have ha : form α ε ω φ (p+1) V j k = form α ε ω φ p Z j k :=
      form_agree (by omega) (by omega) fun i hi => he _ (by omega)
    rw [ha]
    by_cases h : j = p+1
    · subst j
      have hv : V (p+1) = g := ite_eq_left rfl
      rw [hv]
      exact (hg k).2
    · rw [he j (by omega)]
      exact s.equation j (mem_Icc.mpr ⟨h₁,by omega⟩) k

theorem solution_of_resolves (H : Region α ε ω φ) (r : Resolves α ε ω μ φ)
    (hf : Band.SmoothWave ε φ (α-1) ω μ f) (hp : 1 ≤ p) :
    ∃! Z, Solution α ε ω μ φ f p Z := by
  have hex : ∃ Z, Solution α ε ω μ φ f p Z := by
    induction p,hp using Nat.le_induction with
    | base =>
      let Z : Coeff := fun j => if j = 1 then seed ε f else 0
      refine ⟨Z, by simp [Z],by simp [Z],fun j hj => ite_eq_right (by omega),?_,?_⟩
      · intro j k
        unfold Z
        split
        · exact H.seed_regular hf k
        · exact Regular.zero _
      · intro j hj k
        have he : j = 1 := by simpa using hj
        subst j
        rw [form_low (by decide : 1 < 2)]
        simpa [Z] using H.seed_equation hf k
    | succ j hj ih =>
      obtain ⟨Z,hZ⟩ := ih
      obtain ⟨V,hV,_⟩ := extend_solution H r hj hZ
      exact ⟨V,hV⟩
  obtain ⟨Z,hZ⟩ := hex
  exact ⟨Z,hZ,fun V hV => hV.unique H r hZ⟩

end GsqgSingular.Carrier
