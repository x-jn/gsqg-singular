/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.GraphContinuous

@[expose] public section

/-!
# Smooth coefficients on the two closed components of the strip

The pointwise representative is fixed by extending by zero off E. No
regularity across the edges is required. Relative derivatives on E are
determined by the values up to and including its four endpoints.
-/

noncomputable section

namespace GsqgSingular.Carrier

open Set Horizontal Horizontal.VerticalJet
open scoped ComplexConjugate

abbrev Coeff := ℕ → ℤ → ℝ → ℂ

/-- Canonical extension of a coefficient. -/
def cut (ε : ℝ) (f : ℝ → ℂ) := (domain ε).indicator f

/-- One representative, simultaneously in every vertical jet space. -/
def Regular (ε : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ m : ℕ, ∃ u : Jet (domain ε) m, value 0 u = f

variable {ε y : ℝ} {f g : ℝ → ℂ} {m : ℕ}

theorem neg_mem_domain : -y ∈ domain ε ↔ y ∈ domain ε := by
  have H (z : ℝ) (hz : z ∈ domain ε) : -z ∈ domain ε := by
    rcases hz with hz | hz
    · right
      exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
    · left
      exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  exact ⟨fun h => by simpa using H _ h, H _⟩

theorem cut_inside (hy : y ∈ domain ε) : cut ε f y = f y :=
  indicator_of_mem hy _

theorem cut_outside (hy : y ∉ domain ε) : cut ε f y = 0 :=
  indicator_of_notMem hy _

theorem value_outside (u : Jet (domain ε) m) (hy : y ∉ domain ε) :
    value 0 u y = 0 := by
  simp [value, Compactness.rep, hy]

theorem value_inside (u : Jet (domain ε) m) (hy : y ∈ domain ε) :
    value 0 u y = coord (domain ε) m 0 u ⟨y,hy⟩ := by
  rw [value, Compactness.rep_of_mem _ hy, component_eq _ _ (Nat.zero_le _)]
  rfl

theorem value_eq_cut {u : Jet (domain ε) m} (h : EqOn (value 0 u) f (domain ε)) :
    value 0 u = cut ε f := by
  funext y
  by_cases hy : y ∈ domain ε
  · rw [cut_inside hy, h hy]
  · rw [value_outside u hy, cut_outside hy]

theorem value_zero (ε : ℝ) (m : ℕ) :
    value 0 (0 : Jet (domain ε) m) = 0 := by
  funext y
  by_cases hy : y ∈ domain ε
  · simp [value_inside _ hy]
  · exact value_outside _ hy

theorem value_injective (h₀ : 0 < ε) (hε : ε ≤ 1/10) :
    Function.Injective (fun u : Jet (domain ε) m => value 0 u) := by
  intro u v huv
  apply coord_zero_injective _ m (domain_geometry h₀ hε).1 (domain_geometry h₀ hε).2
  ext y : 1
  exact (value_inside u y.property).symm.trans
    ((congrFun huv y).trans (value_inside v y.property))

/-- The inclusion of a high-order jet into a lower order is a contraction. -/
theorem lower_rep {l : ℕ} (hl : l ≤ m) (u : Jet (domain ε) m) :
    ∃ v : Jet (domain ε) l, value 0 v = value 0 u ∧ ‖v‖ ≤ ‖u‖ := by
  have h0 : 0+l ≤ m := by omega
  refine ⟨derivativeCLM (domain ε) m h0 u, ?_, norm_shiftLinear_le _ _ h0 u⟩
  funext y
  by_cases hy : y ∈ domain ε
  · rw [value_inside _ hy, value_inside _ hy, coord_derivativeCLM]
    rfl
  · rw [value_outside _ hy, value_outside _ hy]

namespace Regular

theorem of_pos (h : ∀ m : ℕ, 0 < m → ∃ u : Jet (domain ε) m, value 0 u = f) :
    Regular ε f := by
  intro m
  obtain ⟨u,hu⟩ := h (m+1) (by omega)
  obtain ⟨v,hv,_⟩ := lower_rep (Nat.le_succ m) u
  exact ⟨v,hv.trans hu⟩

theorem zero (ε : ℝ) : Regular ε 0 := fun m => ⟨0,value_zero ε m⟩

theorem outside (hf : Regular ε f) (hy : y ∉ domain ε) : f y = 0 := by
  obtain ⟨u,rfl⟩ := hf 0
  exact value_outside _ hy

theorem ext (hf : Regular ε f) (hg : Regular ε g) (h : EqOn f g (domain ε)) : f = g := by
  funext y
  by_cases hy : y ∈ domain ε
  · exact h hy
  · rw [hf.outside hy, hg.outside hy]

theorem add (hf : Regular ε f) (hg : Regular ε g) : Regular ε (f+g) := by
  intro m
  obtain ⟨u,rfl⟩ := hf m
  obtain ⟨v,rfl⟩ := hg m
  exact ⟨u+v, value_add _ _ _⟩

theorem sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, Regular ε (F i)) : Regular ε (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero ε
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem smul (hf : Regular ε f) (c : ℂ) : Regular ε (c • f) := by
  intro m
  obtain ⟨u,rfl⟩ := hf m
  exact ⟨c • u, value_smul _ _ _⟩

theorem neg (hf : Regular ε f) : Regular ε (-f) := by
  simpa using hf.smul (-1)

theorem smooth (hf : Regular ε f) (h₀ : 0 < ε) (hε : ε ≤ 1/10) (m : ℕ) :
    ContDiffOn ℝ m f (domain ε) := by
  obtain ⟨u,rfl⟩ := hf m
  rw [value,component_eq _ _ (Nat.zero_le _)]
  exact contDiffOn_rep _ _ (domain_geometry h₀ hε).1 (domain_geometry h₀ hε).2 u

theorem continuous (hf : Regular ε f) : ContinuousOn f (domain ε) := by
  obtain ⟨u,rfl⟩ := hf 0
  exact continuousOn_rep _ _

theorem of_cut (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hf : ∀ m : ℕ, ContDiffOn ℝ m f (domain ε)) : Regular ε (cut ε f) := by
  intro m
  obtain ⟨v,hv,_⟩ := (domain_iff_unique_jet m h₀ hε f).mp (hf m)
  refine ⟨v,value_eq_cut fun y hy => ?_⟩
  rw [value_inside v hy]
  exact hv ⟨y,hy⟩

theorem of_smooth (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hf : ∀ m : ℕ, ContDiffOn ℝ m f (domain ε))
    (ho : ∀ y ∉ domain ε, f y = 0) : Regular ε f := by
  have he : cut ε f = f := by
    funext y
    by_cases hy : y ∈ domain ε
    · exact cut_inside hy
    · exact (cut_outside hy).trans (ho y hy).symm
  exact he ▸ of_cut h₀ hε hf

theorem conjugate (hf : Regular ε f) (h₀ : 0 < ε) (hε : ε ≤ 1/10) :
    Regular ε (fun y => conj (f y)) := by
  apply of_smooth h₀ hε
  · exact fun m => Complex.conjCLE.contDiff.comp_contDiffOn (hf.smooth h₀ hε m)
  · intro y hy
    simp [hf.outside hy]

theorem reflect (hf : Regular ε f) (h₀ : 0 < ε) (hε : ε ≤ 1/10) :
    Regular ε (fun y => f (-y)) := by
  apply of_smooth h₀ hε
  · exact fun m => (hf.smooth h₀ hε m).comp contDiffOn_id.neg
      (fun _ hy => neg_mem_domain.mpr hy)
  · exact fun _ hy => hf.outside (mt neg_mem_domain.mp hy)

end Regular

/-- Vertical C^m norm. The norm estimates below always supply a representing jet. -/
def size (ε : ℝ) (m : ℕ) (f : ℝ → ℂ) :=
  sInf {C : ℝ | ∃ u : Jet (domain ε) m, value 0 u = f ∧ C = ‖u‖}

theorem size_value (h₀ : 0 < ε) (hε : ε ≤ 1/10) (u : Jet (domain ε) m) :
    size ε m (value 0 u) = ‖u‖ := by
  have he : {C : ℝ | ∃ v : Jet (domain ε) m, value 0 v = value 0 u ∧ C = ‖v‖} =
      {‖u‖} := by
    ext C
    constructor
    · rintro ⟨v,hv,rfl⟩
      rw [value_injective h₀ hε hv]
      exact mem_singleton _
    · rintro (rfl : C = ‖u‖)
      exact ⟨u,rfl,rfl⟩
  rw [size,he,csInf_singleton]

theorem Regular.size_nonneg (hf : Regular ε f) (h₀ : 0 < ε) (hε : ε ≤ 1/10) :
    0 ≤ size ε m f := by
  obtain ⟨u,rfl⟩ := hf m
  rw [size_value h₀ hε u]
  exact norm_nonneg _

theorem Regular.le_size (hf : Regular ε f) (h₀ : 0 < ε) (hε : ε ≤ 1/10) (y : ℝ) :
    ‖f y‖ ≤ size ε m f := by
  obtain ⟨u,rfl⟩ := hf m
  rw [size_value h₀ hε u]
  exact (value_le 0 u _).trans (norm_component_le _ _ _ _)

end GsqgSingular.Carrier
