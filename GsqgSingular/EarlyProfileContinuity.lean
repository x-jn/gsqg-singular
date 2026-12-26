/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileConstruct

@[expose] public section

/-!
# Continuous dependence on variable-length intervals

At fixed scales all choices of a transport solution have the same
continuous dependence, with no spatial derivative of the chosen
solution needed in the parameter topology. This allows the order in
the a priori estimates to vary independently of the construction.
-/

noncomputable section
open Set Filter
open scoped NNReal ContDiff Topology

namespace GsqgSingular.EarlyProfile

variable {P : Type*} [TopologicalSpace P] {τ : P → ℝ} {W Wb : P → Path}
  {χ b ν : P → ℝ → ℝ} {g : P → Field} {B : P → Velocity}
  {ξ : ℝ → ℝ} {k : Point → Point} {K N J G T : ℝ≥0} {D : P → Input} {m : ℕ}

/-- Local uniform convergence of the paths from a continuous family.
The compact set is independent of time. -/
def LocallyUniform (τ : P → ℝ) (W : P → Path) : Prop :=
  ∀ p, ∀ C : Set Point, IsCompact C → ∀ ε > (0:ℝ), ∀ᶠ q in 𝓝 p,
    ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ C, |W q (τ q * s) x - W p (τ p * s) x| < ε

theorem locallyUniform_of_continuous
    (h : Continuous (fun z : (P × Icc (0:ℝ) 1) × Point =>
      W z.1.1 (τ z.1.1 * z.1.2) z.2)) : LocallyUniform τ W := by
  intro p C hC ε hε
  let F (z : P × Icc (0:ℝ) 1 × Point) := W z.1 (τ z.1 * z.2.1) z.2.2
  have hf : Continuous F :=
    h.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)
  let U := {z : P × Icc (0:ℝ) 1 × Point | |F z - F (p,z.2)| < ε}
  have hu : IsOpen U :=
    isOpen_lt (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).abs continuous_const
  have hc : IsCompact ((univ : Set (Icc (0:ℝ) 1)) ×ˢ C) := isCompact_univ.prod hC
  have hp : ({p} : Set P) ×ˢ (univ ×ˢ C) ⊆ U := by
    rintro ⟨q,s,x⟩ ⟨hq,_⟩
    change q = p at hq
    subst q
    simp [U,hε]
  obtain ⟨A,B,hA,_,ha,hb,hi⟩ := generalized_tube_lemma isCompact_singleton hc hu hp
  filter_upwards [hA.mem_nhds (singleton_subset_iff.mp ha)] with q hq s hs x hx
  exact hi (mk_mem_prod hq (hb (mk_mem_prod (mem_univ (⟨s,hs⟩ : Icc (0:ℝ) 1)) hx)))

variable [FirstCountableTopology P]

theorem Family.solutions_normalized (h : ∀ p, Bounds (τ p) K N J G ξ k (D p))
    (hT : ∀ p, τ p ≤ (T : ℝ)) (hd : Family 1 (fun p => (D p).normalize (τ p)))
    (ha : ∀ p, Admissible (τ p) (W p))
    (hs : ∀ p, Spatial (τ p) (m+1) (W p))
    (ht : ∀ p, Transport (τ p) (velocity (D p).V (D p).ν ξ k (D p).Wb (W p)) (W p))
    (hg : ∀ p, W p (τ p) = (D p).g) :
    Continuous (fun z : (P × Icc (0:ℝ) 1) × Point =>
      W z.1.1 (τ z.1.1 * z.1.2) z.2) := by
  have he (p) : EqOn (changeTime (τ p) (W p)) ((h p).normalize (hT p)).profile (Icc 0 1) := by
    have h0 := (h p).time
    refine ((h p).normalize (hT p)).profile_unique ((ha p).normalize h0)
      ((hs p).normalize h0) ?_ ?_
    · rw [normalize_velocity]
      exact (ht p).normalize h0
    · rw [changeTime,mul_one,hg p]
      rfl
  refine (hd.profile_continuous (fun p => (h p).normalize (hT p))).congr ?_
  exact fun z => congrFun (he z.1.1 z.1.2.property).symm z.2

omit [FirstCountableTopology P] in
theorem prepared_family (hτ : Continuous τ)
    (hχ : Continuous (fun z : P × Icc (0:ℝ) 1 => χ z.1 (τ z.1 * z.2)))
    (hb : Continuous (fun z : P × Icc (0:ℝ) 1 => b z.1 (τ z.1 * z.2)))
    (hν : Continuous (fun z : P × Icc (0:ℝ) 1 => ν z.1 (τ z.1 * z.2)))
    (hB : Continuous (fun z : (P × Icc (0:ℝ) 1) × Point =>
      B z.1.1 (τ z.1.1 * z.1.2) z.2))
    (hw : Continuous (fun z : (P × Icc (0:ℝ) 1) × Point =>
      Wb z.1.1 (τ z.1.1 * z.1.2) z.2))
    (hg : Continuous (fun z : P × Point => g z.1 z.2)) :
    Family 1 (fun p => (prepared (χ p) (b p) (ν p) (B p) (Wb p) (g p)).normalize (τ p)) := by
  refine ⟨?_,(hτ.comp continuous_fst).mul hν,hw,hg⟩
  have ha : Continuous (fun z : (P × Icc (0:ℝ) 1) × Point =>
      affine (χ z.1.1) (b z.1.1) (τ z.1.1 * z.1.2) z.2) :=
    (((continuous_const.mul (hχ.comp continuous_fst)).mul continuous_snd.fst).add
      ((hb.comp continuous_fst).mul continuous_snd.snd)).prodMk continuous_const
  exact (hτ.comp continuous_fst.fst).smul (ha.add hB)

end GsqgSingular.EarlyProfile
