module

public import GsqgSingular.PropagatorResidual
public import GsqgSingular.PropagatorMoving
public import GsqgSingular.Horizontal.VerticalJet

@[expose] public section

/-! # The estimates on the compatible graph jet space

The vertical coordinate is the derivative array in Horizontal.VerticalJet.
The spectral evolution is real-linear, so its scalar coordinates are
evaluated over ℝ. Compactness discharges the maximizer hypotheses of
the abstract jet inequalities, including at endpoints of both bands.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Horizontal.VerticalJet Set Filter MeasureTheory
open scoped RealInnerProductSpace

variable {E : Set ℝ} [CompactSpace E] {M j : ℕ}
    {A : ℝ → Jet E M →L[ℝ] Jet E M} {X F N : ℝ → Jet E M} {x : Jet E M}
    {a b s u k m B C I V D : ℝ} {τ ρ : ℝ → ℝ}

def jetAt (E : Set ℝ) [CompactSpace E] (M j : ℕ) (y : E) : Jet E M →L[ℝ] ℂ :=
  ((ContinuousMap.evalCLM ℂ y).comp (component E M j)).restrictScalars ℝ

def jetNorm (X : ℝ → Jet E M) (j : ℕ) (t : ℝ) := ‖component E M j (X t)‖

theorem jetNorm_nonneg (X : ℝ → Jet E M) (j : ℕ) (t : ℝ) : 0 ≤ jetNorm X j t :=
  norm_nonneg _

theorem jetNorm_continuousOn (hc : ContinuousOn X (Icc a b)) (j : ℕ) :
    ContinuousOn (jetNorm X j) (Icc a b) :=
  ((component E M j).continuous.comp_continuousOn hc).norm

theorem jetNorm_greatest [Nonempty E] (X : ℝ → Jet E M) (j : ℕ) (t : ℝ) :
    IsGreatest (range (fun y => ‖jetAt E M j y (X t)‖)) (jetNorm X j t) := by
  let f := component E M j (X t)
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.norm.continuousOn
  refine ⟨⟨y,(f.norm_coe_le_norm y).antisymm (f.norm_le_of_nonempty.mpr
    (fun _ => hy (mem_univ _)))⟩,?_⟩
  rintro _ ⟨z,rfl⟩
  exact f.norm_coe_le_norm z

theorem Solves.continuousOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : ℝ → G →L[ℝ] G} {X F : ℝ → G} {x : G} (hX : Solves A F a b u x X) :
    ContinuousOn X (Icc a b) := hX.1.continuousOn.mono Icc_subset_uIcc

/-- Remaining speed at one point after removing a purely imaginary
multiple of the solution. The phase can depend on time and position. -/
def jetSpeed (j : ℕ) (y : E) (x v : Jet E M) (ω : ℝ) :=
  ‖jetAt E M j y v - ω • (Complex.I * jetAt E M j y x)‖

private theorem normal_phase (z : ℂ) (ω : ℝ) : ⟪z,ω • (Complex.I * z)⟫ = 0 := by
  rw [real_inner_smul_right,show ⟪z,Complex.I * z⟫ = 0 from
    real_inner_I_smul_self ℂ z,mul_zero]

/-- Estimate the early jets directly from the graph equation with a
phase and the unweighted cutoff inequality. -/
theorem vertical_early [Nonempty E]
    (hX : Solves A F a 0 a x X) (hs : s ∈ Icc a 0)
    (hk : 0 ≤ k) (hm : 0 < m) (hB : 0 ≤ B) (hC : 0 ≤ C) (hI : 0 ≤ I)
    (hc : ContinuousOn ρ (Icc a s))
    (hρ : ∀ v ∈ Icc a s, ∀ r ∈ Icc a v, m * (v-r) ≤ ρ r - ρ v)
    (hi : ∀ j ≤ M, Real.exp (ρ a*k) * horizontal M k j * jetNorm X j a ≤ I)
    (hsmall : C * (1/m) ≤ 1/2) (hτ : ∀ r ∈ Icc a s, 0 ≤ τ r)
    (hv : ∀ r ∈ Icc a s, Real.exp (ρ r*k) * (1+|k|)^M * τ r ≤ V)
    (hn : ∀ᵐ r ∂volume.restrict (Icc a s),
      Real.exp (ρ r*k) * (∑ i ∈ Finset.range (M+1), horizontal M k i * jetNorm N i r) ≤ D)
    (hiv : D + V ≤ I)
    (h : ∀ j ≤ M, ∀ y : E, ∀ᵐ r ∂volume.restrict (Icc a s), ∃ ω : ℝ,
      jetSpeed j y (X r) (A r (X r) + F r) ω ≤ (C * jetNorm X j r +
        B * (jetNorm N j r + (τ r + ∑ i ∈ Finset.range j, jetNorm X i r))) * k) :
    ∀ j ≤ M, ∀ r ∈ Icc a s, Real.exp (ρ r*k) * horizontal M k j * jetNorm X j r ≤
      (3 + 2 * B * (1/m))^(M+1) * I := by
  have hcont := hX.continuousOn.mono (Icc_subset_Icc_right hs.2)
  refine ev_earlyjet (jetAt E M) hX (left_mem_Icc.mpr (hs.1.trans hs.2)) hs hk hm
    (fun j _ => horizontal_nonneg M k j) hB hC hI hc hρ
    (fun j _ => jetNorm_continuousOn hcont j) (fun j _ r _ => jetNorm_greatest X j r)
    hi hsmall ?_
  intro j hj y
  filter_upwards [ae_restrict_mem measurableSet_Icc,hn,h j hj y] with r hr hnr hres
  obtain ⟨ω,hω⟩ := hres
  refine ⟨_,normal_phase _ ω,?_⟩
  exact early_residual (J := fun i => jetNorm X i r) M hk hB (hτ r hr)
    (fun i _ => jetNorm_nonneg X i r) (hv r hr)
    (early_source_single (N := fun i => jetNorm N i r) hj
      (fun i _ => jetNorm_nonneg N i r) hnr) hiv hω

variable {r₀ β δ μ η Z : ℝ} {w : ℕ → ℝ → ℝ} {v : ℝ → ℝ} {g : ℕ → ℝ}

def verticalSup (u a : ℝ) (ρ : ℝ → ℝ) (w : ℕ → ℝ → ℝ) (k : ℝ)
    (X : ℝ → Jet E M) (j : ℕ) :=
  jetSup u ρ (w j) k (horizontal M k j) (fun r => jetNorm X j (max a r))

theorem vertical_le_sup (k : ℝ) (hu : u ≤ a)
    (hX : ContinuousOn X (Icc a 0)) (hc : ContinuousOn ρ (Icc u 0))
    (hw : MonotoneOn (w j) (Icc u 0)) (hw₀ : 0 < w j u)
    (r : ℝ) (hr : r ∈ Icc a 0) :
    Real.exp (ρ r*k) * horizontal M k j * jetNorm X j r ≤ verticalSup u a ρ w k X j * w j r := by
  have hj : ContinuousOn (fun t => jetNorm X j (max a t)) (Icc u 0) :=
    extendLeft_continuousOn (jetNorm_continuousOn hX j)
  have ht := le_jetSup (Icc_subset_Icc_left hu hr) hw hw₀ hc hj
    (horizontal_nonneg M k j) (fun _ _ => jetNorm_nonneg X j _) k
  rw [max_eq_right hr.1] at ht
  exact ht

/-- Supremum estimate on the full common horizon, for every j ≤ M. -/
theorem vertical_late [Nonempty E]
    (hX : Solves A F a 0 a x X) (hu : u ≤ a) (hs : s ∈ Icc a 0)
    (hk : 0 ≤ k) (hm : 0 < m) (hC : 0 ≤ C) (hr : 0 ≤ r₀)
    (hδ : 0 < δ) (hμ : 0 ≤ μ) (hη : η ∈ Icc 0 (μ*δ))
    (hV : 0 ≤ V) (hZ : 0 ≤ Z) (hg : ∀ j ≤ M, 0 ≤ g j)
    (hw : ∀ j ≤ M, MonotoneOn (w j) (Icc u 0)) (hw₀ : ∀ j ≤ M, ∀ r ∈ Icc u 0, 0 < w j r)
    (hc : ContinuousOn ρ (Icc u 0))
    (hρ : ∀ t ∈ Icc s 0, ∀ r ∈ Icc s t, m * (t-r) ≤ ρ r - ρ t)
    (hτ : ∀ r ∈ Icc s 0, 0 ≤ τ r)
    (hv : ∀ r ∈ Icc s 0, Real.exp (ρ r*k) * (1+|k|)^M * τ r ≤ V * v r)
    (hvr : ∀ j ≤ M, ∀ r ∈ Icc s 0, v r ≤ η * w j r)
    (hwr : ∀ j ≤ M, ∀ i < j, ∀ r ∈ Icc s 0, w i r ≤ η * w j r)
    (hi : ∀ j ≤ M, ∀ r ∈ Icc u s, Real.exp (ρ r*k) * horizontal M k j *
      jetNorm X j (max a r) ≤ (μ/4 * V + Z) * w j r)
    (hsmall : C * (1/m) * δ^β ≤ 1/4)
    (hn : ∀ j ≤ M, ∀ᵐ r ∂volume.restrict (Icc s 0),
      Real.exp (ρ r*k) * horizontal M k j * jetNorm N j r ≤ r₀ * w j r * g j)
    (h : ∀ j ≤ M, ∀ y : E, ∀ᵐ r ∂volume.restrict (Icc s 0), ∃ ω : ℝ,
      jetSpeed j y (X r) (A r (X r) + F r) ω ≤ (C * δ^β * jetNorm X j r +
        C * (jetNorm N j r + δ^(β-1) * (τ r + ∑ i ∈ Finset.range j, jetNorm X i r))) * k) :
    let U := verticalSup u a ρ w k X
    ∀ j ≤ M, 0 ≤ U j ∧ U j ≤ μ * (V + ∑ i ∈ Finset.range j, U i) +
      2 * (C * (1/m)) * (r₀ * g j) + 2 * Z := by
  intro U
  have ha := hs.1.trans hs.2
  have hu₀ := left_mem_Icc.mpr (hu.trans ha)
  have hus := hu.trans hs.1
  have hsub : Icc s 0 ⊆ Icc u 0 := Icc_subset_Icc_left hus
  have hj (i : ℕ) (hi : i ≤ M) := vertical_le_sup k hu hX.continuousOn hc (hw i hi)
    (hw₀ i hi u hu₀)
  have hU (i : ℕ) (hi : i ≤ M) : 0 ≤ U i := by
    have he := left_mem_Icc.mpr ha
    have h₀ := hj i hi a he
    exact nonneg_of_mul_nonneg_left
      ((mul_nonneg (mul_nonneg (Real.exp_pos _).le (horizontal_nonneg M k i))
        (jetNorm_nonneg X i a)).trans h₀) (hw₀ i hi a ⟨hu,ha⟩)
  intro j hj'
  have hUi (i : ℕ) (hi : i < j) := hU i ((Nat.le_of_lt hi).trans hj')
  have hs₀ := Finset.sum_nonneg (s := Finset.range j) (f := U)
    (fun i hi => hUi i (Finset.mem_range.mp hi))
  have hcont := hX.continuousOn.mono (Icc_subset_Icc_left hs.1)
  refine ev_lj (jetAt E M j) hX hu hs hk hm (horizontal_nonneg M k j) hC
    hδ hμ hη.1 hη.2 (add_nonneg hV hs₀) hZ (mul_nonneg hr (hg j hj'))
    ((hw j hj').mono hsub) (hw₀ j hj') (hc.mono hsub) hρ (jetNorm_continuousOn hcont j)
    (fun r _ => jetNorm_greatest X j r) ?_ hsmall ?_
  · intro r hr'
    exact (hi j hj' r hr').trans (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs₀) (by positivity))
      le_rfl) (hw₀ j hj' r (Icc_subset_Icc_right hs.2 hr')).le)
  intro y
  filter_upwards [ae_restrict_mem measurableSet_Icc,hn j hj',h j hj' y] with r hr' hnr hres
  obtain ⟨ω,hω⟩ := hres
  refine ⟨_,normal_phase _ ω,?_⟩
  rw [mul_right_comm r₀] at hnr
  exact late_residual (J := fun i => jetNorm X i r) (b := fun i => w i r) M hk hC hδ
    (hτ r hr') (fun i _ => jetNorm_nonneg X i r) hV hUi (hv r hr')
    (fun i hij => hj i ((Nat.le_of_lt hij).trans hj') r (Icc_subset_Icc_left hs.1 hr'))
    (hvr j hj' r hr') (fun i hij => hwr j hj' i hij r hr') hnr hω

end GsqgSingular.Propagator
