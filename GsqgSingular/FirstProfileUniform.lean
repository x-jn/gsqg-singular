/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileJets
public import GsqgSingular.GraphLevelIdentity

@[expose] public section

/-!
# Uniform physical estimates for the first strip

A fifth-order bound on the rescaled graph is used up to the final
time. Higher graph estimates are used exclusively at time minus T.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set GraphLevel FirstScale
open GraphLevel.Estimates (Bounded domain rescale)
open scoped ContDiff

variable {T P δ e t f B : ℝ} {Z : Event → ℝ} {φ : ℝ → ℝ}

def Fifth (e T f B : ℝ) (Z : Event → ℝ) : Prop :=
  ∀ s ∈ Icc (-T) 0, Bounded (domain e) 5 B (rescale Z s f)

def AtStart (e T f : ℝ) (b : ℕ → ℝ) (Z : Event → ℝ) : Prop :=
  ∀ i : ℕ, Bounded (domain e) (i+1) (b i) (rescale Z (-T) f)

theorem uniform_fifth (he : 0 < e) (he' : e ≤ 1/10) (h : Band.Bump e φ)
    (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T P δ f : ℝ} {Z : Event → ℝ} (hP : 0 < P),
      5/2 < P → 0 < δ → 0 < T →
      Admissible e (Icc (-T) 0) (signedDensity φ) Z → Fifth e T f B Z →
      let g := scalar hP T f δ (signedDensity φ) Z
      ∀ t ∈ Icc 0 T, ContDiff ℝ (5:ℕ) (g t) ∧
        ∀ k ≤ 5, ∀ z, δ^k * ‖iteratedFDeriv ℝ k (g t) z‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := spatial he he' h 4 hB
  refine ⟨C,hC,?_⟩
  intro T P δ f Z hP hw hδ hT A H g t ht
  exact hc hP hw hδ hT ht A (H _ (first_mem ht)) (A.scaled_vertical (first_mem ht) f)

theorem uniform_start (he : 0 < e) (he' : e ≤ 1/10) (h : Band.Bump e φ)
    {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧ ∀ {T P δ f : ℝ} {Z : Event → ℝ} (hP : 0 < P),
      5/2 < P → 0 < δ → 0 < T →
      Admissible e (Icc (-T) 0) (signedDensity φ) Z → AtStart e T f b Z →
      let g := scalar hP T f δ (signedDensity φ) Z 0
      ContDiff ℝ ∞ g ∧ ∀ k : ℕ, ∀ z, δ^k * ‖iteratedFDeriv ℝ k g z‖ ≤ K k := by
  choose K hK hk using fun i => spatial he he' h i (hb i)
  refine ⟨K,hK,?_⟩
  intro T P δ f Z hP hw hδ hT A H g
  have ht : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hh (i : ℕ) := hk i hP hw hδ hT ht A (f := f)
    (by simpa only [zero_sub] using H i) (A.scaled_vertical (first_mem ht) f)
  refine ⟨contDiff_infty.mpr (fun i => ?_),fun i => (hh i).2 i (Nat.le_succ _)⟩
  exact (hh i).1.of_le (by exact_mod_cast Nat.le_succ i)

theorem remove_scale (hδ : 0 < δ) (hd : δ ≤ 1) {g : Field} {k i : ℕ} {z : Point}
    (hi : i ≤ k) (hh : δ^i * ‖iteratedFDeriv ℝ i g z‖ ≤ B) :
    ‖iteratedFDeriv ℝ i g z‖ ≤ B / δ^k := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ.le hd hi) (norm_nonneg _)).trans hh

end GsqgSingular.FirstProfile
