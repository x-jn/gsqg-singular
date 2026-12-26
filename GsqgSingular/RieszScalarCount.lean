/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRealCount

@[expose] public section

/-!
# Exact count of growing real Fourier data and simultaneous realization

The threshold is common to the signed complex spectrum, its real
positive-frequency encoding, and the family of smooth scalar solutions.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump density kc)

variable {α L δ b c d D R ε : ℝ} {φ : ℝ → ℝ}

def positiveBlocks (φ : ℝ → ℝ) (α L δ b c d D : ℝ)
    (S : ℕ → RingSpace L →L[ℂ] RingSpace L) : Prop :=
  ∀ j : ℕ, ScalarRepresentation φ α L (δ*((j+1:ℕ):ℝ)) (S j) ∧
    BlockSpectrum (S j) (δ*((j+1:ℕ):ℝ)) b c d D

def signedBlocks (φ : ℝ → ℝ) (α L δ b c d D : ℝ) : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∃ S : RingSpace L →L[ℂ] RingSpace L,
    ScalarRepresentation φ α L (δ*n) S ∧ BlockSpectrum S |δ*n| b c d D

theorem signedBlocks.positive (h : signedBlocks φ α L δ b c d D)
    (hδ : 0 < δ) :
    ∃ S : ℕ → RingSpace L →L[ℂ] RingSpace L,
      positiveBlocks φ α L δ b c d D S ∧
      Module.finrank ℝ (growingSpan S) = 2*latticeCount c δ := by
  have hi (j : ℕ) : ∃ S : RingSpace L →L[ℂ] RingSpace L,
      ScalarRepresentation φ α L (δ*((j+1:ℕ):ℝ)) S ∧
      BlockSpectrum S (δ*((j+1:ℕ):ℝ)) b c d D := by
    have H := h ((j+1:ℕ):ℤ) (by positivity)
    rw [Int.cast_natCast,abs_of_pos (by positivity : 0 < δ*((j+1:ℕ):ℝ))] at H
    exact H
  choose S h₁ h₂ using hi
  exact ⟨S,fun j => ⟨h₁ j,h₂ j⟩,growingSpan_dimension hδ h₂⟩

theorem scalar_count (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let b := kc (density φ) (α-1) 0
    ∃ (C d D : ℝ), 0 < C ∧ 0 < d ∧ 0 < D ∧
      ∀ᶠ L : ℝ in atTop,
      let δ := 2*π/L
      let f := steadyScalar φ α L δ
      let u := steadyVelocity φ α L δ
      0 < δ ∧ δ*L = 2*π ∧ mean f = 0 ∧ Function.Even f ∧
      (∀ T : ℝ, 0 < T → Solves α f T (fun _ => f) (fun _ => u)) ∧
      0 < (fderiv ℝ u 0 (0,1)).1 ∧
      ∃ c > 0, |c-b| ≤ C*δ^(α+1) ∧ signedBlocks φ α L δ b c d D ∧
        (∃ S : ℕ → RingSpace L →L[ℂ] RingSpace L, positiveBlocks φ α L δ b c d D S ∧
          Module.finrank ℝ (growingSpan S) = 2*latticeCount c δ) ∧
        let I := Fin (latticeCount c δ)
        ∃ (w : I ⊕ I → Path) (v : I ⊕ I → Velocity) (r : I ⊕ I → ℝ),
          (∀ i, LinearizedScalar α f u (w i) (v i)) ∧
          (∀ i, 0 < r i) ∧ (∀ i t, w i t = exp (r i*t) • w i 0) ∧
          (∀ i, ∃ z, Tendsto (fun t => |w i t z|) atTop atTop) ∧
          (∀ t, LinearIndependent ℝ (fun i => w i t)) := by
  intro b
  obtain ⟨C,d,D,hC,hd,hD,h⟩ := scalar_lattice ha hu s p
  refine ⟨C,d,D,hC,hd,hD,?_⟩
  filter_upwards [h,eventually_gt_atTop (10*π),positive_shear ha hu s p] with L hl hL hβ
  intro δ f u
  have hL' : 10 < L := by linarith [two_le_pi]
  have hδ : 0 < δ := div_pos two_pi_pos (by linarith)
  have hper : δ*L = 2*π := div_mul_cancel₀ _ (by linarith)
  obtain ⟨c,hc,hw,ht,hs⟩ := hl δ hδ hper
  refine ⟨hδ,hper,steady_mean hL' hδ hper s.thin p,steady_even _ _ _ _,
    fun T hT => steady_solves ha hu hL' hδ hper s.thin p hT,?_,c,hc,hw,hs,
    signedBlocks.positive hs hδ,
    counted_modes ha hu s p hL hδ hper hc (fun n hn => (ht n hn).mpr)⟩
  unfold u
  rw [steady_matrix ha hu hL hδ hper s p]
  simp only [mul_one]
  exact (half_pos (Band.beta_pos s p.profile)).trans hβ

end GsqgSingular.Riesz
