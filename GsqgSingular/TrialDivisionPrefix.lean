/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialDivisionTrack

@[expose] public section

/-! # Only residuals on the current physical prefix are required -/

noncomputable section
open Set
namespace GsqgSingular.TrialDivision
open RecoveryEnergy (Divided)
open BareGlue (Track)
open GlobalEnergy (shifted)
open UniformDecay (time)

variable {n : ℕ} {a S T t : ℝ} {W E L p q : Path}
  {Γ : ℝ → Field → Field → Prop}

theorem whole (hE : Track T n E p) (hS : 0 < S) (hs : S ≤ T)
    (gE : ∀ t ∈ Icc 0 S, Γ t (E t) (p t)) :
    Track S n E (time S E) ∧ ∀ t ∈ Icc 0 S, Γ t (E t) (time S E t) := by
  have h := retain hE hs (E := E) (fun _ _ => rfl)
  refine ⟨h.with_time hS,?_⟩
  intro t ht
  rw [h.actual hS ht]
  exact gE t ht

/-- Late profiles use elapsed time from the cut. The conclusion is
for the original path, with the derivative on its own stopped piece. -/
theorem for_prefix (ha : 0 ≤ a) (hS : 0 < S) (hs : S ≤ T)
    (hE : Track a n E p) (hL : Track (T-a) n L q)
    (eE : ∀ t ∈ Icc 0 a, W t = E t)
    (eL : ∀ t ∈ Icc 0 (T-a), W (t+a) = L t)
    (gE : ∀ t ∈ Icc 0 a, t ≤ S → Γ t (E t) (p t))
    (gL : ∀ t ∈ Icc 0 (T-a), t+a ≤ S → Γ (t+a) (L t) (q t)) :
    ∃ (N : ℕ) (τ ℓ : ℕ → ℝ), N ≤ 1 ∧ Divided N S τ ℓ ∧
      ∀ i < N+1, Piece n Γ (τ i) (ℓ i) W := by
  obtain ⟨N,τ,ℓ,hN,hd,hp⟩ := split_at ha hS
  refine ⟨N,τ,ℓ,hN,hd,?_⟩
  intro i hi
  obtain ⟨h₀,_,hr⟩ := hd.2.2.2 i hi
  rcases hp i hi with ⟨h,h'⟩ | h
  · rw [h,add_zero] at hr
    rw [h]
    simp only [Piece,shifted_zero,add_zero]
    have hw := retain hE h' (E := W)
      (fun t ht => (eE t (Icc_subset_Icc_right h' ht)).symm)
    refine ⟨hw.with_time h₀,?_⟩
    intro t ht
    have hta := Icc_subset_Icc_right h' ht
    rw [hw.actual h₀ ht, eE t hta]
    exact gE _ hta (ht.2.trans hr)
  rw [h] at hr ⊢
  have h' : ℓ i ≤ T - a := le_sub_iff_add_le.mpr (hr.trans hs)
  have hw := retain hL h' (E := shifted a W)
    (fun t ht => (eL t (Icc_subset_Icc_right h' ht)).symm)
  refine ⟨hw.with_time h₀,?_⟩
  intro t ht
  have hta := Icc_subset_Icc_right h' ht
  rw [hw.actual h₀ ht, eL t hta]
  exact gL _ hta ((add_le_add ht.2 (le_refl a)).trans hr)

end GsqgSingular.TrialDivision
