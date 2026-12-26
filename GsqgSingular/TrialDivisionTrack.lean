/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialDivision
public import GsqgSingular.BareGlueClock

@[expose] public section

/-! # One-sided time derivatives on every stopped comparison interval -/

noncomputable section
open Set
namespace GsqgSingular.TrialDivision
open RecoveryEnergy (Divided)
open BareGlue (Track spatial_congr spatial_slide)
open GlobalEnergy (shifted)
open UniformDecay (time)

variable {n : ℕ} {a S T t : ℝ} {W E L p q : Path}
  {Γ : ℝ → Field → Field → Prop}

theorem shifted_zero (W : Path) : shifted 0 W = W := by
  funext t
  simp [shifted]

theorem retain (h : Track T n W p) (hs : S ≤ T) (hw : EqOn W E (Icc 0 S)) :
    Track S n E p := by
  have sub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hs
  have slide := h.slide (le_refl (0 : ℝ)) (show S + 0 ≤ T by rwa [add_zero])
  rw [shifted_zero, shifted_zero] at slide
  refine ⟨spatial_congr slide.1 hw, slide.2.1, ?_⟩
  intro t ht x
  exact ((h.2.2 t (sub ht) x).mono sub).congr_of_mem
    (fun s hs' => congrFun (hw hs').symm x) ht

/-- The rate is chosen in the physical time variable on each closed piece. -/
def Piece (n : ℕ) (Γ : ℝ → Field → Field → Prop) (a S : ℝ) (W : Path) : Prop :=
  Track S n (shifted a W) (time S (shifted a W)) ∧
  ∀ t ∈ Icc 0 S, Γ (t+a) (W (t+a)) (time S (shifted a W) t)
theorem restrict_rate (h : Track T n W p) (hs : S ≤ T) (hS : 0 < S)
    (hΓ : ∀ t ∈ Icc 0 T, Γ t (W t) (p t)) :
    Track S n W (time S W) ∧ ∀ t ∈ Icc 0 S, Γ t (W t) (time S W t) := by
  have hw := retain h hs (E := W) (fun _ _ => rfl)
  refine ⟨hw.with_time hS, ?_⟩
  intro t ht
  rw [hw.actual hS ht]
  exact hΓ _ (Icc_subset_Icc_right hs ht)

theorem initial_piece (he : Track a n E p) (hs : S ≤ a) (hS : 0 < S)
    (hΓ : ∀ t ∈ Icc 0 a, Γ t (E t) (p t)) :
    Piece n Γ 0 S (stitch a E L) := by
  have hw := retain he hs (E := stitch a E L) (fun _ ht => (early (ht.2.trans hs)).symm)
  simp only [Piece, shifted_zero, add_zero]
  refine ⟨hw.with_time hS, ?_⟩
  intro t ht
  rw [hw.actual hS ht, early (ht.2.trans hs)]
  exact hΓ _ (Icc_subset_Icc_right hs ht)
theorem final_piece (he : E a = L a) (hl : Track (T-a) n (shifted a L) q)
    (hs : S+a ≤ T) (hS : 0 < S)
    (hΓ : ∀ t ∈ Icc 0 (T-a), Γ (t+a) (L (t+a)) (q t)) :
    Piece n Γ a S (stitch a E L) := by
  have h : S ≤ T-a := le_sub_iff_add_le.mpr hs
  have hw := retain hl h (E := shifted a (stitch a E L)) (fun _ ht =>
    (late he (le_add_of_nonneg_left ht.1)).symm)
  refine ⟨hw.with_time hS, ?_⟩
  intro t ht
  rw [hw.actual hS ht, late he (le_add_of_nonneg_left ht.1)]
  exact hΓ _ (Icc_subset_Icc_right h ht)
/-- The two rates need not agree at the cut. Each is recovered by
differentiation inside its own interval, including at the shared endpoint. -/
theorem joint (ha : 0 ≤ a) (he : E a = L a) (hS : 0 < S) (hs : S ≤ T)
    (hE : Track a n E p)
    (hL : Track (T-a) n (shifted a L) q)
    (gE : ∀ t ∈ Icc 0 a, Γ t (E t) (p t))
    (gL : ∀ t ∈ Icc 0 (T-a), Γ (t+a) (L (t+a)) (q t)) :
    ∃ (N : ℕ) (τ ℓ : ℕ → ℝ), N ≤ 1 ∧ Divided N S τ ℓ ∧
      ∀ i < N+1, Piece n Γ (τ i) (ℓ i) (stitch a E L) := by
  obtain ⟨N,τ,ℓ,hN,hd,hp⟩ := split_at ha hS
  refine ⟨N,τ,ℓ,hN,hd,?_⟩
  intro i hi
  obtain ⟨h₀,_,hr⟩ := hd.2.2.2 i hi
  rcases hp i hi with ⟨h,h'⟩|h
  · rw [h]
    exact initial_piece hE h' h₀ gE
  rw [h] at hr ⊢
  exact final_piece he hL (hr.trans hs) h₀ gL

end GsqgSingular.TrialDivision
