/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowShear

@[expose] public section

/-!
# Paths with finitely many jumps and a single additive budget

Positions are lifts in the plane. An arc is absolutely continuous and
has an integrable cost density. A jump can occur at either endpoint.
Both values at an intermediate jump are path observations.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set MeasureTheory Filter Real

variable {U : Velocity} {k d : ℝ → ℝ} {X F : ℝ → Point} {a b c r B : ℝ}
    {x y : Point}

/-- A continuous piece, including any forcing. The pointwise budget can
be chosen as the exact normalized Euclidean length of the forcing. -/
structure Piece (U : Velocity) (k : ℝ → ℝ) (a b : ℝ) (X F : ℝ → Point)
    (d : ℝ → ℝ) : Prop where
  time : a ≤ b
  path : AbsolutelyContinuousOnInterval X a b
  density : IntervalIntegrable d volume a b
  nonneg : ∀ᵐ t, t ∈ Icc a b → 0 ≤ d t
  force : ∀ᵐ t, t ∈ Icc a b → normE (F t) ≤ k t * d t
  deriv : ∀ᵐ t, t ∈ Icc a b → HasDerivAt X (U t (X t) + F t) t

theorem Piece.restrict (h : Piece U k a b X F d) {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v)
    (hv : v ≤ b) : Piece U k u v X F d := by
  have hs := Icc_subset_Icc hu hv
  have hl := hs (left_mem_Icc.mpr huv)
  have hr := hs (right_mem_Icc.mpr huv)
  exact ⟨huv,ac_sub h.path hl hr,
    h.density.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hl) (Icc_subset_uIcc hr)),
    h.nonneg.mono fun _ h' ht => h' (hs ht),
    h.force.mono fun _ h' ht => h' (hs ht),
    h.deriv.mono fun _ h' ht => h' (hs ht)⟩

theorem Piece.mass (h : Piece U k a b X F d) : 0 ≤ ∫ r in a..b, d r := by
  have hc : IntervalIntegrable (fun _ => (0:ℝ)) volume a b := intervalIntegrable_const
  have hh := intervalIntegral.integral_mono_ae_restrict h.time hc h.density
    ((ae_restrict_iff' measurableSet_Icc).mpr h.nonneg)
  simpa using hh

theorem Piece.partial (h : Piece U k a b X F d) (hr : r ∈ Icc a b) :
    (∫ t in a..r, d t) ≤ ∫ t in a..b, d t := by
  have hl := h.restrict le_rfl hr.1 hr.2
  have hh := h.restrict hr.1 hr.2 le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hl.density hh.density]
  exact le_add_of_nonneg_right hh.mass

/-- The final argument is the total charge, not counting the starting position. -/
inductive Reach (U : Velocity) (k : ℝ → ℝ) : ℝ → Point → ℝ → Point → ℝ → Prop
  | arc {a b : ℝ} {X F : ℝ → Point} {d : ℝ → ℝ} (h : Piece U k a b X F d) :
      Reach U k a (X a) b (X b) (∫ t in a..b, d t)
  | jump {a : ℝ} {x y : Point} {m : ℝ} (hm : 0 ≤ m) (he : normE (y-x) ≤ k a * m) : Reach U k a x a y m
  | trans {a b c : ℝ} {x y z : Point} {m n : ℝ} (h : Reach U k a x b y m) (h' : Reach U k b y c z n) :
      Reach U k a x c z (m+n)

namespace Reach

theorem refl (U : Velocity) (k : ℝ → ℝ) (a : ℝ) (x : Point) : Reach U k a x a x 0 :=
  .jump le_rfl (by simp [normE,Stretch.length])

theorem time (h : Reach U k a x b y B) : a ≤ b := by
  induction h with
  | arc h => exact h.time
  | jump => exact le_rfl
  | trans _ _ l r => exact l.trans r

theorem nonneg (h : Reach U k a x b y B) : 0 ≤ B := by
  induction h with
  | arc h => exact h.mass
  | jump hm => exact hm
  | trans _ _ l r => exact add_nonneg l r

theorem split (h : Reach U k a x b y B) (hr : r ∈ Icc a b) :
    ∃ z m n, Reach U k a x r z m ∧ Reach U k r z b y n ∧ m+n = B := by
  induction h with
  | @arc a b X F d h =>
    have hl := h.restrict le_rfl hr.1 hr.2
    have hh := h.restrict hr.1 hr.2 le_rfl
    exact ⟨X r,_,_,.arc hl,.arc hh,intervalIntegral.integral_add_adjacent_intervals
      hl.density hh.density⟩
  | @jump t x y m hm he =>
    have heq : r = t := le_antisymm hr.2 hr.1
    subst r
    exact ⟨x,0,m,refl _ _ _ _,.jump hm he,zero_add m⟩
  | @trans a b c x y z m n h₁ h₂ ih₁ ih₂ =>
    rcases le_total r b with hl|hh
    · obtain ⟨w,k,l,hk,hl,hkl⟩ := ih₁ ⟨hr.1,hl⟩
      exact ⟨w,k,l+n,hk,.trans hl h₂,by rw [← add_assoc,hkl]⟩
    · obtain ⟨w,k,l,hk,hl,hkl⟩ := ih₂ ⟨hh,hr.2⟩
      exact ⟨w,m+k,l,.trans h₁ hk,hl,by rw [add_assoc,hkl]⟩

end Reach

/-- A first exit argument allowing differential bounds that are valid
only strictly before the alleged exit. -/
theorem stay {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (h : ∀ r ∈ Icc a b, (∀ t ∈ Ico a r, f t < B) → f r < B) :
    ∀ r ∈ Icc a b, f r < B := by
  intro r hr
  by_contra! he
  have hcl : IsClosed (Icc a b ∩ f ⁻¹' Ici B) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hk := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  obtain ⟨t,⟨ht,ht'⟩,hm⟩ := hk.exists_isLeast ⟨r,hr,he⟩
  apply (h t ht ?_).not_ge ht'
  intro s hs
  by_contra! he'
  exact hs.2.not_ge (hm ⟨⟨hs.1,hs.2.le.trans ht.2⟩,he'⟩)

end GsqgSingular.OldFlow
end
