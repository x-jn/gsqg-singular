/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitUpdate
public import GsqgSingular.StripLimitZFinal

@[expose] public section

/-!
# Singularity orders from the finite fixed point construction

The finite update is specified only by its two continuous coordinates
and estimates at its fixed points. The additional geometric information
is used only once the clock has been shown to agree with physical time.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit Scales LayerScale Schauder FiniteHistory

variable {α b first c C D r R γ Γ A : ℝ} {W : ℕ → Window} {lo hi : ℕ → ℝ}
variable (hα : 1 < α) (hu : α < 2)

/-- Strengthening of the finite update. The extra information consists
of the terminal strain and the geometry of all the layers conditional
on survival through T. In particular no conclusion about the limiting
datum appears in the hypotheses. -/
def orderedUpdate (b first c C D r R γ Γ A : ℝ) (W : ℕ → Window) (lo hi : ℕ → ℝ)
    (n : ℕ) (B : ℝ) : Prop :=
  ∃ F : Trials W lo hi → Trials W lo hi,
    (∀ i x, Continuous fun z => (profile (F z) i).val x) ∧
    (∀ i, Continuous fun z => Schauder.amplitude (F z) i) ∧
    ∀ z, F z = z →
      let q := strip hα hu.le B (T_pos b) n z
      ∃ g : Lengths, Growth b c C n g ∧
        (∀ i ≤ n, Schauder.amplitude z i = LayerScale.amplitude α b first g i) ∧
        recovery hα hu b first D r R n B z g ∧
        (physical hα hu n B z (T b) → EndStretch b γ Γ A n g ∧
          ∀ i ≤ n, ∀ t ∈ Icc 0 (T b), FlatDrop (q i t) (width b first g i t) r R)

/-- Each fixed row is needed only for arbitrarily large thresholds.
The lower threshold is chosen before selecting the fixed point. -/
theorem ordered_row (hf : 0 < first) (hD : 0 < D) (hW : ∀ i, (W i).profiles.Nonempty)
    (hI : lo ≤ hi) (n : ℕ)
    (h : ∃ᶠ B : ℝ in atTop, orderedUpdate hα hu b first c C D r R γ Γ A W lo hi n B) :
    ∃ (B : ℝ) (z : Trials W lo hi) (g : Lengths),
      let q := strip hα hu.le B (T_pos b) n z
      Growth b c C n g ∧
      (∀ i ≤ n, Schauder.amplitude z i = LayerScale.amplitude α b first g i) ∧
      physical hα hu n B z (T b) ∧
      (∀ t ∈ Icc 0 (T b), controlled b first D n g q t) ∧
      EndStretch b γ Γ A n g ∧
      ∀ i ≤ n, ∀ t ∈ Icc 0 (T b), FlatDrop (q i t) (width b first g i t) r R := by
  obtain ⟨B₀,hB₀,hi₀⟩ := datum_bounded (W := W) (lo := lo) (hi := hi) n
    (threshold b first C D lo hi n)
  obtain ⟨B,hupdate,hB⟩ := (h.and_eventually (eventually_ge_atTop B₀)).exists
  obtain ⟨F,hq,ha,hh⟩ := hupdate
  obtain ⟨z,hz⟩ := trial_fixed_point hW hI F hq ha
  obtain ⟨g,hg,he,hr,hgeom⟩ := hh z hz
  obtain ⟨hs,hv,_⟩ := recover_full hα hu hf hD (hB₀.trans_le hB) ((hi₀ _).trans_le hB) hg hr
  exact ⟨B,z,g,hg,he,hs,hv,hgeom hs⟩

/-- A single subsequence selected after the fixed points have been
obtained has every assertion in SingularLimit, including the orders. -/
theorem from_update_ordered (hb : 40 ≤ b) (hf : 0 < first) (hc : 0 < c) (hC : 0 < C)
    (hD : 0 < D) (hr : 0 < r) (hR : 0 < R)
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hA : 0 < A)
    (hW : ∀ i, (W i).profiles.Nonempty) (hcap : caps b first W) (hI : lo ≤ hi)
    (h : ∀ n, ∃ᶠ B : ℝ in atTop, orderedUpdate hα hu b first c C D r R γ Γ A W lo hi n B) :
    ∃ (B : ℕ → ℝ) (z : ℕ → Trials W lo hi),
      SingularLimit α (T b) (fun n => datum n (z n))
        (fun n => Clock.transported hα hu.le (B n) (datum n (z n))) := by
  choose B z g hh using fun n => ordered_row hα hu hf hD hW hI n (h n)
  have hg : ∀ n, Growth b c C n (g n) := fun n => (hh n).1
  obtain ⟨he, hinit, hp, hj⟩ := recovered_estimates hα hu (by linarith : 0 < b) hf hc hC hD
    hcap (B := B) (z := z) hg (fun n => (hh n).2.1)
    (fun n => (hh n).2.2.1) (fun n => (hh n).2.2.2.1)
  exact ⟨B,z,from_lengths_ordered hα hu hb hc hC hf hr hR hγ hΓ hA
    (f := fun n => datum n (z n))
    (u := fun n => Clock.physicalVelocity hα hu.le (B n) (datum n (z n)))
    (fun n => (hh n).2.2.1.2) he hg (fun n => (hh n).2.2.2.2.1)
    hinit hp hj (fun n => (hh n).2.2.2.2.2)⟩

end GsqgSingular.StripLimit
