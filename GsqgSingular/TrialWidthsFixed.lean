/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.TrialWidthsOld
public import GsqgSingular.TrialSource

@[expose] public section

/-!
# Coefficient bounds for an actual finite update

The constants precede the choice of row and clock. For admissibility
of the exterior field the two remaining tests are the central plateau
and the agreement of the matrix with the observation.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.TrialWidths
open LayerScale Scales FrameChain FiniteHistory TrialYoung SmoothStability
open TrialUpdate (Trials axis Entry packetRate packetRate_bounds phased agrees)
open Causal.Observed (cutoff)

variable {α b c C c' C' first B : ℝ} {i n : ℕ} {g : Lengths}
  {W : ℕ → Schauder.Window} {z : Trials W α b first c C}

/-- Time continuity in L¹ of the whole younger profile on the torus.
The spatial cut selects a single fundamental cell. -/
theorem uniform_cell (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (n i : ℕ) :
    UniformL1 (T b) (fun (z : Trials W α b first c C) t =>
      cell.indicator (younger ha hu B n z i t)) := by
  have he : cell = rect π π := by rw [cell, ← Icc_prod_Icc, rect]
  rw [he]
  exact uniformL1_of_rect pi_pos.le pi_pos.le
    (fun z : Trials W α b first c C => younger ha hu B n z i)
    (younger_continuous ha hu B n i continuous_fst.fst continuous_fst.snd continuous_snd)

/-- The actual normalized rate can replace the envelope 4H, including
when the terminal trial has no child. -/
theorem younger_sharp (ha : 1 < α) (hu : α ≤ 2) (hf : 0 < first)
    (hg : Growth b c' C' n g) (hm : TailBound n z)
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first g j)
    (hi : i ≤ n) (t : Icc 0 (T b)) (x : Point) :
    |younger ha hu B n z i t x| ≤
      2 * rate α b g (i+1) t * width b first g (i+1) t ^ α := by
  rw [mul_assoc, ← amplitude_rate hg hf (Nat.succ_le_succ hi) t.property]
  have hp : 0 < amplitude α b first g (i+1) :=
    amplitude_pos hf (fun _ hj => hg.pos (by omega) (right_mem_Icc.mpr (T_pos b).le))
  rcases hi.eq_or_lt with rfl|hi'
  · rw [younger_last]
    simp only [Pi.zero_apply, abs_zero]
    exact mul_nonneg zero_le_two hp.le
  obtain ⟨h₁,h₂⟩ := younger_le (B := B) ha hu hf hm he hi' t x
  rw [abs_of_nonneg h₁]
  exact h₂

/-- Application to a fixed point of a finite phase chain, with the
packet rate chosen by the actual update and its own growth constant. -/
theorem fixed_trial {α c : ℝ} (ha : 1 < α) (hu : α < 2) (hc : 0 < c)
    (d : WaveBounds) (C P τ : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first → L b 0 ^ (-P) ≤ first ^ α →
    laws d α b c C τ (packetRate α c) →
    ∀ (W : ℕ → Schauder.Window) (z : Trials W α b first c C) (B : ℝ) (n : ℕ)
      (s : Trials W α b first c C → Wave → Smooth → Prop)
      (r : ℕ → Trials W α b first c C → Stage b → Wave → Smooth → Prop)
      (o : ℕ → Entry (Trials W α b first c C) b),
      phased W s r d α c C τ (packetRate α c) n o → agrees n o z →
      let y := fun j => (o j).y z
      let g := lengths y
      let δ := width b first g
      let q := strip ha hu.le B (T_pos b) n z
      Separated b first n g ∧
      (∀ i ≤ n+1, ∀ t ∈ Icc 0 (T b), rate α b g i t ≤ 4 * H b i ∧
        (∑ j ∈ Finset.range (i+1), rate α b g j t) ≤ 8 * H b i) ∧
      (∀ i < n, ∀ (t : Icc 0 (T b)) (x : Point),
        younger ha hu.le B n z i t x ∈ Icc 0 (2 * amplitude α b first g (i+1))) ∧
      younger ha hu.le B n z n = 0 ∧
      (∀ i ≤ n, ∀ t : Icc 0 (T b), ∀ x, δ i t ^ (-α) * |younger ha hu.le B n z i t x| ≤
        exp (-(16*packetRate α c) * L b i)) ∧
      (∀ i ≤ n, ∀ t : Icc 0 (T b), (∀ j ≤ i, ∀ x ∈ OldField.rectangle
        (axis y j t) (δ j t / 2) (δ j t / 2), q j t x = 1) →
        (y i).M t = Causal.Observed.matrix ha hu.le B (T_pos b) n z i t →
        let D := StripTimes.width α (L b i)
        OldField.Realized α D (cutoff α b i) (D * Q b (i+1)^1000)
          (outer ha hu B n i (cutoff α b i) z (y i) t)) := by
  have ha' := zero_lt_one.trans ha
  obtain ⟨h₀,_,h₁⟩ := packetRate_bounds ha' hc
  have hd : 16 * packetRate α c < α*c/2 := by linarith
  let C' := budget d (packetRate α c) C
  filter_upwards [eventually_ge_atTop 1, eventually_width ha' P C',
    eventually_younger ha hu.le hc C P, eventually_normalized ha hu.le hc hd C P,
    eventually_realized ha hu hc C C' P] with b hb hw hy hn hr
  intro first hf hp hl W z B n s r o ho hz y g δ q
  have hg : Growth b c C' n g := ho.growth_at hl z
  have he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first g j :=
    fun j hj => (hz j hj).2
  exact ⟨hw first hf hp hg,
    fun _ hi _ ht => ⟨rate_le ha' hu.le hg hi ht, sum_rate_le ha' hu.le hb hg hi ht⟩,
    hy first hf hp W z B n g he, younger_last ha hu.le B n z,
    hn first hf hp W z B n g hg he, hr first hf hp W z B n y hg he⟩

end GsqgSingular.TrialWidths
