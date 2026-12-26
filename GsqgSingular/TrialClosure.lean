/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialDomain
public import GsqgSingular.TrialBarrier
public import GsqgSingular.Prescribe

@[expose] public section

/-!
# From continuous single-step choices and strict estimates to one datum

This is an implication. Both the construction of the first and subsequent
waves and the strict estimates for the physical comparison are inputs.
The profile bounds are uniform in the truncation and modified clock.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.TrialUpdate
open FrameChain LayerScale Scales SmoothStability FiniteHistory

variable {α b first c C τ c₀ D : ℝ} {K : ℕ → ℝ} {d : WaveBounds}

abbrev Domain (α b first c C : ℝ) (K : ℕ → ℝ) :=
  Trials (box b first K) α b first c C

theorem from_steps (hα : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first)
    (hf' : first ≤ 1) (hK : ∀ m, 1 ≤ K m) (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C)
    (hD : 0 < D) (hr : room α b c) (hd : d.good)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) (hl : laws d α b c C τ c₀)
    (steps : ∀ n : ℕ, ∀ B : ℝ, 0 < B →
      ∃ (s : Domain α b first c C K → Wave → Smooth → Prop)
        (r : ℕ → Domain α b first c C K → Stage b → Wave → Smooth → Prop),
      firstChoice (seedRule (box b first K) s) d b τ ∧
      (∀ i, i+1 ≤ n → nextChoice (stepRule (box b first K) r) d α c C τ c₀ i) ∧
      ∀ p : ℕ → Entry (Domain α b first c C K) b,
        phased (box b first K) s r d α c C τ c₀ n p →
        ∀ x, agrees n p x →
        ∃ (m : ℕ) (E : Fin (m+1) → ℝ → ℝ),
          (∀ j, ContinuousOn (E j) (Icc 0 (T b))) ∧ (∀ j, E j 0 < 1) ∧
          ∀ t ∈ Ioc 0 (T b), physical hα hu n B x t →
          (∀ j, ∀ u ∈ Icc 0 t, E j u ≤ 1) →
          (∀ j, E j t < 1) ∧
          (∀ u ∈ Icc 0 t, controlled b first D n (rowLengths p x)
            (strip hα hu.le B (T_pos b) n x) u) ∧
          TrialGap.small (strip hα hu.le B (T_pos b) n x n t)
            (axis (fun i => (p i).y x) n t) (width b first (rowLengths p x) n t)) :
    ∃ f : Smooth, BlowupAt α (T b) (center f.val) := by
  have hW : ∀ i, (0 : Point) ∈ (box b first K i).plateau := fun _ => rfl
  refine from_update hα hu hb hf hc (budget_pos (d := d) (c₀ := c₀) hC) hD
    (by norm_num : 0 < (1/2:ℝ)) (by norm_num : 0 < (3:ℝ))
    (box_nonempty hf hf' hK b) hW (box_caps hf hf' hK)
    (lower_le_upper (b := b) (first := first) (zero_lt_one.trans hα) hc' hC) ?_
  intro n B hB
  obtain ⟨s,r,hs,hn,h⟩ := steps n B hB
  refine update_of_steps hα hu hb hC hr hd ht ht' h₀ hl hs hn ?_
  intro p hp x hx
  obtain ⟨m,E,hE,hstart,hi⟩ := h p hp x hx
  exact recover_by_improvement hα hu hW hf (fun i => (p i).y x) (hp.growth_at hl x)
    E hE hstart hi


/-- Order the small constants so that the young-to-parent amplitude
ratio can pay for the moving packet before the first scale is fixed. -/
def packetRate (α c : ℝ) : ℝ := min 1 (α*c/8) / 16

theorem packetRate_bounds (hα : 0 < α) (hc : 0 < c) :
    0 < packetRate α c ∧ packetRate α c ≤ 1 ∧
    64 * packetRate α c ≤ α*c/2 := by
  unfold packetRate
  exact ⟨by positivity, by linarith [min_le_left (1:ℝ) (α*c/8)],
    by linarith [min_le_right (1:ℝ) (α*c/8)]⟩

theorem common_scales (hα : 1 < α) (hu : α < 2) (hd : d.good) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ Stretch.window d.hi →
      ∀ᶠ b : ℝ in atTop, 0 < b ∧ room α b c ∧ laws d α b c C τ (packetRate α c) := by
  obtain ⟨c,C,hc,hc',hC,hl⟩ := eventually_laws hd
  have ha := zero_lt_one.trans hα
  obtain ⟨h₀,h₀',_⟩ := packetRate_bounds ha hc
  refine ⟨c,C,hc,hc',hC,?_⟩
  intro τ ht ht'
  exact (eventually_gt_atTop 0).and
    ((eventual_room ha hc).and (hl α τ _ ha hu ht ht' h₀ h₀'))

end GsqgSingular.TrialUpdate
