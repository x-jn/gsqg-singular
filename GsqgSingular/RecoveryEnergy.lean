/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyBarrier
public import GsqgSingular.RecoveryEnergyPhysical
public import GsqgSingular.RecoveryEnergySource
public import GsqgSingular.TrialClosure

@[expose] public section

/-!
# Conditional reduction to strip choices, residuals and geometry

The energy score and the local L² score are discharged in this module.
The existence of the strip choices and their geometric estimates is an
external hypothesis. No unconditional singularity is asserted here.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

variable {α b c C k K first β D m τ c₀ : ℝ} {A : ℕ → ℝ} {d : WaveBounds}
  {hα : 1 < α} {hu : α < 2}

/-- The geometrical family E can use finitely many scores, including
none. No jet score, energy score, or physical recovery is requested. -/
def PreparedChoices (hα : 1 < α) (hu : α < 2) (d : WaveBounds)
    (b first c C τ c₀ k β D m : ℝ) (A : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ B : ℝ, 0 < B →
    ∃ (s : Domain α b first c C A → Wave → Smooth → Prop)
      (r : ℕ → Domain α b first c C A → Stage b → Wave → Smooth → Prop),
    firstChoice (seedRule (box b first A) s) d b τ ∧
    (∀ i, i+1 ≤ n → nextChoice (stepRule (box b first A) r) d α c C τ c₀ i) ∧
    ∀ p : ℕ → Entry (Domain α b first c C A) b,
      phased (box b first A) s r d α c C τ c₀ n p →
      ∀ z, agrees n p z →
      ∃ (W : ℕ → Path) (l : ℕ) (E : Fin l → ℝ → ℝ),
        Preparation hα hu B k m β D n z (fun i => (p i).y z) W E

theorem Later.from_comparisons (h : Later hα hu K)
    (hk : K ≤ k) (hb : 40 ≤ b) (hp : GlobalEnergy.prefactor α GlobalEnergy.Cut.shape k ≤ b)
    (hbudget : budget d c₀ C + 2 ≤ b) (hf : 0 < first) (hf' : first ≤ 1)
    (hβ : 0 ≤ β) (hm : β+5 ≤ m) (hD : β+3 ≤ D)
    (hA : ∀ v, 1 ≤ A v) (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C)
    (hr : room α b c) (hd : d.good) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (h₀ : 0 < c₀) (hl : laws d α b c C τ c₀)
    (hmass : ∀ z : Domain α b first c C A, ∀ n j,
      TrialYoung.mass n (j+1) z ≤ 2 * Schauder.amplitude z (j+1))
    (hs : PreparedChoices hα hu d b first c C τ c₀ k β D m A) :
    ∃ f : Smooth, BlowupAt α (T b) (center f.val) := by
  have hW : ∀ i, (0 : Point) ∈ (box b first A i).plateau := fun _ => rfl
  have hb' : 0 < b := by linarith
  refine from_update hα hu hb' hf hc (budget_pos (d := d) (c₀ := c₀) hC)
    (by linarith : 0 < D) (by norm_num : 0 < (1/2:ℝ)) (by norm_num : 0 < (3:ℝ))
    (box_nonempty hf hf' hA b) hW (box_caps hf hf' hA)
    (lower_le_upper (b := b) (first := first) (zero_lt_one.trans hα) hc' hC) ?_
  intro n B hB
  obtain ⟨s,r,hseed,hnext,hprep⟩ := hs n B hB
  refine update_of_steps hα hu hb' hC hr hd ht ht' h₀ hl hseed hnext ?_
  intro p hchain z hagr
  obtain ⟨W,l,E,hE⟩ := hprep p hchain z hagr
  exact h.recover hk hb hp hbudget hf hf' hβ hm hD (hchain.growth_at hl z)
    (matched_of_agrees hagr) (fun j _ => hmass z n j) hW hE

/-- Only moving layers require a relative bound on the younger mass.
Their lower amplitude bounds are independent of the initial width. -/
theorem moving_mass (hα : 0 < α) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ (first : ℝ) (Ω : ℕ → Window)
      (z : Trials Ω α b first c C) (n i : ℕ),
      TrialYoung.mass n (i+1) z ≤ 2 * Schauder.amplitude z (i+1) := by
  have hp : 0 < α*c/2 := by positivity
  filter_upwards [relative_amplitude hp hp (2*α*C)] with b hr
  intro first Ω z n i
  have ha : 0 < Schauder.amplitude z (i+1) :=
    (Real.exp_pos _).trans_le (z.2 (i+1)).property.1
  refine le_trans ?_ (le_mul_of_one_le_left ha.le (by norm_num : (1:ℝ) ≤ 2))
  refine (TrialYoung.mass_le n (i+1) z).trans (le_trans ?_ (z.2 (i+1)).property.1)
  rw [lower,neg_mul (2*α*C) (L b i),Real.exp_neg,inv_eq_one_div]
  apply (le_div_iff₀' (Real.exp_pos _)).mpr
  simpa only [neg_zero,zero_mul,Real.exp_zero] using hr i (Finset.range (n-(i+1)))

/-- The threshold for k depends only on α. With the wave bounds fixed,
the scales can be taken arbitrarily large. The number of layers, the clock
threshold and the constants in the profile envelope are chosen later. -/
theorem eventual_criterion (hα : 1 < α) (hu : α < 2) :
    ∃ K > 0, ∀ d : WaveBounds, d.good →
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ Stretch.window d.hi → ∀ k : ℝ, K ≤ k →
    ∀ᶠ b : ℝ in atTop,
    ∀ (first β D m : ℝ) (A : ℕ → ℝ),
      0 < first → first ≤ 1 →
      0 ≤ β → β+5 ≤ m → β+3 ≤ D → (∀ v, 1 ≤ A v) →
      PreparedChoices hα hu d b first c C τ (packetRate α c) k β D m A →
      ∃ f : Smooth, BlowupAt α (T b) (center f.val) ∧
        ∀ R : ℝ, 0 < R → BlowupAt α R ((T b / R) • center f.val) := by
  obtain ⟨K,hK,h⟩ := later hα hu
  refine ⟨K,hK,?_⟩
  intro d hd
  obtain ⟨c,C,hc,hc',hC,hcommon⟩ := common_scales hα hu hd
  refine ⟨c,C,hc,hc',hC,?_⟩
  intro τ ht ht' k hk
  have ha := zero_lt_one.trans hα
  have hτ : τ ≤ 1 := ht'.trans ((min_le_left _ _).trans (by norm_num : (1/2:ℝ) ≤ 1))
  filter_upwards [hcommon τ ht ht', eventually_ge_atTop 40,
    eventually_ge_atTop (GlobalEnergy.prefactor α GlobalEnergy.Cut.shape k),
    eventually_ge_atTop (budget d (packetRate α c) C + 2),
    moving_mass ha hc C] with b hcf hb hp hbudget hy
  intro first β D m A hf hf' hβ hm hD hA hs
  have hmass (z : Domain α b first c C A) (n j : ℕ) :
      TrialYoung.mass n (j+1) z ≤ 2 * Schauder.amplitude z (j+1) := by
    exact hy first (box b first A) z n j
  obtain ⟨f,hf⟩ := h.from_comparisons hk hb hp hbudget hf hf' hβ hm hD hA hc hc' hC
    hcf.2.1 hd ht.le hτ (packetRate_bounds ha hc).1 hcf.2.2 hmass hs
  exact ⟨f,hf,fun _ hR => hf.rescale hR⟩

end GsqgSingular.RecoveryEnergy
