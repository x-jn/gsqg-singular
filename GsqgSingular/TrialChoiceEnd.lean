/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergy
public import GsqgSingular.FirstProfileScales
public import GsqgSingular.TrialInitialStrong

@[expose] public section

/-!
# Quantifier order in the finite recovery argument

Wave bounds precede the selection of stretching constants. The cutoff
order and the window precede the length of the row and the clock.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.TrialChoice
open FrameChain Scales RecoveryEnergy LayerScale SmoothStability
open TrialUpdate (Domain packetRate packetRate_bounds common_scales)
open TrialInitial (OutputBound common_cap)

variable {α b first c C τ k : ℝ} {i : ℕ} {d : WaveBounds}

theorem stretch_bound {S : ℝ} {y : ℕ → Stage b}
    (h : (y i).admissible c C τ i) (hs : S ≤ T b) (hk : 2*C ≤ k)
    (t : ℝ) (ht : t ∈ Icc 0 S) :
    |stretch y i t| ≤ k * H b (i+1) := by
  have ht' := Icc_subset_Icc_right hs ht
  have hu := FirstStretch.unit_norm ((y i).F.unit _ ht')
  have hc := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.size _ ht')) (H_pos _ _)
  have hH : H b i ≤ H b (i+1) :=
    (le_mul_of_one_le_left (H_pos b i).le (one_le_Q b (i+1))).trans_eq (H_succ b i).symm
  apply (FirstStretch.dot_matrix ((y i).M t) ((y i).F.e t) ((y i).F.e t)).trans
  refine (mul_le_of_le_one_right (by positivity) hu).trans
    ((mul_le_of_le_one_right (by positivity) hu).trans ?_)
  refine (mul_le_mul_of_nonneg_left (h.size _ ht') (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hk hH (H_pos _ _).le (by linarith)

def price (α : ℝ) := α * FirstScale.countExponent α + 1

theorem seed_width (ha : 1 < α) (hu : α < 2) (hd : d.good) :
    ∀ᶠ b : ℝ in atTop, ∀ f ∈ Icc d.lo d.hi,
      let δ := f / (FirstScale.waveCount α (L b 0) : ℝ)
      0 < δ ∧ δ ≤ 1 ∧ L b 0 ^ (-price α) ≤ δ ^ α := by
  filter_upwards [TrialYoung.first_amplitude (zero_lt_one.trans ha) hu hd.2.2.1,
    FirstProfile.scale_limit (p := fun _ => True) ha hu d.hi
      (Eventually.of_forall (fun _ => trivial))] with b h₁ h₂
  intro f hf
  have hx := h₂ f (hd.2.2.1.trans_le hf.1) hf.2
  exact ⟨hx.2.1,hx.2.2.1,h₁ f hf.1⟩

theorem closure_scale (ha : 1 < α) (hu : α < 2) (hd : d.good) :
    ∃ c C k : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 2*C ≤ k ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ Stretch.window d.hi →
    ∀ k' : ℝ, k ≤ k' → ∀ᶠ b : ℝ in atTop, laws d α b c C τ (packetRate α c) ∧
    ∀ f ∈ Icc d.lo d.hi,
      let δ := f / (FirstScale.waveCount α (L b 0) : ℝ)
      0 < δ ∧ δ ≤ 1 ∧ L b 0 ^ (-price α) ≤ δ^α ∧
      ∀ (β : ℝ) (m : ℕ), 1 ≤ β → β+5 ≤ m →
      ∀ (H J threshold : ℕ → ℝ), ∃ K : ℕ → ℝ,
        (∀ k, 1 ≤ K k) ∧ (∀ k, H k ≤ K k) ∧ OutputBound b m threshold J K ∧
        (PreparedChoices ha hu d b δ c C τ (packetRate α c) k' β (β+3) m K →
          ∃ F : Smooth, BlowupAt α (T b) (center F.val) ∧
          ∀ R : ℝ, 0 < R → BlowupAt α R ((T b / R) • center F.val)) := by
  obtain ⟨k,_,h⟩ := later ha hu
  obtain ⟨c,C,hc,hc',hC,hcommon⟩ := common_scales ha hu hd
  let k₀ := max k (2*C)
  refine ⟨c,C,k₀,hc,hc',hC,le_max_right _ _,?_⟩
  intro τ ht ht' k' hk'
  have hp := zero_lt_one.trans ha
  have hτ : τ ≤ 1 := ht'.trans ((min_le_left _ _).trans (by norm_num : (1/2:ℝ) ≤ 1))
  filter_upwards [hcommon τ ht ht',eventually_ge_atTop 40,seed_width ha hu hd,
    eventually_ge_atTop (GlobalEnergy.prefactor α GlobalEnergy.Cut.shape k'),
    eventually_ge_atTop (budget d (packetRate α c) C + 2),
    moving_mass hp hc C] with b hcf hb hw hf hbudget hy
  refine ⟨hcf.2.2,?_⟩
  intro f hfreq δ
  obtain ⟨hδ,hδ',hfloor⟩ := hw f hfreq
  refine ⟨hδ,hδ',hfloor,?_⟩
  intro β m hβ hm H J threshold
  obtain ⟨K,hK,hHK,hjs⟩ := common_cap hcf.1 m H J threshold
  refine ⟨K,hK,hHK,hjs,?_⟩
  intro hs
  have hmass (z : Domain α b δ c C K) (n j : ℕ) :
      TrialYoung.mass n (j+1) z ≤ 2 * Schauder.amplitude z (j+1) :=
    hy δ (TrialUpdate.box b δ K) z n j
  obtain ⟨F,hF⟩ := h.from_comparisons ((le_max_left k (2*C)).trans hk') hb hf hbudget hδ hδ'
    (zero_le_one.trans hβ) hm le_rfl hK hc hc' hC hcf.2.1 hd ht.le hτ
    (packetRate_bounds hp hc).1 hcf.2.2 hmass hs
  exact ⟨F,hF,fun _ hR => hF.rescale hR⟩

end GsqgSingular.TrialChoice
