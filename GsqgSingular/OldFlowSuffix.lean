/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowPairBounds
public import GsqgSingular.OldFlowActual

@[expose] public section

/-!
# Piecewise stability in an actual observed row

The velocity may switch measurably between the cumulative and corrected
fields. Two finite partitions, including jumps, are allowed. Only the
charges after the comparison time enter the normalized distance bound.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter MeasureTheory MovingFrame Scales FrameChain LayerScale
open TrialUpdate (Trials)
open BareTangent (previousStage previousWidth previous_pos)
open Causal.Observed (speed speed_regular speed_solenoidal)
open OldField (rowVelocity)
set_option maxRecDepth 4096

variable {U V : Velocity} {k η : ℝ → ℝ} {a S v l T₀ E : ℝ} {M : ℝ → Mat} {F : Frame T₀ M}

theorem Supports.mixed (h : Supports F v l a S V k (allowance l)) (hE : 0 ≤ E)
    (hu : ∀ t ∈ Icc 0 S, ∀ x, PV.radius (U t x - V t x) ≤ k t*E)
    (hc : S*E ≤ allowance l/2) (hη : ∀ t ∈ Icc 0 S, η t ∈ Icc 0 1) :
    Supports F v l a S (blend U V η) k (allowance l/2) := by
  refine h.exterior hE ?_ hc
  intro t ht x
  have he : blend U V η t x - V t x = η t • (U t x - V t x) := by
    rw [blend,sub_smul,one_smul,smul_sub]
    abel
  rw [he,← normE_eq_radius,normE_smul,abs_of_nonneg (hη _ ht).1]
  exact (mul_le_of_le_one_left (normE_nonneg _) (hη _ ht).2).trans (hu _ ht _)

def Suffixes (U : Velocity) (k : ℝ → ℝ) (S l K : ℝ) : Prop :=
  ∀ {a b A B m n : ℝ} {x y z r u q : Point}, b ≤ S →
    Reach U k 0 x a z A → Reach U k 0 y a r B →
    Reach U k a z b u m → Reach U k a r b q n →
    normE x/k 0 + (A+m) ≤ allowance l/2 →
    normE y/k 0 + (B+n) ≤ allowance l/2 →
    normE (z-r) / k a ≤ K * (normE (u-q) / k b + (m+n))

variable {α : ℝ}

set_option maxHeartbeats 1200000 in
theorem covered_suffixes (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ {first B c C c' C' S : ℝ} {n i : ℕ}
      {Ω : ℕ → Schauder.Window} {z : Trials Ω α b first c C} {y : ℕ → Stage b},
      FiniteHistory.physical ha hu n B z S → S ≤ T b → 0 < first →
      LayerScale.Growth b c' C' n (lengths y) → TrialWidths.TailBound n z →
      (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
      i ≤ n → Covered ha hu B S n z y i →
      ∀ η : ℝ → ℝ, Measurable η → (∀ t ∈ Icc 0 S, η t ∈ Icc 0 1) →
      let W := blend (rowVelocity ha hu B n z y i) (speed ha hu.le B (T_pos b) n z i) η
      let k := (y i).F.δ (w b i)
      (∃ a, Supports (previousStage y i).F (previousWidth b first i) (L b i) a S W k
        (allowance (L b i)/2)) ∧
      Suffixes W k S (L b i) (Q b (i+1)^5) := by
  filter_upwards [row_forcing ha hu,eventually_force_budget 0,eventually_gt_atTop 0,
    eventually_margins 0 0] with b h hcost hb hmarg
  intro first B c C c' C' S n i Ω z y hp hs hf hg hm he hi hcov η hη hw W k
  obtain ⟨a,hconf,hgrad⟩ := hcov
  let U := rowVelocity ha hu B n z y i
  let V := speed ha hu.le B (T_pos b) n z i
  let P := zone first y i
  have hR := BareTangent.wind_regular ha hu B n z y hi hp.2.positive hs
  have hv := previous_pos hf b i
  have hP : ChordDomain U V P S := by
    refine ⟨hR,speed_regular hp hs i,fun _ _ => narrow_convex _ _ _ _ _,?_⟩
    intro t ht
    apply (narrow_mem hv (Icc_subset_Icc_right hs ht)).mpr
    simp only [map_zero,Prod.fst_zero,Prod.snd_zero,abs_zero]
    exact ⟨by positivity,by positivity⟩
  have hl := one_lt_L hb i
  have hh := (inv_pos.mpr (L_pos b i)).le
  have hq := pow_le_one₀ hh (inv_le_one_of_one_le₀ hl.le) (n := 400)
  have h₀ : T b ≤ allowance (L b i)/2 := by
    simpa only [Real.rpow_zero,mul_one] using hcost i
  have hsup := Supports.mixed hconf (pow_nonneg hh 400)
    (fun _ ht => h (B := B) hf hg hm he i hi _ (Icc_subset_Icc_right hs ht))
    ((mul_le_mul_of_nonneg_right hs (pow_nonneg hh 400)).trans
      ((mul_le_of_le_one_right (T_pos b).le hq).trans h₀)) hw
  refine ⟨⟨a,hsup⟩,?_⟩
  intro s t A B' m r x x' z₀ z₁ u q ht h₁ h₂ h₃ h₄ hx hx'
  have ht' : t ∈ Icc 0 S := ⟨h₁.time.trans h₃.time,ht⟩
  have hs' : s ∈ Icc 0 S := ⟨h₁.time,h₃.time.trans ht⟩
  have htrace : ∀ t ∈ Icc 0 S, ∀ M ∈ samples U V P t, traceless M := by
    intro t ht
    have ht' := Icc_subset_Icc_right hs ht
    apply samples_forall
    rintro W (rfl|rfl) p _
    · exact (row_solenoidal ha hu B hf hg hm he hi ht').trace p
    · exact (speed_solenoidal ha hu B (T_pos b) n z i ht').trace p
  exact suffix_backward (K := Q b (i+1)^5) (g := (y i).F.g)
    hP hη (Eventually.of_forall hw) hs' ht' (w_pos b i)
    (fun _ hu => (y i).F.positive _ (Icc_subset_Icc_right hs hu)) htrace
    (fun _ hA hsel => trial_propagator hp hs hf hg hm he hi hgrad hA hsel)
    (hsup.occupies hv hs (hmarg i) hl ht hx) (hsup.occupies hv hs (hmarg i) hl ht hx')
    h₁ h₂ h₃ h₄

end GsqgSingular.OldFlow
end
