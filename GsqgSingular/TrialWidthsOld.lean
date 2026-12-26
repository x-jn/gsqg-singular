/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.TrialWidthsLayers
public import GsqgSingular.TrialWidths
public import GsqgSingular.OldFieldBudget
public import GsqgSingular.TrialField
public import GsqgSingular.CausalObservedBudget

@[expose] public section

/-!
# Exterior realization at a finite trial

Only the geometric plateau condition and identification of the observed
matrix require information beyond the growth and amplitude assignments.
The younger field includes every active child, including i+1.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.TrialWidths
open LayerScale Scales FrameChain FiniteHistory TrialYoung
open TrialUpdate (Trials axis)
open Causal.Observed (cutoff)

variable {α b c C c' C' first B D d R : ℝ} {i n : ℕ}
  {W : ℕ → Schauder.Window} {z : Trials W α b first c C}

/-- The three scale comparisons required of the actual adjacent widths. -/
def Fits (α b D d R ρ δ : ℝ) (i : ℕ) : Prop :=
  4 * δ * R ≤ ρ / 4 ∧
  8 * H b i * R ^ 2 * (δ / ρ) ≤ D ^ (-(α-1)/2) ∧
  8 * H b (i+1) * d ^ (1-α) ≤ D ^ (-(α-1)/2)

theorem eventually_fits (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ {first c C : ℝ} {n : ℕ} {g : Lengths},
    0 < first → Growth b c C n g → Separated b first n g →
    ∀ i ≤ n, ∀ t ∈ Icc 0 (T b),
      let D := StripTimes.width α (L b i)
      Fits α b D (cutoff α b i) (D * Q b (i+1)^1000)
        (width b first g i t) (width b first g (i+1) t) i := by
  filter_upwards [OldField.eventually_budget ha hu] with b h
  intro first c C n g hf hg hs i hi t ht D
  obtain ⟨_,hd,hR,hbox,hold,hyoung⟩ := h i
  have hρ := hg.width hf hi ht
  have hsep := hs i hi t ht
  refine ⟨?_,?_,hyoung⟩
  · let R := D * Q b (i+1)^1000
    have hr : 0 < R := hd.trans_le hR
    calc
      _ ≤ 4 * (exp (-(9/10) * L b i ^ (9/10:ℝ)) * width b first g i t) * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsep (by norm_num)) hr.le
      _ = 4 * exp (-(9/10) * L b i ^ (9/10:ℝ)) * R * width b first g i t := by ring
      _ ≤ (1/4) * width b first g i t := mul_le_mul_of_nonneg_right hbox hρ.le
      _ = _ := by ring
  · exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hρ).mpr hsep)
      (mul_nonneg (mul_nonneg (by norm_num) (H_pos _ _).le) (sq_nonneg _))).trans hold

/-- Form the exterior realization with arbitrary horizontal lengths
satisfying the older plateau test. -/
theorem realized_of_plateau (ha : 1 < α) (hu : α < 2) (hb : 1 ≤ b) (hf : 0 < first)
    {y : ℕ → Stage b} (hg : Growth b c' C' n (lengths y))
    (hs : Separated b first n (lengths y)) (hm : TailBound n z)
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hi : i ≤ n) (t : Icc 0 (T b))
    (hfit : Fits α b D d R (width b first (lengths y) i t) (width b first (lengths y) (i+1) t) i)
    (l : ℕ → ℝ)
    (hl : ∀ j ≤ i, width b first (lengths y) j t / 2 ≤ l j)
    (hp : ∀ j ∈ Finset.range (i+1), ∀ x ∈ OldField.rectangle (axis y j t) (l j)
      (width b first (lengths y) j t / 2), layer ha hu.le B n z t j x = layer ha hu.le B n z t j 0)
    (hM : fderiv ℝ (OldField.old α (Finset.range (i+1)) (layer ha hu.le B n z t)) 0 =
      (y i).M t) :
    OldField.Realized α D d R (outer ha hu B n i d z (y i) t) := by
  have hlayers := layers_of_plateau ha hu.le hb hf hg hs he hi t l hl hp
  have hc : Continuous (younger ha hu.le B n z i t) :=
    younger_continuous ha hu.le B n i (z := fun _ : Point => z) (t := fun _ => t)
      (x := id) continuous_const continuous_const continuous_id
  refine ⟨width b first (lengths y) (i+1) t, 8 * H b (i+1), width b first (lengths y) i t,
    8 * H b i, (y i).F.e t, (y i).M t, Finset.range (i+1), layer ha hu.le B n z t,
    fun j => width b first (lengths y) j t, fun j => rate α b (lengths y) j t,
    l, fun j => axis y j t, younger ha hu.le B n z i t,
    hlayers, positive hg hf (Nat.succ_le_succ hi) t.property, (y i).F.unit t t.property,
    hc.measurable, younger_bound ha hu.le hf hg hm he hi t,
    younger_even ha hu.le B n z i t, hfit.1, hfit.2.1, hfit.2.2, hM,
    outer_eq ha hu B n i d z (y i) t⟩

/-- A per-time construction permitting any choices of D, d and R that
pass the three numerical comparisons. The horizontal half-width δ/2
suffices for this step. -/
theorem realized (ha : 1 < α) (hu : α < 2) (hb : 1 ≤ b) (hf : 0 < first)
    {y : ℕ → Stage b} (hg : Growth b c' C' n (lengths y))
    (hs : Separated b first n (lengths y)) (hm : TailBound n z)
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hi : i ≤ n) (t : Icc 0 (T b))
    (hfit : Fits α b D d R (width b first (lengths y) i t) (width b first (lengths y) (i+1) t) i)
    (hp : ∀ j ≤ i, ∀ x ∈ OldField.rectangle (axis y j t)
      (width b first (lengths y) j t / 2) (width b first (lengths y) j t / 2),
      strip ha hu.le B (T_pos b) n z j t x = 1)
    (hM : (y i).M t = Causal.Observed.matrix ha hu.le B (T_pos b) n z i t) :
    OldField.Realized α D d R (outer ha hu B n i d z (y i) t) := by
  have hl := layers ha hu.le hb hf hg hs he hi t
    (fun j => width b first (lengths y) j t / 2) (fun _ _ => le_rfl) hp
  refine realized_of_plateau ha hu hb hf hg hs hm he hi t hfit
    (fun j => width b first (lengths y) j t / 2) (fun _ _ => le_rfl) hl.plateau ?_
  unfold OldField.old
  rw [← speed_sum ha hu.le B n z t i,
    ← Causal.Observed.matrix_speed ha hu.le B (T_pos b) n z i t.property]
  exact hM.symm

/-- One base threshold works for every truncation, clock, time and trial. -/
theorem eventually_realized (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (C C' P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first → L b 0 ^ (-P) ≤ first ^ α →
    ∀ (W : ℕ → Schauder.Window) (z : Trials W α b first c C) (B : ℝ) (n : ℕ)
      (y : ℕ → Stage b) {c' : ℝ}, Growth b c' C' n (lengths y) →
      (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
    ∀ i ≤ n, ∀ t : Icc 0 (T b),
      (∀ j ≤ i, ∀ x ∈ OldField.rectangle (axis y j t)
        (width b first (lengths y) j t / 2) (width b first (lengths y) j t / 2),
        strip ha hu.le B (T_pos b) n z j t x = 1) →
      (y i).M t = Causal.Observed.matrix ha hu.le B (T_pos b) n z i t →
      let D := StripTimes.width α (L b i)
      OldField.Realized α D (cutoff α b i) (D * Q b (i+1)^1000)
        (outer ha hu B n i (cutoff α b i) z (y i) t) := by
  have ha' := zero_lt_one.trans ha
  filter_upwards [eventually_ge_atTop 1, eventually_width ha' P C',
    eventually_tail ha' hc C P, eventually_fits ha hu] with b hb hw hm hfit
  intro first hf hp W z B n y c' hg he i hi t hpl hM
  have hs := hw first hf hp hg
  exact realized ha hu hb hf hg hs (hm first hp W z n) he hi t
    (hfit hf hg hs i hi t t.property) hpl hM

end GsqgSingular.TrialWidths
