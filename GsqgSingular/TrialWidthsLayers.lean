/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.TrialWidthsScale
public import GsqgSingular.TrialVelocity
public import GsqgSingular.TrialBarrier
public import GsqgSingular.OldFieldJets

@[expose] public section

/-!
# The older layers of a finite trial

The rectangle lengths can exceed the transverse half-widths. In particular
the same construction applies to a local test and to a long comparison box.
-/

noncomputable section
open Real Set
namespace GsqgSingular.TrialWidths
open LayerScale Scales FrameChain FiniteHistory TrialYoung
open TrialUpdate (Trials axis)

variable {α b c C c' C' first B : ℝ} {i n : ℕ}
  {W : ℕ → Schauder.Window} {z : Trials W α b first c C}

/-- Assemble older layers when the plateau test is made on the
already weighted physical layers. -/
theorem layers_of_plateau (ha : 1 < α) (hu : α ≤ 2) (hb : 1 ≤ b) (hf : 0 < first)
    {y : ℕ → Stage b} (hg : Growth b c' C' n (lengths y))
    (hs : Separated b first n (lengths y))
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hi : i ≤ n) (t : Icc 0 (T b)) (l : ℕ → ℝ)
    (hl : ∀ j ≤ i, width b first (lengths y) j t / 2 ≤ l j)
    (hp : ∀ j ∈ Finset.range (i+1), ∀ x ∈ OldField.rectangle (axis y j t) (l j)
      (width b first (lengths y) j t / 2), layer ha hu B n z t j x = layer ha hu B n z t j 0) :
    OldField.Layers α (width b first (lengths y) i t) (8 * H b i) (Finset.range (i+1))
      (layer ha hu B n z t) (fun j => width b first (lengths y) j t)
      (fun j => rate α b (lengths y) j t) l (fun j => axis y j t) := by
  have hi' : i ≤ n+1 := by omega
  have mem : ∀ j ∈ Finset.range (i+1), j ≤ i :=
    fun _ hj => Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  refine ⟨hg.width hf hi t.property, mul_nonneg (by norm_num) (H_pos _ _).le,
    sum_rate_le (zero_lt_one.trans ha) hu hb hg hi' t.property,
    fun j hj => hs.le hg hf hi' (mem j hj) t.property,
    fun j _ => TrialUpdate.axis_unit y j t.property,
    fun j hj => hl j (mem j hj), fun j _ => layer_regular ha hu B n z t j,
    fun j _ => layer_even ha hu B n z t j, ?_, hp⟩
  · intro j hj x
    have hji := mem j hj
    have h := layer_bound ha hu B n hf z t j x
    rw [he j (hji.trans hi), amplitude_rate hg hf (hji.trans hi') t.property] at h
    exact h

/-- Transfer the unweighted physical plateaux to the weighted older layers.
The rates and their sum are calculated from this trial's own stretches. -/
theorem layers (ha : 1 < α) (hu : α ≤ 2) (hb : 1 ≤ b) (hf : 0 < first)
    {y : ℕ → Stage b} (hg : Growth b c' C' n (lengths y))
    (hs : Separated b first n (lengths y))
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hi : i ≤ n) (t : Icc 0 (T b)) (l : ℕ → ℝ)
    (hl : ∀ j ≤ i, width b first (lengths y) j t / 2 ≤ l j)
    (hp : ∀ j ≤ i, ∀ x ∈ OldField.rectangle (axis y j t) (l j)
      (width b first (lengths y) j t / 2), strip ha hu B (T_pos b) n z j t x = 1) :
    OldField.Layers α (width b first (lengths y) i t) (8 * H b i) (Finset.range (i+1))
      (layer ha hu B n z t) (fun j => width b first (lengths y) j t)
      (fun j => rate α b (lengths y) j t) l (fun j => axis y j t) := by
  refine layers_of_plateau ha hu hb hf hg hs he hi t l hl ?_
  intro j hj x hx
  have hji := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hw := half_pos (hg.width hf (hji.trans hi) t.property)
  have hzero : (0 : Point) ∈ OldField.rectangle (axis y j t) (l j)
      (width b first (lengths y) j t / 2) := by
    simp only [OldField.rectangle, Set.mem_ofPred_eq, map_zero, Prod.fst_zero, Prod.snd_zero, abs_zero]
    exact ⟨hw.le.trans (hl j hji), hw.le⟩
  exact congrArg (Schauder.amplitude z j * ·)
    ((hp j hji x hx).trans (hp j hji 0 hzero).symm)

end GsqgSingular.TrialWidths
