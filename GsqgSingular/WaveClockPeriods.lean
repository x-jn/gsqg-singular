/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WaveClockFirst
public import GsqgSingular.WaveClockEquation
public import GsqgSingular.GraphLevelPeriodic

@[expose] public section

/-!
# The initial period cell and translated graph

The horizontal wavelength of the graph and the period of the square
cell are related by λ_f P = 2π N. The translation t ↦ t − T leaves
every spatial derivative in the admissibility hypotheses unchanged.
-/

noncomputable section
namespace GsqgSingular.FirstScale

open Set Real Filter GsqgSingular.GraphLevel GsqgSingular.TimeChange

variable {T e f t P M : ℝ} {Z : Event → ℝ} {p : ℝ → ℝ}

theorem cell_size {α : ℝ} (ha : 0 < α) (ha' : α < 2) (hi : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ f : ℝ, 0 < f → f ≤ hi →
      let N := waveCount α L
      let δ := f / (N : ℝ)
      let P := 2*π / δ
      0 < N ∧ 0 < δ ∧ 5/2 < P ∧ δ * P = 2*π ∧ f * P = 2*π*N := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_gt_atTop (5/2 * hi / (2*π))]
    with L hL hc
  intro f hf hu N δ P
  have hn : L ≤ (N : ℝ) := (waveCount_bounds ha ha' hL).2.1
  have hn' : 0 < (N : ℝ) := lt_of_lt_of_le (by linarith) hn
  have hδ : 0 < δ := div_pos hf hn'
  have hw := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp hc
  refine ⟨by exact_mod_cast hn',hδ,?_,mul_div_cancel₀ _ hδ.ne',?_⟩
  · unfold P δ
    rw [div_div_eq_mul_div,lt_div_iff₀ hf,mul_comm (2*π)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (by norm_num))
      (hw.trans_le (mul_le_mul_of_nonneg_right hn (by positivity)))
  · unfold P δ
    field_simp

def firstGraph (T : ℝ) (Z : Event → ℝ) : Event → ℝ :=
  fun z => Z ((z.1.1-T,z.1.2),z.2)

theorem physicalGraph_one (T : ℝ) (Z : Event → ℝ) :
    physicalGraph T (fun _ => 1) Z = firstGraph T Z := by
  funext z
  simp only [physicalGraph,eventClock,Function.comp_apply,unit_clock,firstGraph]

theorem first_admissible (hT : 0 < T) (A : Admissible e (Icc (-T) 0) p Z) :
    Admissible e (Icc 0 T) p (firstGraph T Z) := by
  rw [← unit_span] at A
  rw [← physicalGraph_one]
  exact (unit_change hT.le).admissible_graph hT continuousOn_const A

theorem first_horizontal_bound (hT : 0 < T) (A : Admissible e (Icc (-T) 0) p Z)
    (ht : t ∈ Icc 0 T) (hM : HorizontalBound (Icc (-T) 0) e Z (t-T) M) :
    HorizontalBound (Icc 0 T) e (firstGraph T Z) t M := by
  rw [← unit_span] at A hM
  rw [← physicalGraph_one]
  apply (unit_change hT.le).horizontal_bound hT A ht
  rw [unit_clock]
  exact hM

/-- The periodic graph in physical time. -/
def firstPath (hP : 0 < P) (T f : ℝ) (p : ℝ → ℝ) (Z : Event → ℝ) : Path :=
  fun t => periodize hP (scalarPath p (fun _ => f) (firstGraph T Z) t)

/-- Both periods hold on the actual square cell, for the rounded wave
count (or any integer count compatible with fP). -/
theorem first_periods {N : ℕ} (hP : 0 < P) (hT : 0 < T)
    (A : Admissible e (Icc (-T) 0) p Z) (hN : f * P = 2*π*N)
    (hZ : ∀ y ∈ bands e, Function.Periodic (fun x => Z ((t-T,x),y)) (2*π*N)) :
    (∀ y, Function.Periodic (fun x => firstPath hP T f p Z t (x,y)) P) ∧
    (∀ x, Function.Periodic (fun y => firstPath hP T f p Z t (x,y)) P) := by
  refine ⟨fun y => (first_admissible hT A).periodize_horizontal
    (lam := fun _ => f) (t := t) hP ?_ y, periodize_vertical hP _⟩
  rw [hN]
  exact hZ

end GsqgSingular.FirstScale
