module

public import GsqgSingular.HyperplaneGraphEnergy

@[expose] public section

/-!
# The prescribed initial value in the original graph variables

For a graph normal y, the denominator in the paper is half the
squared norm of y on the two strips. The starting value below is
therefore twice the target times the flat graph divided by this
squared norm. The target is evaluated by backward propagation.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory Filter GsqgSingular.Propagator
open Band (Scales Profile)

variable {ν : Measure ℝ} {q R ε a t δ k M : ℝ}
variable (s : Scales q R ε) (p : Profile ε ν)

def graphPoint (y : FullGraph ν) (z : ℂ) :=
  (2 * z / (‖y‖:ℂ)^2) • graphFlat s p y

theorem graphPoint_bracket {y : FullGraph ν} (hy : y ≠ 0) (z : ℂ) :
    graphBracket s p y (graphPoint s p y z) = z := by
  have h : (‖y‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [graphPoint,graphBracket_flat,div_mul_cancel₀ _ (pow_ne_zero 2 h)]

theorem graphPoint_norm {y : FullGraph ν} (hy : y ≠ 0) (z : ℂ) :
    ‖graphPoint s p y z‖ = ‖2*z‖ / ‖y‖ := by
  have h := norm_ne_zero_iff.mpr hy
  rw [graphPoint,norm_smul,graphFlat_norm,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  field_simp

theorem graphPoint_min {y : FullGraph ν} (hy : y ≠ 0) (x : FullGraph ν) :
    ‖graphPoint s p y (graphBracket s p y x)‖ ≤ ‖x‖ := by
  rw [graphPoint_norm s p hy,← graphBracket_inner,div_le_iff₀ (norm_pos_iff.mpr hy),mul_comm]
  exact (norm_inner_le_norm (𝕜 := ℂ) (graphFlat s p y) x).trans_eq
    (by rw [graphFlat_norm])

namespace Schedule

variable [IsProbabilityMeasure ν] (w : Schedule a t δ) (hk : 0 ≤ k)
variable {N : ℝ → FullGraph ν}

def graphTarget (y : FullGraph ν) (z : ℂ) (N : ℝ → FullGraph ν) :=
  z - ∫ r in a..t, graphBracket s p (w.graphNormal s p hk y r) (w.graphForcing k N r)

def graphStart (y : FullGraph ν) (z : ℂ) (N : ℝ → FullGraph ν) :=
  graphPoint s p (w.graphNormal s p hk y a) (w.graphTarget s p hk y z N)

theorem graph_target_iff (hat : a ≤ t) (y : FullGraph ν) (z : ℂ)
    (hN : IntervalIntegrable N volume a t) {X : ℝ → FullGraph ν}
    (hX : w.GraphSolution q k N a (X a) X) :
    graphBracket s p y (X t) = z ↔
      graphBracket s p (w.graphNormal s p hk y a) (X a) = w.graphTarget s p hk y z N := by
  have hy := w.graphNormal_solution s p hk hat y
  have hy' : w.GraphSolution q k 0 t (w.graphNormal s p hk y t) (w.graphNormal s p hk y) :=
    ⟨hy.1,rfl,hy.2.2⟩
  have he := w.graph_bracket_integral s p hk hat hy' hX hN
  rw [hy.2.1] at he
  rw [graphTarget,← he,eq_sub_iff_add_eq,add_comm _ (_ - _),sub_add_cancel]

/-- The explicit initial value, its unique optimality, and the
length-independent forced estimate in graph coordinates. -/
theorem graph_control (hat : a ≤ t) (hB : w.GraphBounds s p k M)
    {y : FullGraph ν} (hy : y ≠ 0) (hi : graphBracket s p y y = 0)
    (ht : ∀ f, graphBracket s p y f = 0 → 0 ≤ w.formAt s p k t f)
    (z : ℂ) (hN : IntervalIntegrable N volume a t) :
    ∃ f : ℝ → FullGraph ν,
      w.GraphSolution q k N a (w.graphStart s p hk y z N) f ∧
      graphBracket s p y (f t) = z ∧
      (∀ g : ℝ → FullGraph ν, w.GraphSolution q k N a (g a) g →
        graphBracket s p y (g t) = z → ‖f a‖ ≤ ‖g a‖ ∧
          (‖g a‖ ≤ ‖f a‖ → EqOn g f (Icc a t))) ∧
      ∀ r ∈ Icc a t, ‖f r‖ ≤ 6 * factor (δ/2) M * Real.sqrt (factor (δ/2) M) *
        (2 * ‖z‖ / ‖y‖ + ∫ u in a..t, |w.lam u*k| * ‖N u‖) := by
  obtain ⟨f,hf,hz,hmin,hb⟩ := w.selected_graph s p hk hat
    ((w.graphBounds_iff s p hk M).mp hB) hy hi ((w.graphPlane_iff s p hk t y).mp ht) z hN
  have ha := left_mem_Icc.mpr hat
  have hn : w.graphNormal s p hk y a ≠ 0 :=
    flow_ne_zero (w.graphField_continuousOn s p hk) (right_mem_Icc.mpr hat) ha hy
  obtain ⟨g,hg,_⟩ := w.graph_ivp s p hk hN ha (w.graphStart s p hk y z N)
  have h₀ := hg.2.1
  have hg' : w.GraphSolution q k N a (g a) g := ⟨hg.1,rfl,hg.2.2⟩
  have htg : graphBracket s p y (g t) = z := by
    rw [w.graph_target_iff s p hk hat y z hN hg',h₀,graphStart]
    exact graphPoint_bracket s p hn _
  have hle : ‖g a‖ ≤ ‖f a‖ := by
    rw [h₀,graphStart,← (w.graph_target_iff s p hk hat y z hN hf).mp hz]
    exact graphPoint_min s p hn _
  have he : g a = f a := (hmin g hg' htg).2 hle ha
  refine ⟨f,?_,hz,hmin,hb⟩
  rwa [← h₀,he]

end Schedule
end GsqgSingular.Hyperplane
