/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialCut
public import GsqgSingular.TrialClosure

@[expose] public section

/-!
# The actual younger inputs in the finite assignment

The first field is represented by one central cell in physical variables.
In a moving frame the restriction is made after rescaling. Only the
unrestricted field is jointly continuous in the spatial variable.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology
namespace GsqgSingular.TrialYoung
open SmoothStability FiniteHistory LayerScale Scales FrameChain
open TrialUpdate (Trials packetRate packetRate_bounds)

variable {α b first c C γ τ : ℝ} {W : ℕ → Schauder.Window}
  (hα : 1 < α) (hu : α ≤ 2) (B : ℝ) (n : ℕ)
  {y : Trials W α b first c C → Stage b}

def radius (b : ℝ) (i : ℕ) : ℝ := (L b i ^ 30)⁻¹

theorem radius_pos (b : ℝ) (i : ℕ) : 0 < radius b i :=
  inv_pos.mpr (pow_pos (L_pos _ _) _)

def initialData (γ : ℝ) (z : Trials W α b first c C) : Path :=
  fun t => restrict π (2 * γ * first) (younger hα hu B n z 0 t)

def translated (i : ℕ) (z : Trials W α b first c C) (p : Stage b) : Path :=
  fun t x => (p.F.δ (w b i) t) ^ (-α) *
    younger hα hu B n z (i+1) t (p.F.A (w b i) t x)

def movingData (i : ℕ) (z : Trials W α b first c C) (p : Stage b) : Path :=
  fun t => restrict (Q b (i+1)) (radius b (i+1)) (translated hα hu B n i z p t)

theorem initial_raw :
    Continuous (Function.uncurry fun v : Trials W α b first c C × Icc 0 (T b) =>
      younger hα hu B n v.1 0 v.2) :=
  younger_continuous hα hu B n 0 (continuous_fst.fst) (continuous_fst.snd) continuous_snd

theorem moving_raw (i : ℕ) (hy : Family y) :
    Continuous (Function.uncurry fun v : Trials W α b first c C × Icc 0 (T b) =>
      translated hα hu B n i v.1 (y v.1) v.2) := by
  have hd := hy.frame.δ (w b i)
  have hp : ∀ v : Trials W α b first c C × Icc 0 (T b),
      0 < (y v.1).F.δ (w b i) v.2 := fun v => (y v.1).F.δ_pos (w_pos _ _) v.2.property
  have ha := hd.smul hy.frame.O
  exact ((hd.rpow_const (fun v => Or.inl (hp v).ne')).comp continuous_fst).mul
    (younger_continuous hα hu B n (i+1) continuous_fst.fst continuous_fst.snd
      ((ha.comp continuous_fst).clm_apply continuous_snd))

/-- Uniform in time and at a finite row size, including at trial values
where the smooth clock has already departed from physical time. -/
def UniformL1 {X : Type*} [TopologicalSpace X] (T : ℝ) (a : X → Path) : Prop :=
  (∀ z, ∀ t ∈ Icc 0 T, Integrable (a z t)) ∧
  (∀ z, ∀ t : Icc 0 T, ∀ ε : ℝ, 0 < ε →
      Filter.Eventually (fun u : Icc 0 T => (∫ x, |a z u x - a z t x|) < ε) (𝓝 t)) ∧
  ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 z,
      ∀ t ∈ Icc 0 T, (∫ x, |a v t x - a z t x|) < ε

theorem uniformL1_of_rect {X : Type*} [TopologicalSpace X] {T R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (a : X → Path)
    (hc : Continuous (Function.uncurry fun v : X × Icc 0 T => a v.1 v.2)) :
    UniformL1 T (fun z t => restrict R r (a z t)) := by
  refine ⟨?_,?_,?_⟩
  · intro z t ht
    exact restrict_integrable _ _ (hc.comp
      ((continuous_const (y := (z, (⟨t,ht⟩ : Icc (0:ℝ) T)))).prodMk continuous_id))
  · intro z t ε hε
    exact time_continuous (F := fun s : Icc 0 T => a z s) hR hr
      (hc.comp (((continuous_const (y := z)).prodMk continuous_fst).prodMk continuous_snd)) t hε
  · intro z ε hε
    filter_upwards [restriction_continuous hR hr hc z hε] with v hv
    exact fun t ht => hv ⟨t,ht⟩

theorem initial_continuous (hf : 0 < first) (hg : 0 < γ) :
    UniformL1 (T b) (initialData (W := W) (c := c) (C := C) (first := first)
      (b := b) hα hu B n γ) :=
  uniformL1_of_rect pi_pos.le (by positivity : 0 ≤ 2*γ*first)
    (fun z => younger hα hu B n z 0) (initial_raw hα hu B n)

theorem moving_continuous (i : ℕ) (hy : Family y) :
    UniformL1 (T b) (fun z => movingData hα hu B n i z (y z)) :=
  uniformL1_of_rect (Q_pos b (i+1)).le (radius_pos b (i+1)).le
    (fun z => translated hα hu B n i z (y z)) (moving_raw hα hu B n i hy)

theorem initial_even (γ : ℝ) (z : Trials W α b first c C)
    (t : Icc 0 (T b)) (x : Point) :
    initialData hα hu B n γ z t (-x) = initialData hα hu B n γ z t x :=
  restrict_even _ _ (younger_even hα hu B n z 0 t) x

theorem moving_even (i : ℕ) (z : Trials W α b first c C) (p : Stage b)
    (t : Icc 0 (T b)) (x : Point) :
    movingData hα hu B n i z p t (-x) = movingData hα hu B n i z p t x := by
  apply restrict_even
  intro x
  simp only [translated, map_neg, younger_even hα hu B n z (i+1) t]

theorem initial_bound (hf : 0 < first) (γ : ℝ) (z : Trials W α b first c C)
    (t : Icc 0 (T b)) (x : Point) :
    |initialData hα hu B n γ z t x| ≤ mass n 0 z := by
  have h := younger_range hα hu hf B n z 0 t x
  by_cases hx : x ∈ rect π (2 * γ * first)
  · rw [initialData, restrict, indicator_of_mem hx,abs_of_nonneg h.1]
    exact h.2
  rw [initialData, restrict, indicator_of_notMem hx, abs_zero]
  exact mass_nonneg hf n 0 z

theorem moving_bound (hf : 0 < first) (i : ℕ) (z : Trials W α b first c C)
    (p : Stage b) (t : Icc 0 (T b)) (x : Point) :
    |translated hα hu B n i z p t x| ≤
      (w b i / p.F.g t) ^ (-α) * mass n (i+1) z := by
  have h := younger_range hα hu hf B n z (i+1) t (p.F.A (w b i) t x)
  have hx := (Real.rpow_pos_of_pos (p.F.δ_pos (w_pos b i) t.property) (-α)).le
  rw [translated,abs_of_nonneg (mul_nonneg hx h.1)]
  exact mul_le_mul_of_nonneg_left h.2 hx

theorem translated_continuous (i : ℕ) (z : Trials W α b first c C) (p : Stage b)
    (t : Icc 0 (T b)) : Continuous (translated hα hu B n i z p t) :=
  continuous_const.mul (younger_continuous hα hu B n (i+1)
    continuous_const continuous_const (p.F.A (w b i) t).continuous)

theorem moving_mass (hf : 0 < first) (i : ℕ) (z : Trials W α b first c C)
    (p : Stage b) (t : Icc 0 (T b)) :
    (∫ x, |movingData hα hu B n i z p t x|) ≤
      4 * Q b (i+1) * radius b (i+1) * ((w b i / p.F.g t) ^ (-α) * mass n (i+1) z) :=
  restrict_mass (Q_pos _ _).le (radius_pos _ _).le
    (translated_continuous hα hu B n i z p t)
    (fun x _ => moving_bound hα hu B n hf i z p t x)

theorem restrict_support {R r : ℝ} {f : Field} {x : Point}
    (h : restrict R r f x ≠ 0) : |x.1| ≤ R ∧ |x.2| ≤ r := by
  apply (rect_mem _).mp
  exact by_contra fun hn => h (indicator_of_notMem hn f)

end GsqgSingular.TrialYoung
