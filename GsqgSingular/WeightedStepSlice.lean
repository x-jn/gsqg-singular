/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepLattice
public import GsqgSingular.Horizontal.LatticeInverse

@[expose] public section

/-!
# Spatial reconstruction of a finite horizontal band

The coefficient at zero is allowed. Derivatives in the vertical
variable are taken within the closed strip, including its endpoints.
The bounds use no count of the lattice points.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Horizontal.VerticalJet
open Horizontal (value value_le value_le_A)
open Horizontal.Capped (Grid phase phase_norm phase_period integral_phase_ne_zero)
open scoped ContDiff ComplexConjugate

variable {ε K x y : ℝ} {M a b : ℕ} {G : Grid}
    {A : ℤ → Jet (domain ε) M}

/-- The cutoff applies to the entire vertical jet. -/
def CutAt (G : Grid) (K : ℝ) (A : ℤ → Jet (domain ε) M) : Prop :=
  ∀ j, K < |G.freq j| → A j = 0

def slice (G : Grid) (A : ℤ → Jet (domain ε) M) (x y : ℝ) : ℂ :=
  ∑' j, phase G j x * value 0 (A j) y

def mixedSlice (G : Grid) (A : ℤ → Jet (domain ε) M) (a b : ℕ) (x y : ℝ) : ℂ :=
  ∑' j, (Complex.I * (G.freq j : ℂ))^a * phase G j x * value b (A j) y

theorem mixedSlice_zero (G : Grid) (A : ℤ → Jet (domain ε) M) (x y : ℝ) :
    mixedSlice G A 0 0 x y = slice G A x y := by
  simp only [mixedSlice,pow_zero,one_mul,slice]

def bandLabels (G : Grid) (K : ℝ) : Finset ℤ :=
  insert 0 (labels_finite G K).toFinset

theorem CutAt.outside (h : CutAt G K A) (j : ℤ) (hj : j ∉ bandLabels G K) :
    A j = 0 := by
  apply h
  by_contra! hb
  have hj₀ : j ≠ 0 := fun he => hj (Finset.mem_insert.mpr (Or.inl he))
  exact hj (Finset.mem_insert.mpr (Or.inr ((labels_finite G K).mem_toFinset.mpr ⟨hj₀,hb⟩)))

theorem CutAt.mixed_sum (h : CutAt G K A) (a b : ℕ) (x y : ℝ) :
    mixedSlice G A a b x y = ∑ j ∈ bandLabels G K,
      (Complex.I * (G.freq j : ℂ))^a * phase G j x * value b (A j) y := by
  apply tsum_eq_sum
  intro j hj
  simp [h.outside j hj,value,rep_zero]

theorem CutAt.sum (h : CutAt G K A) (x y : ℝ) :
    slice G A x y = ∑ j ∈ bandLabels G K, phase G j x * value 0 (A j) y := by
  simpa only [mixedSlice_zero,pow_zero,one_mul] using h.mixed_sum 0 0 x y

theorem CutAt.hasSum (h : CutAt G K A) (x y : ℝ) :
    HasSum (fun j => phase G j x * value 0 (A j) y) (slice G A x y) := by
  rw [h.sum]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  simp [h.outside j hj,value,rep_zero]

theorem CutAt.moment (h : CutAt G K A) (a : ℕ) :
    Summable (fun j => (1+|G.freq j|)^a * ‖A j‖) := by
  exact summable_of_ne_finset_zero (s := bandLabels G K)
    (fun j hj => by rw [h.outside j hj,norm_zero,mul_zero])

theorem phase_factor (G : Grid) (j : ℤ) (x : ℝ) (a : ℕ) :
    ‖(Complex.I * (G.freq j : ℂ))^a * phase G j x‖ = |G.freq j|^a := by
  simp only [norm_mul,norm_pow,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    phase_norm,one_mul,mul_one]

theorem CutAt.bound (h : CutAt G K A) (a b : ℕ) (x y : ℝ) :
    ‖mixedSlice G A a b x y‖ ≤ ∑' j, (1+|G.freq j|)^a * ‖A j‖ := by
  rw [h.mixed_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
    ((h.moment a).sum_le_tsum _ (fun _ _ => by positivity)))
  intro j _
  rw [norm_mul,phase_factor]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) a)
    ((value_le _ _ _).trans (norm_component_le _ _ _ _)) (norm_nonneg _) (by positivity)

theorem CutAt.total (h : CutAt G K A) (hab : a+b ≤ M) (x y : ℝ) :
    ‖mixedSlice G A a b x y‖ ≤ ∑' j, Horizontal.A 1 (G.freq j) (A j) := by
  have he : Summable (fun j => Horizontal.A 1 (G.freq j) (A j)) :=
    summable_of_ne_finset_zero (s := bandLabels G K)
      (fun j hj => by simp [h.outside j hj,Horizontal.A])
  rw [h.mixed_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
    (he.sum_le_tsum _ (fun _ _ => Horizontal.A_nonneg zero_le_one _ _)))
  intro j _
  rw [norm_mul,phase_factor]
  refine le_trans ?_ (value_le_A zero_le_one (G.freq j) (A j) (show b+a ≤ M by omega) y)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (by rw [Horizontal.P,one_mul]; exact le_add_of_nonneg_left zero_le_one) a) (norm_nonneg _)

theorem phase_horizontal (G : Grid) (j : ℤ) (x : ℝ) :
    HasDerivAt (phase G j) (phase G j x * ((G.freq j:ℂ) * Complex.I)) x := by
  have h' : HasDerivAt (fun t : ℝ => G.freq j*t) (G.freq j) x := by
    simpa using (hasDerivAt_id' x).const_mul (G.freq j)
  exact (h'.ofReal_comp.mul_const Complex.I).cexp

theorem CutAt.horizontal (h : CutAt G K A) (a b : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => mixedSlice G A a b t y) (mixedSlice G A (a+1) b x y) x := by
  simp_rw [h.mixed_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hd := ((phase_horizontal G j x).const_mul
    ((Complex.I * (G.freq j:ℂ))^a)).mul_const (value b (A j) y)
  convert hd using 1
  ring

theorem CutAt.vertical (h : CutAt G K A) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (a : ℕ) (hb : b < M) (x : ℝ) (hy : y ∈ domain ε) :
    HasDerivWithinAt (mixedSlice G A a b x) (mixedSlice G A a (b+1) x y) (domain ε) y := by
  have he := (domain_geometry hε hε').1
  change HasDerivWithinAt (fun t => mixedSlice G A a b x t) _ _ _
  simp_rw [h.mixed_sum]
  refine HasDerivWithinAt.fun_sum fun j _ => ?_
  exact (deriv_component _ _ he (A j) hb hy).const_mul _

theorem CutAt.horizontal_iterated (h : CutAt G K A) (a : ℕ) (y : ℝ) :
    iteratedDeriv a (fun t => slice G A t y) = fun x => mixedSlice G A a 0 x y := by
  induction a with
  | zero => simp [mixedSlice_zero]
  | succ a ih =>
    funext x
    rw [iteratedDeriv_succ,ih]
    exact (h.horizontal a 0 x y).deriv

theorem CutAt.iterated (h : CutAt G K A) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (a : ℕ) (hb : b ≤ M) (x : ℝ) (hy : y ∈ domain ε) :
    iteratedDerivWithin b (fun y => iteratedDeriv a (fun t => slice G A t y) x)
      (domain ε) y = mixedSlice G A a b x y := by
  simp_rw [h.horizontal_iterated]
  induction b generalizing y with
  | zero => simp
  | succ b ih =>
    rw [iteratedDerivWithin_succ]
    have hd := (domain_geometry hε hε').2
    exact ((h.vertical hε hε' a hb x hy).congr_of_mem
      (fun _ ht => ih (by omega) ht) hy).derivWithin (hd _ hy)

end GsqgSingular.WeightedStep

