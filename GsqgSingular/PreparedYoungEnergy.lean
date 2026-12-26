/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungBounds
public import GsqgSingular.PreparedYoungWindow
public import GsqgSingular.TrialSource

@[expose] public section

/-!
# Physical estimates including the vertical window

At every spatial order the derivatives of the windowed velocity are
globally bounded, integrable, and square integrable. The estimates are
Lipschitz with respect to the young scalar in L¹. They hold at every
physical time, including times before the passage through the spectral
threshold.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

namespace GsqgSingular.PreparedYoung

variable {α d T : ℝ} {f g : Field}

def localized (α d : ℝ) (f : Field) (i : Bool) : Field := window * speed α d f i

theorem localized_smooth (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) (i : Bool) :
    ContDiff ℝ ∞ (localized α d f i) :=
  window_smooth.mul (speed_smooth ha hd hi i)

theorem localized_exact (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f)
    (hf : narrow f) (i : Bool) (z : Point) :
    localized α d f i z =
      ζ z.2 * PV.Convolution.component i (EarlyKernel.Kd α d f z) := by
  rw [localized,Pi.mul_apply,window,speed]
  rcases le_total (1/2) |z.2| with hz|hz
  · rw [(velocity_exact ha hd hi hf hz).2]
  rw [ζ_zero (Or.inl (by linarith)),zero_mul,zero_mul]

theorem localized_sub (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) (hj : Integrable g)
    (i : Bool) : localized α d (f-g) i = localized α d f i - localized α d g i := by
  rw [localized,speed_sub ha hd hi hj,mul_sub]
  rfl

def charge (ha : 1 < α) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * windowCost j * strength ha (n-j)

theorem charge_nonneg (ha : 1 < α) (n : ℕ) : 0 ≤ charge ha n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (windowCost_nonneg _)) (strength_pos ha _).le

theorem localized_bound (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) (i : Bool) (n : ℕ) :
    Bound (fun z => ‖iteratedFDeriv ℝ n (localized α d f i) z‖) (charge ha n * size f) := by
  have hw : ContDiff ℝ n window := window_smooth.of_le (by simp)
  have hs : ContDiff ℝ n (speed α d f i) := (speed_smooth ha hd hi i).of_le (by simp)
  let g (j : ℕ) (z : Point) := (n.choose j : ℝ) * windowCost j *
    ‖iteratedFDeriv ℝ (n-j) (speed α d f i) z‖
  let a (j : ℕ) := (n.choose j : ℝ) * windowCost j * strength ha (n-j) * size f
  have h (j : ℕ) : Bound (g j) (a j) := by
    unfold g a
    rw [mul_assoc _ (strength ha (n-j))]
    exact (speed_bound ha hd hi i (n-j)).mul
      (mul_nonneg (Nat.cast_nonneg _) (windowCost_nonneg j))
  rw [charge,Finset.sum_mul]
  refine (bound_sum (X:=g) (a:=a) (Finset.range (n+1)) (fun j _ => h j)).apply
    (fun _ => norm_nonneg _)
    ((localized_smooth ha hd hi i).continuous_iteratedFDeriv (by simp)).norm (fun z => ?_)
  refine (norm_iteratedFDeriv_mul_le hw hs z (n:=n) le_rfl).trans ?_
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (window_bound j z) (Nat.cast_nonneg _)) (norm_nonneg _)

theorem localized_sub_bound (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f)
    (hj : Integrable g) (i : Bool) (n : ℕ) :
    Bound (fun z => ‖iteratedFDeriv ℝ n (localized α d f i) z -
      iteratedFDeriv ℝ n (localized α d g i) z‖) (charge ha n * size (f-g)) := by
  have h := localized_bound ha hd (hi.sub hj) i n
  rw [localized_sub ha hd hi hj] at h
  simpa only [iteratedFDeriv_sub_apply
    ((localized_smooth ha hd hi i).of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt
    ((localized_smooth ha hd hj i).of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt] using h

theorem physical (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) (i : Bool) (n : ℕ) :
    let D := iteratedFDeriv ℝ n (localized α d f i)
    (∀ z, ‖D z‖ ≤ charge ha n * size f) ∧
      Integrable (fun z => ‖D z‖ ^ 2) ∧ (∫ z, ‖D z‖^2) ≤ (charge ha n * size f)^2 :=
  ⟨(localized_bound ha hd hi i n).uniform,(localized_bound ha hd hi i n).square⟩

variable {X : Type*} [TopologicalSpace X] {a : X → Path}

theorem physical_time (ha : 1 < α) (hd : 1 ≤ d)
    (hi : TrialYoung.UniformL1 T a) (i : Bool) (n : ℕ) (v : X) (t : Icc 0 T)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ u : Icc 0 T in 𝓝 t, ∀ z,
    ‖iteratedFDeriv ℝ n (localized α d (a v u) i) z -
      iteratedFDeriv ℝ n (localized α d (a v t) i) z‖ < ε := by
  have h := charge_nonneg ha n
  filter_upwards [hi.2.1 v t (ε/(charge ha n+1)) (by positivity)] with u hu z
  have hg := localized_sub_bound ha hd (hi.1 v u u.property) (hi.1 v t t.property) i n
  refine (hg.uniform z).trans_lt ?_
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (size_nonneg _))
  exact (lt_div_iff₀' (by positivity : 0 < charge ha n+1)).mp hu

theorem physical_trial (ha : 1 < α) (hd : 1 ≤ d)
    (hi : TrialYoung.UniformL1 T a) (i : Bool) (n : ℕ) (v : X)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ u in 𝓝 v, ∀ t ∈ Icc 0 T, ∀ z,
    ‖iteratedFDeriv ℝ n (localized α d (a u t) i) z -
      iteratedFDeriv ℝ n (localized α d (a v t) i) z‖ < ε := by
  have h := charge_nonneg ha n
  filter_upwards [hi.2.2 v (ε/(charge ha n+1)) (by positivity)] with u hu t ht z
  have hg := localized_sub_bound ha hd (hi.1 u t ht) (hi.1 v t ht) i n
  refine (hg.uniform z).trans_lt ?_
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (size_nonneg _))
  exact (lt_div_iff₀' (by positivity : 0 < charge ha n+1)).mp (hu t ht)

end GsqgSingular.PreparedYoung
