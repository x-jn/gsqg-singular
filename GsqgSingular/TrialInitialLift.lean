/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.StripMap
public import GsqgSingular.TrialMollify
public import GsqgSingular.SmoothDomain
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The raw and mollified periodic outputs of a moving strip

Both profiles fit in a common rectangle strictly inside the cell.
-/

noncomputable section
open Set Filter Real
open scoped Topology ContDiff
namespace GsqgSingular.TrialInitial
open StripMollify StripMap SmoothStability

variable {δ R ε : ℝ} {W : Field}

structure Fit (R ε δ : ℝ) : Prop where
  large : 2 ≤ R
  tiny : R*δ ≤ 1
  width : 0 < δ
  radius : 0 < ε
  small : ε < 1/10

theorem Fit.long (a : Fit R ε δ) : 1 ≤ R := one_le_two.trans a.large

theorem Fit.support (a : Fit R ε δ) {x : Point}
    (hx : |x.1| ≤ R * δ) (hy : |x.2| ≤ 5/4 * δ) : ‖x‖ ≤ 1 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (hx.trans a.tiny) (hy.trans
    ((mul_le_mul_of_nonneg_right (show (5:ℝ)/4 ≤ R by linarith [a.large]) a.width.le).trans a.tiny))

theorem Fit.inside (a : Fit R ε δ) {x : Point} (hx : ‖x‖ ≤ R) : δ • x ∈ cell := by
  have hπ : ‖δ • x‖ ≤ π := by
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos a.width,mul_comm]
    exact (mul_le_mul_of_nonneg_right hx a.width.le).trans (a.tiny.trans (by linarith [pi_gt_three]))
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le] at hπ
  exact ⟨⟨hπ.1.1,hπ.2.1⟩,⟨hπ.1.2,hπ.2.2⟩⟩

theorem Fit.raw_vanish (a : Fit R ε δ) (h : Slice W) {x : Point}
    (hx : R * δ ≤ |x.1| ∨ 5/4 * δ ≤ |x.2|) : raw R δ W x = 0 := by
  have hw := a.width
  rcases hx with hx|hx
  · have h₁ : 9/10 * R ≤ |(δ⁻¹ • x).1| := by
      change _ ≤ |δ⁻¹ * x.1|
      rw [abs_mul,abs_of_pos (inv_pos.mpr hw), ← div_eq_inv_mul,le_div_iff₀ hw]
      exact (mul_le_mul_of_nonneg_right (by linarith [a.large] : 9/10 * R ≤ R) hw.le).trans hx
    rw [raw, truncate, window_zero a.long h₁,zero_mul]
  · have h₂ : 23/20 ≤ |(δ⁻¹ • x).2| := by
      change _ ≤ |δ⁻¹ * x.2|
      rw [abs_mul,abs_of_pos (inv_pos.mpr hw), ← div_eq_inv_mul,le_div_iff₀ hw]
      exact (mul_le_mul_of_nonneg_right (by norm_num : (23:ℝ)/20 ≤ 5/4) hw.le).trans hx
    rw [raw, truncate, h.vanish _ h₂,mul_zero]

theorem Fit.raw_support (a : Fit R ε δ) (h : Slice W) :
    ∀ x, raw R δ W x ≠ 0 → ‖x‖ ≤ 1 := by
  intro x hn
  exact a.support (le_of_not_ge (fun h₁ => hn (a.raw_vanish h (.inl h₁))))
    (le_of_not_ge (fun h₂ => hn (a.raw_vanish h (.inr h₂))))

theorem Fit.smooth_support (a : Fit R ε δ) (h : Slice W) :
    ∀ x, initial R ε δ W x ≠ 0 → ‖x‖ ≤ 1 := by
  intro x hn
  have hv := initial_vanish h a.long a.width a.radius a.small (z := x)
  exact a.support (le_of_not_ge (fun h₁ => hn (hv (.inl h₁))))
    (le_of_not_ge (fun h₂ => hn (hv (.inr h₂))))

theorem one_pi : (1:ℝ) < π := by linarith [pi_gt_three]

def lift (R δ : ℝ) (W : Field) := periodize (raw R δ W)

def pack (a : Fit R ε δ) (h : Slice W) : Smooth :=
  ⟨periodize (initial R ε δ W),
    periodize_smooth one_pi (a.smooth_support h) (initial_smooth h.regular.continuous R δ a.radius),
    periodize_periodic one_pi (a.smooth_support h)⟩

theorem pack_range (a : Fit R ε δ) (h : Slice W) (x : Point) :
    (pack a h).val x ∈ Icc (0:ℝ) 1 := initial_range h R δ a.radius _

theorem pack_even (a : Fit R ε δ) (h : Slice W) (x : Point) :
    (pack a h).val (-x) = (pack a h).val x :=
  periodize_even one_pi (a.smooth_support h) (initial_even h R ε δ) x

theorem pack_flat (a : Fit R ε δ) (h : Slice W) {x : Point}
    (hx : |x.1| ≤ 1/2 * R) (hy : |x.2| ≤ 3/4) : (pack a h).val (δ • x) = 1 := by
  have hi := a.inside (x := x) (by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (by linarith [a.large]) (by linarith [a.large]))
  change periodize (initial R ε δ W) (δ • x) = _
  rw [periodize_cell one_pi (a.smooth_support h) hi]
  apply initial_plateau h a.long a.width a.radius a.small
  · change |δ*x.1| ≤ _
    rw [abs_mul,abs_of_pos a.width,mul_comm]
    exact mul_le_mul_of_nonneg_right hx a.width.le
  · change |δ*x.2| ≤ _
    rw [abs_mul,abs_of_pos a.width,mul_comm]
    exact mul_le_mul_of_nonneg_right hy a.width.le

theorem pack_origin (a : Fit R ε δ) (h : Slice W) : (pack a h).val 0 = 1 := by
  simpa using pack_flat a h (x := 0) (by simp; linarith [a.large]) (by norm_num)

theorem pack_outer (a : Fit R ε δ) (h : Slice W) {x : Point} (hx : x ∈ cell)
    (hex : R * δ ≤ |x.1| ∨ 5/4 * δ ≤ |x.2|) : (pack a h).val x = 0 := by
  exact (periodize_cell one_pi (a.smooth_support h) hx).trans
    (initial_vanish h a.long a.width a.radius a.small hex)

theorem lift_inside (a : Fit R ε δ) (h : Slice W) {x : Point} (hx : ‖x‖ ≤ R/2) :
    lift R δ W (δ • x) = W x := by
  have hi := a.inside (hx.trans (by linarith [a.large]))
  have hx₁ := ((show ‖x.1‖ ≤ ‖x‖ from norm_fst_le x).trans hx)
  rw [Real.norm_eq_abs] at hx₁
  rw [lift,periodize_cell one_pi (a.raw_support h) hi,raw,
    inv_smul_smul₀ a.width.ne',truncate,window_one a.long (by linarith [a.large]),one_mul]

variable {X : Type*} [TopologicalSpace X] {V : X → Field}

theorem local_uniform (h : ∀ i, Slice (V i)) (hc : Continuous V.uncurry) (i : X) :
    TendstoLocallyUniformly V (V i) (𝓝 i) := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro d hd x
  have hc' : Continuous (fun p : X × Point => dist (V i p.2) (V p.1 p.2)) :=
    ((h i).regular.continuous.comp continuous_snd).dist hc
  have hm : {p : X × Point | dist (V i p.2) (V p.1 p.2) < d} ∈ 𝓝 (i,x) :=
    hc'.continuousAt (gt_mem_nhds (by simpa using hd : dist (V i x) (V i x) < d))
  rw [nhds_prod_eq] at hm
  obtain ⟨U,hU,A,hA,he⟩ := Filter.mem_prod_iff.mp hm
  exact ⟨A,hA,Filter.eventually_of_mem hU fun j hj y hy => he (a := (j,y)) ⟨hj,hy⟩⟩

theorem pack_continuous (a : Fit R ε δ) (h : ∀ i, Slice (V i))
    (hc : Continuous V.uncurry) (z : Point) : Continuous fun i => (pack a (h i)).val z := by
  rw [continuous_iff_continuousAt]
  intro i
  have he := (initial_continuous_dependence (h i) h a.long a.width a.radius
    (local_uniform h hc i) 0).tendsto_at (z - lattice (shift z))
  have hp := (continuousMultilinearCurryFin0 ℝ Point ℝ).continuous.continuousAt.tendsto.comp he
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def, LinearIsometryEquiv.apply_symm_apply] at hp
  exact hp

end GsqgSingular.TrialInitial
