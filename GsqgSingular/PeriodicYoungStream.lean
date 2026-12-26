/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungKernel
public import GsqgSingular.PeriodicYoungIntegral
public import GsqgSingular.GraphLevelSolution

@[expose] public section

/-!
# The physical cutoff stream, its sign and its scaled form

The exterior potential is formed in source coordinates with area
convolution. At the bands, the bounded, smooth replacement has the same
differential. The factor δ² gives exactly δ in front of the velocity.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
namespace GsqgSingular.PeriodicYoung

variable {α δ T A : ℝ} {f : Field} {z : Point} {a : Path}

def raw (α : ℝ) (f : Field) (x : Point) :=
  ∫ q in cell, f q * Riesz.periodicGreen α (x-q)

def potential (α δ : ℝ) (f : Field) (z : Point) :=
  (δ^2)⁻¹ * raw α f (δ • z)

def stream (α δ : ℝ) (f : Field) := integrate (kernel α δ) f

theorem stream_smooth (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f cell) : ContDiff ℝ ∞ (stream α δ f) :=
  integrate_smooth (kernel_smooth ha hb hδ hd) (kernel_periodic ha hb δ) hi

theorem stream_periodic (ha : 1 < α) (hb : α < 2) (δ : ℝ) (f : Field) :
    Periodic (stream α δ f) := integrate_periodic (kernel_periodic ha hb δ) f

theorem stream_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (i : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ {f : Field}, IntegrableOn f cell → ∀ z,
      ‖iteratedFDeriv ℝ i (stream α δ f) z‖ ≤ B * ∫ q in cell, ‖f q‖ :=
  integrate_bound (kernel_smooth ha hb hδ hd) (kernel_periodic ha hb δ) i

theorem stream_uniform (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : ∀ t ∈ Icc 0 T, IntegrableOn (a t) cell)
    (hA : ∀ t ∈ Icc 0 T, (∫ q in cell, ‖a t q‖) ≤ A) :
    (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (stream α δ (a t))) ∧
    (∀ t ∈ Icc 0 T, Periodic (stream α δ (a t))) ∧
    (∀ i : ℕ, ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ z,
        ‖iteratedFDeriv ℝ i (stream α δ (a t)) z‖ ≤ B) := by
  refine ⟨fun t ht => stream_smooth ha hb hδ hd (hi t ht),
    fun _ _ => stream_periodic ha hb δ _,fun i => ?_⟩
  obtain ⟨B,hB,h⟩ := stream_bound ha hb hδ hd i
  exact ⟨B*A,fun t ht z => (h (hi t ht) z).trans (mul_le_mul_of_nonneg_left (hA t ht) hB.le)⟩

theorem stream_eq (hδ : 0 < δ) (hs : ∀ q ∈ cell, f q ≠ 0 → |q.2| ≤ δ/8) (x : Point) :
    stream α δ f x = window δ x.2 * raw α f x := by
  rw [stream,integrate,raw,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun q hq => ?_
  by_cases hf : f q = 0
  · simp [hf]
  rw [kernel,shield_one hδ (hs q hq hf),smul_eq_mul]
  ring

theorem stream_eq_near (hδ : 0 < δ) (hd : δ ≤ 1)
    (hs : ∀ q ∈ cell, f q ≠ 0 → |q.2| ≤ δ/8) (hz : 3/4 ≤ |z.2|) (hz' : |z.2| ≤ 5/4) :
    stream α δ f =ᶠ[𝓝 (δ • z)] raw α f := by
  have h : 18*δ/25 < |(δ • z).2| ∧ |(δ • z).2| < 32*δ/25 := by
    rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos hδ]
    constructor <;> linarith [mul_le_mul_of_nonneg_left hz hδ.le,
      mul_le_mul_of_nonneg_left hz' hδ.le]
  have hc : ContinuousAt (fun x : Point => |x.2|) (δ • z) := by fun_prop
  filter_upwards [hc.eventually (Ioo_mem_nhds h.1 h.2)] with x hx
  rw [stream_eq hδ hs,window_one hδ hd hx.1.le hx.2.le,one_mul]

theorem raw_eq (hδ : 0 < δ) (α : ℝ) (f : Field) :
    raw α f = GraphLevel.physical (δ^2) δ (potential α δ f) := by
  funext x
  rw [GraphLevel.physical,potential,smul_inv_smul₀ hδ.ne',mul_inv_cancel_left₀ (pow_ne_zero 2 hδ.ne')]

theorem raw_smooth (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f cell) (hs : ∀ q ∈ cell, f q ≠ 0 → |q.2| ≤ δ/8)
    (hz : 3/4 ≤ |z.2|) (hz' : |z.2| ≤ 5/4) :
    ContDiffAt ℝ ∞ (raw α f) (δ • z) :=
  (stream_smooth ha hb hδ hd hi).contDiffAt.congr_of_eventuallyEq
    (stream_eq_near hδ hd hs hz hz').symm

theorem potential_smooth (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f cell) (hs : ∀ q ∈ cell, f q ≠ 0 → |q.2| ≤ δ/8)
    (hz : 3/4 ≤ |z.2|) (hz' : |z.2| ≤ 5/4) :
    ContDiffAt ℝ ∞ (potential α δ f) z :=
  contDiffAt_const.mul ((raw_smooth ha hb hδ hd hi hs hz hz').comp z
    (show ContDiffAt ℝ ∞ (fun w : Point => δ • w) z by fun_prop))

theorem potential_differentiable (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f cell) (hs : ∀ q ∈ cell, f q ≠ 0 → |q.2| ≤ δ/8)
    (hz : 3/4 < |z.2|) (hz' : |z.2| < 5/4) :
    DifferentiableAt ℝ (potential α δ f) z :=
  (potential_smooth ha hb hδ hd hi hs hz.le hz'.le).differentiableAt (by simp)

theorem stream_velocity (_ha : 1 < α) (_hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hs : ∀ q ∈ cell, f q ≠ 0 → |q.2| ≤ δ/8) (hz : 3/4 ≤ |z.2|) (hz' : |z.2| ≤ 5/4) :
    GraphLevel.hamiltonian (fderiv ℝ (stream α δ f) (δ • z)) =
      δ • GraphLevel.hamiltonian (fderiv ℝ (potential α δ f) z) := by
  rw [(stream_eq_near (α:=α) hδ hd hs hz hz').fderiv_eq,raw_eq hδ]
  ext <;> simp only [GraphLevel.hamiltonian,GraphLevel.physical_differential,
    inv_smul_smul₀ hδ.ne',Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp

theorem stream_velocity_zero (hδ : 0 < δ) (hd : δ ≤ 1)
    (hs : ∀ q ∈ cell, f q ≠ 0 → |q.2| ≤ δ/8) (hz : |z.2| ≤ π)
    (hz' : |z.2| < 7*δ/10 ∨ 13*δ/10 < |z.2|) :
    GraphLevel.hamiltonian (fderiv ℝ (stream α δ f) z) = 0 := by
  have he : stream α δ f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuousAt_snd.eventually (window_zero_nhds hδ hd hz hz')] with x hx
    rw [stream_eq hδ hs,show window δ x.2 = 0 from hx,zero_mul]
  rw [he.fderiv_eq]
  simp [GraphLevel.hamiltonian]

end GsqgSingular.PeriodicYoung
