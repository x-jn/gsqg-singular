/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergySeparation

@[expose] public section

/-!
# Periodic rectangles for the plateau and younger support

All rectangles are lifted to the covering plane. Distances to the complement
are computed by lifting both points with the same lattice translation.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

open MovingFrame

variable {e : Point} {δ R η α b first : ℝ} {f : Field}

/-- Inverse of the physical axes when the axis has unit norm. -/
def coord (e : Point) (δ : ℝ) : Point →L[ℝ] Point :=
  δ⁻¹ • transpose e

theorem axes_coord (he : dot e e = 1) (hδ : 0 < δ) (x : Point) :
    TrialGap.axes e δ (coord e δ x) = x := by
  rw [TrialGap.axes_apply]
  change δ • rotation e (δ⁻¹ • transpose e x) = _
  rw [map_smul,rotation_transpose he,smul_inv_smul₀ hδ.ne']

theorem coord_axes (he : dot e e = 1) (hδ : 0 < δ) (x : Point) :
    coord e δ (TrialGap.axes e δ x) = x := by
  rw [TrialGap.axes_apply]
  change δ⁻¹ • transpose e (δ • rotation e x) = _
  rw [map_smul,transpose_rotation he,inv_smul_smul₀ hδ.ne']

theorem coord_distance (he : dot e e = 1) (hδ : 0 < δ) {x : Point}
    (hx : PV.radius x < δ * η) :
    |(coord e δ x).1| < η ∧ |(coord e δ x).2| < η := by
  have h : PV.radius (coord e δ x) < η := by
    change PV.radius (δ⁻¹ • transpose e x) < _
    rw [PV.Convolution.radius_smul,abs_of_pos (inv_pos.mpr hδ),transpose_radius he,
      inv_mul_lt_iff₀ hδ]
    exact hx
  have hn := (PV.norm_le_radius _).trans_lt h
  rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hn
  exact hn

def patch (e : Point) (δ R : ℝ) : Set Point :=
  {x | ∃ k : Mode, |(coord e δ (x-lattice k)).1| < R ∧
    |(coord e δ (x-lattice k)).2| < 1/2}

theorem patch_open (e : Point) (δ R : ℝ) : IsOpen (patch e δ R) := by
  unfold patch
  rw [ofPred_exists]
  apply isOpen_iUnion
  intro k
  have hc : Continuous (fun x => coord e δ (x - lattice k)) :=
    (coord e δ).continuous.comp (continuous_id.sub continuous_const)
  exact (isOpen_lt hc.fst.abs continuous_const).inter (isOpen_lt hc.snd.abs continuous_const)

theorem patch_constant (he : dot e e = 1) (hδ : 0 < δ) (hp : Periodic f)
    (hf : ∀ z : Point, |z.1| < R → |z.2| < 1/2 → f (TrialGap.axes e δ z) = 1) :
    EqOn f (fun _ => 1) (patch e δ R) := by
  rintro x ⟨k,hk,hk'⟩
  have h := hf _ hk hk'
  rw [axes_coord he hδ] at h
  exact (congrArg f (sub_add_cancel x (lattice k))).symm.trans ((hp _ k).trans h)

/-- The hypothesis for the supported scalar needs to hold only in the
fundamental cell. No injectivity of the rotated rectangle is required. -/
theorem patch_distance (he : dot e e = 1) (hδ : 0 < δ) (hp : Periodic f)
    (hf : ∀ z ∈ cell, f z ≠ 0 → |(coord e δ z).1| ≤ R-η ∧
      |(coord e δ z).2| ≤ 1/2-η)
    {x : Point} (hx : x ∉ patch e δ R) :
    ∀ y ∈ tsupport f, δ * η ≤ PV.radius (y-x) := by
  have hc : IsClosed {y | δ * η ≤ PV.radius (y-x)} :=
    isClosed_le continuous_const (PV.radius_continuous.comp (continuous_id.sub continuous_const))
  have hm : Function.support f ⊆ {y | δ * η ≤ PV.radius (y-x)} := by
    rintro y hy
    change δ * η ≤ PV.radius (y-x)
    by_contra! h
    obtain ⟨z,hz,k,rfl⟩ := Quotient.exists_cell y
    have hn : f z ≠ 0 := by
      rw [← hp z k]
      exact hy
    obtain ⟨ha,hb⟩ := hf z hz hn
    rw [← PV.radius_neg, neg_sub] at h
    obtain ⟨hc₁,hc₂⟩ := coord_distance he hδ h
    apply hx
    refine ⟨k,?_⟩
    rw [show x-lattice k = (x-(z+lattice k))+z by abel, map_add, Prod.fst_add, Prod.snd_add]
    exact ⟨(abs_add_le _ _).trans_lt (by linarith only [ha,hc₁]),
      (abs_add_le _ _).trans_lt (by linarith only [hb,hc₂])⟩
  exact fun _ h => closure_minimal hm hc h

theorem eventual_horizontal_margin (hα : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ i, Q b (i+1) + 1/4 ≤ GlobalEnergy.testRadius α b i := by
  let ε := α / 100 * (1-(α-1)/20) / 2
  have hε : 0 < ε := div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  filter_upwards [uniform_log_cost (p := 1/2) (q := 0) (by norm_num) (by norm_num) hε
    (Real.log 2) 0 (25/16) 0] with b hb
  intro i
  have h₁ : Q b (i+1) + 1/4 ≤ 2 * Q b (i+1) := by linarith only [one_le_Q b (i+1)]
  refine h₁.trans ?_
  unfold GlobalEnergy.testRadius
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_half]
  rw [← Real.log_le_log_iff (mul_pos (by norm_num) (Q_pos _ _)) (Real.exp_pos _),
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Q_pos _ _).ne',log_Q,log_L_succ,
    Real.log_exp,Real.sqrt_eq_rpow]
  have h := hb i
  unfold ε at h
  linarith only [h]

theorem vertical_margin (hb : 40 ≤ b) (j : ℕ) : (L b j ^ 30)⁻¹ ≤ 1/4 := by
  have hL : 4 ≤ L b j := by
    have h := (L_strictMono (by linarith : 0 < b)).monotone (Nat.zero_le j)
    rw [L_zero] at h
    linarith [Real.add_one_le_exp b]
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (hL.trans (le_self_pow₀ (by linarith) (by decide)))

def horizontal (α b first : ℝ) : ℕ → ℝ
  | 0 => (Real.pi+1)/first
  | i+1 => GlobalEnergy.testRadius α b i

def region (α first : ℝ) (y : ℕ → Stage b) (s : ℝ) (j : ℕ) : Set Point :=
  patch (TrialUpdate.axis y j s) (span y first s j) (horizontal α b first j)

theorem first_inner (hf : 0 < first) (hf' : first ≤ 1)
    {x : Point} (hx : x ∈ cell) (h : |x.2| ≤ first/8) :
    |(coord (1,0) first x).1| ≤ horizontal α b first 0 - 1/4 ∧
      |(coord (1,0) first x).2| ≤ 1/2 - 1/4 := by
  have he : coord (1,0) first x = first⁻¹ • x := by
    change first⁻¹ • transpose (1,0) x = _
    simp [transpose_apply,dot,J_apply]
  have h₁ : |x.1| ≤ Real.pi := abs_le.mpr ⟨hx.1.1,hx.2.1⟩
  rw [he,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,
    abs_of_pos (inv_pos.mpr hf),horizontal,inv_mul_le_iff₀ hf,inv_mul_le_iff₀ hf,
    mul_sub,mul_div_cancel₀ _ hf.ne']
  constructor <;> linarith

end GsqgSingular.RecoveryEnergy
