/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedEnvelope
public import GsqgSingular.CausalObservedActiveShear

@[expose] public section

/-!
# Curvature estimates away from the lattice

Every fixed layer retains a positive lower width bound. The constants
for these layers need not be summable. In the separated part, two
derivatives of the velocity are bounded using only the amplitude.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace GsqgSingular.Causal.Observed.EndMap

open Scales LayerScale SmoothStability SmoothLimit StripLimit MovingFrame

variable {α b first c C r A D t P : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

def Curvature (P : ℝ) (v : Velocity) : Prop :=
  ∀ x ∉ range lattice, ∃ r > 0, ∃ K > 0, ∀ t ∈ Ico 0 P, ∀ y ∈ closedBall x r,
    ∀ z ∈ closedBall x r, ‖fderiv ℝ (v t) y - fderiv ℝ (v t) z‖ ≤ K * dist y z

def floorWidth (b first C : ℝ) : ℕ → ℝ
  | 0 => first
  | j+1 => w b j / (2 * Real.exp (C * L b j))

theorem floorWidth_pos (hf : 0 < first) (b C : ℝ) (i : ℕ) :
    0 < floorWidth b first C i := by
  cases i with
  | zero => exact hf
  | succ i => exact div_pos (w_pos _ _) (mul_pos zero_lt_two (Real.exp_pos _))

theorem width_ge (hg : Growth b c C n (g n)) (hi : i ≤ n) (ht : t ∈ Icc 0 (T b)) :
    floorWidth b first C i ≤ width b first (g n) i t := by
  cases i with
  | zero => exact le_rfl
  | succ i =>
    have hi' := Nat.le_of_succ_le hi
    exact div_le_div_of_nonneg_left (w_pos _ _).le (hg.pos hi' ht) (hg.upper hi' ht)

theorem fixed_layer (hf : 0 < first) (hg : ∀ n, Growth b c C n (g n))
    (hj : ScaledJets b first g q (Icc 0 (T b)) 4) :
    ∃ B : ℕ → ℝ, ∀ n i, i ≤ n → ∀ t ∈ Icc 0 (T b), ∀ d : Bool,
      ScaledC2 (differential [d] (q n i t)) 1 (B i) := by
  obtain ⟨D,_,hd⟩ := hj
  refine ⟨fun i => (D * Q b i ^ D) / floorWidth b first C i ^ 4,?_⟩
  intro n i hi t ht d m hm w hw x hx
  rw [one_pow,one_mul,le_div_iff₀ (pow_pos (floorWidth_pos hf _ _ _) _),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (floorWidth_pos hf _ _ _).le
    (width_ge (hg n) hi ht) 4) (abs_nonneg _)).trans
      (hd n i hi t ht (d::w) (by rw [List.length_cons]; omega) x hx)

theorem partial_matrix (M : Mat) {K : ℝ} (h : ∀ d : Bool, ‖M (Spatial.dir d)‖ ≤ K) :
    ‖M‖ ≤ 2 * K := by
  have hK := (norm_nonneg _).trans (h false)
  apply M.opNorm_le_bound (by positivity)
  intro p
  have he : M p = p.1 • M (1,0) + p.2 • M (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul (norm_fst_le p) (h false)
    (norm_nonneg _) (norm_nonneg _)) (mul_le_mul (norm_snd_le p) (h true)
      (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem fixed_curvature (ha : 1 < α) (hu : α < 2) {f : Field} {B : ℝ}
    (hf : SmoothPeriodic f) (hb : ∀ d : Bool, ScaledC2 (differential [d] f) 1 B) (x y : Point) :
    ‖fderiv ℝ (Synthesis.velocity α f) x - fderiv ℝ (Synthesis.velocity α f) y‖ ≤
      (4 * pvConstant α * B) * dist x y := by
  refine le_trans (partial_matrix _ (K := 2 * (pvConstant α * B) * dist x y) ?_) (le_of_eq (by ring))
  intro d
  have h := (hb d).velocity_holder (differential_smooth [d] hf)
    zero_lt_one ha hu zero_le_one le_rfl x y
  rw [← velocity_differential hf hu.le,Real.one_rpow,Real.one_rpow,mul_one,div_one,Real.rpow_one,
    dist_eq_norm] at h
  exact h

theorem far_curvature (ha : 1 < α) (hu : α < 2) :
    ∃ J > 0, ∀ {r A a : ℝ} {f : Field} {x : Point}, 0 < r → SmoothPeriodic f →
      (∀ y, |a| * ‖f y‖ ≤ A) → (∀ y ∈ closedBall x (2*r), f y = 0) →
      ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
      ‖a • fderiv ℝ (Synthesis.velocity α f) y - a • fderiv ℝ (Synthesis.velocity α f) z‖ ≤
        (J * (A / r^α) / r) * dist y z := by
  obtain ⟨J,hJ,h⟩ := PV.Convolution.plateau_scaled ha hu 2
  refine ⟨J,hJ,?_⟩
  intro r A a f x hr hf hb he y hy z hz
  let g := a • f
  have hg : SmoothPeriodic g := GlobalEnergy.smul_reg hf a
  let V := Synthesis.velocity α g
  have hV : ContDiff ℝ ∞ V := Synthesis.velocity_smooth hu.le hg
  have hV' (w : Point) : fderiv ℝ V w = a • fderiv ℝ (Synthesis.velocity α f) w := by
    rw [show V = a • Synthesis.velocity α f from GlobalEnergy.velocity_smul hu.le hf a,
      fderiv_const_smul ((Synthesis.velocity_smooth hu.le hf).differentiable (by simp) _)]
  rw [← hV' y,← hV' z]
  have hbound (w : Point) : |g w| ≤ (A / r^α) * r^α := by
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr α).ne']
    simpa only [g,Pi.smul_apply,smul_eq_mul,abs_mul,Real.norm_eq_abs] using hb w
  have hlocal (w) (hw : w ∈ closedBall x r) (u : Point) (hu : PV.radius (u-w) ≤ r/4) :
      g u = g w := by
    have he' (p) (hp : p ∈ closedBall x (2*r)) : g p = 0 := by
      rw [show g = a • f from rfl,Pi.smul_apply,he p hp,smul_zero]
    rw [he' _ (closedBall_subset_closedBall (by linarith : r ≤ 2*r) hw)]
    refine he' u ((dist_triangle _ w _).trans ?_)
    rw [dist_eq_norm u w]
    linarith only [((PV.norm_le_radius _).trans hu),mem_closedBall.mp hw,hr]
  have hv (i : Bool) :
      ‖fderiv ℝ (fun w => PV.Convolution.component i (V w)) y -
        fderiv ℝ (fun w => PV.Convolution.component i (V w)) z‖ ≤
        (J * (A / r^α) / r) * dist y z := by
    have hi : ContDiff ℝ ∞ (fun u => PV.Convolution.component i (V u)) := by
      cases i
      · exact hV.fst
      · exact hV.snd
    rw [dist_eq_norm]
    refine (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (hi.fderiv_right (m := ∞) (by simp)).differentiable (by simp) u) ?_ hz hy
    intro u hmem
    have hu := h _ hr g hg _ hbound u (hlocal u hmem) i
    rw [Nat.cast_ofNat,show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,
      ← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at hu
    rw [le_div_iff₀ hr,mul_comm]
    exact hu
  have hd := hV.differentiable (by simp)
  have h₁ := hv false
  have h₂ := hv true
  change ‖fderiv ℝ (fun u => (V u).1) y - fderiv ℝ (fun u => (V u).1) z‖ ≤ _ at h₁
  change ‖fderiv ℝ (fun u => (V u).2) y - fderiv ℝ (fun u => (V u).2) z‖ ≤ _ at h₂
  rw [(hd y).hasFDerivAt.fst.fderiv,(hd z).hasFDerivAt.fst.fderiv] at h₁
  rw [(hd y).hasFDerivAt.snd.fderiv,(hd z).hasFDerivAt.snd.fderiv] at h₂
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h₁) ?_
  intro p
  rw [Prod.norm_def]
  exact max_le ((ContinuousLinearMap.le_opNorm _ p).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) ((ContinuousLinearMap.le_opNorm _ p).trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))

end GsqgSingular.Causal.Observed.EndMap
