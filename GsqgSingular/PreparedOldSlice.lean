/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/ExteriorSmooth.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldMixed
public import GsqgSingular.PreparedOldTransform
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-!
# Fourier moments for a compact strip

The periodization is sampled on a moving grid. The factor h in all
coefficient bounds is the physical mesh, including at the zero mode.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff FourierTransform Topology
namespace GsqgSingular.PreparedOld
open GlobalEnergy

/-- Smooth horizontal slice, extended by zero through the collar. -/
structure Slice (R : ℝ) (g : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ g
  support : Function.support g ⊆ Icc (-(2*R)) (2*R)

variable {R C B d Ξ M : ℝ} {g : ℝ → ℂ} {N q : ℕ}

theorem Slice.supp (h : Slice R g) (n : ℕ) :
    Function.support (iteratedDeriv n g) ⊆ Icc (-(2*R)) (2*R) := by
  intro x hx
  apply closure_minimal h.support isClosed_Icc
  apply support_iteratedFDeriv_subset (𝕜 := ℝ) (f := g) n
  intro hn
  change iteratedFDeriv ℝ n g x = 0 at hn
  exact hx (by rw [iteratedDeriv_eq_iteratedFDeriv, hn]; rfl)

theorem Slice.int (h : Slice R g) (n : ℕ) : Integrable (iteratedDeriv n g) := by
  exact (h.smooth.continuous_iteratedDeriv n (by simp)).integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal (h.supp n) isClosed_Icc))

theorem Slice.integrable (h : Slice R g) : Integrable g := by
  simpa using h.int 0

theorem Slice.derivative (h : Slice R g) : Slice R (deriv g) := by
  exact ⟨(contDiff_infty_iff_deriv.mp h.smooth).2, by simpa using h.supp 1⟩

theorem Slice.iter (h : Slice R g) (n : ℕ) : Slice R (iteratedDeriv n g) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.derivative


theorem Slice.compact (hs : Slice R g) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs.support

theorem Slice.integral_le (h : Slice R g) (hR : 0 < R) (n : ℕ)
    (hM : ∀ x, ‖iteratedDeriv n g x‖ ≤ M) :
    (∫ x, ‖iteratedDeriv n g x‖) ≤ 4*R*M := by
  have hM₀ := (norm_nonneg _).trans (hM 0)
  let F := (Icc (-(2*R)) (2*R)).indicator (fun _ => M)
  have hF : Integrable F :=
    (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  have hd : ∀ x, ‖iteratedDeriv n g x‖ ≤ F x := by
    intro x
    by_cases hx : x ∈ Icc (-(2*R)) (2*R)
    · rw [show F x = M from indicator_of_mem hx _]
      exact hM x
    · have hz : iteratedDeriv n g x = 0 := by
        by_contra hn
        exact hx (h.supp n hn)
      simp [F, hx, hz]

  refine (integral_mono (h.int n).norm hF hd).trans_eq ?_
  unfold F
  rw [integral_indicator_const _ measurableSet_Icc, volume_real_Icc_of_le
    (neg_le_self (by positivity)), smul_eq_mul]
  ring

theorem Slice.moment_le (h : Slice R g) (hR : 0 < R) {δ : ℝ} (hδ : 0 ≤ δ)
    (n : ℕ) (j : ℤ) (hM : ∀ x, ‖iteratedDeriv n g x‖ ≤ M) :
    |δ*j|^n * ‖sample δ g j‖ ≤ δ*(2*R*M) := by
  have hM₀ := (norm_nonneg _).trans (hM 0)
  refine (sample_decay hδ h.smooth h.int n j).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.integral_le hR n hM) (by positivity)).trans ?_
  calc
    _ ≤ δ/(2*1) * (4*R*M) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hδ (by norm_num) (by linarith only [Real.two_le_pi]))
      (by positivity)
    _ = _ := by ring

/-- The length-q Taylor coefficient receives n further horizontal derivatives.
The factorial is for the total order. -/
def Gevrey (C B d : ℝ) (q : ℕ) (g : ℝ → ℂ) : Prop :=
  ∀ n x, ‖iteratedDeriv n g x‖ ≤ C*B*(C/d)^(q+n) * (Nat.factorial (q+n) : ℝ)^2

def ratio (C d : ℝ) (N : ℕ) := (4*C*(N:ℝ)^2)/d

theorem ratio_nonneg (hC : 0 ≤ C) (hd : 0 < d) (N : ℕ) : 0 ≤ ratio C d N := by
  unfold ratio
  positivity

theorem Gevrey.bound (hg : Gevrey C B d q g) (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d)
    {n : ℕ} (hqn : q+n ≤ 2*N) (x : ℝ) :
    ‖iteratedDeriv n g x‖ ≤ C*B*(ratio C d N)^(q+n) := by
  have hfac : (Nat.factorial (q+n) : ℝ) ≤ (2*(N:ℝ))^(q+n) := by
    exact_mod_cast (Nat.factorial_le_pow (q+n)).trans (Nat.pow_le_pow_left hqn _)
  refine (hg n x).trans ?_
  calc
    _ ≤ C*B*(C/d)^(q+n) * ((2*(N:ℝ))^(q+n))^2 := by gcongr
    _ = C*B*(C/d * (2*(N:ℝ))^2)^(q+n) := by rw [mul_pow _ ((2*(N:ℝ))^2),pow_right_comm]; ring
    _ = _ := by rw [show C/d * (2*(N:ℝ))^2 = ratio C d N by unfold ratio; ring]


theorem Gevrey.moment_le (hg : Gevrey C B d q g) (hs : Slice R g)
    (hR : 0 < R) (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d)
    {n : ℕ} (hqn : q+n ≤ 2*N) {δ : ℝ} (hδ : 0 ≤ δ) (j : ℤ) :
    |δ*j|^n * ‖sample δ g j‖ ≤ δ*(2*R*C*B)*(ratio C d N)^(q+n) :=
  (hs.moment_le hR hδ n j (hg.bound hC hB hd hqn)).trans_eq (by ring)

abbrev Jets := ℕ → ℝ → ℂ

/-- All horizontal slices needed at a single time. -/
structure Data (C B d R : ℝ) (N : ℕ) (G : Jets) : Prop where
  pos : 0 < R
  C_nonneg : 0 ≤ C
  B_nonneg : 0 ≤ B
  d_pos : 0 < d
  size : 3 ≤ N
  slice : ∀ q ≤ N, Slice R (G q)
  gevrey : ∀ q ≤ N, Gevrey C B d q (G q)

/-- The small-scale restrictions of the Fourier projection. -/
structure Scales (C d Ξ : ℝ) (N : ℕ) : Prop where
  pos : 0 < Ξ
  le : 2 * Ξ ≤ 1
  small : ratio C d N ≤ Real.exp (-2)*Ξ

theorem Scales.ratio_le (h : Scales C d Ξ N) : ratio C d N ≤ 1 :=
  h.small.trans ((mul_le_of_le_one_right (Real.exp_pos _).le (by linarith [h.le])).trans
    (Real.exp_le_one_iff.mpr (by norm_num)))


variable {φ : Field}

theorem Potential.slice (h : Potential C B d R φ) (q : ℕ) : Slice R (evalJets φ q) := by
  constructor
  · have he : evalJets φ q = (fun x => Complex.ofReal (mixed 0 q φ (x,0))) :=
      funext fun x => by simpa using jet_mixed h.smooth 0 q x
    rw [he]
    exact Complex.ofRealCLM.contDiff.comp
      ((smooth_mixed h.smooth 0 q).comp (contDiff_id.prodMk contDiff_const))
  · intro x hx
    by_contra hn
    have hx' : 2*R ≤ |x| := (not_le.mp (fun h => hn (abs_le.mp h))).le
    have he : (fun y => φ (x,y)) =ᶠ[𝓝 (0:ℝ)] (fun _ => (0:ℝ)) := by
      filter_upwards [Icc_mem_nhds (show (-2:ℝ) < 0 by norm_num) (show (0:ℝ) < 2 by norm_num)]
        with y hy
      exact h.support x y hx' (abs_le.mpr hy)
    apply hx
    change Complex.ofReal (iteratedDeriv q (fun y => φ (x,y)) (0:ℝ)) = 0
    simp [he.iteratedDeriv_eq]

theorem Potential.data (h : Potential C B d R φ) (hR : 0 < R) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hd : 0 < d) (hN : 3 ≤ N) : Data C B d R N (evalJets φ) := by
  refine ⟨hR,hC,hB,hd,hN,fun q _ => h.slice q,?_⟩
  intro q _ n x
  rw [jet_mixed h.smooth,Complex.norm_real,Real.norm_eq_abs,Nat.add_comm q n]
  exact h.bound n q x 0 (by simp)

end GsqgSingular.PreparedOld
