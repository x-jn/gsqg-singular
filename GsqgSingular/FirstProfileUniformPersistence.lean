/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileSmoothTime

@[expose] public section

/-!
# Uniform persistence in a family of transported fields

At fixed strip scales the constants in each Fourier decay estimate
depend only on a common fifth derivative bound, an initial jet bound
and spatial jet bounds on the exterior stream. The bound for the
time derivative may depend on the individual field. It is used only
to differentiate a series at fixed cap.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter Synthesis
open scoped ContDiff

variable {α T B : ℝ} {θ Φ : Path} {A E : ℕ → ℝ}

def jetCost (A : ℕ → ℝ) (j : ℕ) :=
  ∑' k, major j (∑ i ∈ Finset.range (j+4), |A i|) k

theorem moment_control {f : Field} (h : SmoothPeriodic f)
    (hb : ∀ i : ℕ, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ A i) (j : ℕ) :
    Cap.moment (fourier f) j ≤ jetCost A j := by
  refine Summable.tsum_le_tsum ?_ (moments h j) (summable_major j _)
  apply moment_major (n := j) (h.1.of_le (by simp)) h.2
  intro i hi z
  exact ((hb i z).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |A i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega)))

theorem initial_control {f : Field} (h : SmoothPeriodic f)
    (hb : ∀ i : ℕ, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ A i) (m : ℕ) :
    hsEnergy m (fourier f) ≤ jetCost A (2*m) * jetCost A 0 := by
  have hs := moments h (2*m)
  have hh (k) : ‖fourier f k‖ ≤ jetCost A 0 := by
    have hv := (moments h 0).le_tsum k (fun i _ =>
      mul_nonneg (pow_nonneg (Decay.weight_pos i).le _) (norm_nonneg _))
    simpa only [pow_zero,one_mul] using hv.trans (moment_control h hb 0)
  have hn : 0 ≤ jetCost A 0 := (norm_nonneg _).trans (hh 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (moment_control h hb (2*m)) hn)
  unfold Cap.moment
  rw [← tsum_mul_right]
  refine Summable.tsum_le_tsum ?_ (Galerkin.Rate.summable_hs m (moments h)) (hs.mul_right _)
  intro k
  rw [sq,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Galerkin.Rate.weight_le m k) (norm_nonneg _))
    (hh k) (norm_nonneg _) (mul_nonneg (pow_nonneg (Decay.weight_pos k).le _) (norm_nonneg _))

def gronwallCost (B : ℝ) (E : ℕ → ℝ) (m : ℕ) :=
  |∑' k, major 2 B k| + 2 * |jetCost E (2*m+2)|

def rapidCost (T B : ℝ) (A E : ℕ → ℝ) (m : ℕ) :=
  Real.sqrt (3^m * ((jetCost A (2*m) * jetCost A 0) *
    Real.exp (T * (4^m * gronwallCost B E m))))

set_option maxHeartbeats 1200000 in
theorem uniform_persistence (ha : 1 < α) (hu : α ≤ 2) (hT : 0 < T)
    (hc : COne T θ) (hg : ∀ t ∈ Icc 0 T, SmoothPeriodic (θ t))
    (hb : ∀ t ∈ Icc 0 T, ∀ i ≤ 5, ∀ z, ‖iteratedFDeriv ℝ i (θ t) z‖ ≤ B)
    (hi : ∀ i : ℕ, ∀ z, ‖iteratedFDeriv ℝ i (θ 0) z‖ ≤ A i)
    (hΦ : ∀ t ∈ Icc 0 T, SmoothPeriodic (Φ t))
    (hE : ∀ t ∈ Icc 0 T, ∀ i : ℕ, ∀ z, ‖iteratedFDeriv ℝ i (Φ t) z‖ ≤ E i)
    (hd : ∀ t ∈ Icc 0 T, Transport α T θ Φ t) (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T)
    (k : Mode) : Decay.weight k ^ m * ‖fourier (θ t) k‖ ≤ rapidCost T B A E m := by
  let a := fun r => fourier (θ r)
  let b := fun r => fourier (Φ r)
  have h₀ := hg 0 ⟨le_rfl,hT.le⟩
  have hm (r) (hr : r ∈ Icc 0 T) : Cap.Moment (a r) 2 := moments (hg r hr) 2
  have hh (r) (hr : r ∈ Icc 0 T) :=
    coeff_eq hu hT hr hc ((hg r hr).1.of_le (by simp)) (hg r hr).2 (hm r hr)
      ((potential_regular hu (hg r hr)).1.of_le (by simp)) (hΦ r hr) (hd r hr)
  have h₅ (r) (hr : r ∈ Icc 0 T) : ContDiff ℝ (5:ℕ) (θ r) := (hg r hr).1.of_le (by simp)
  have hK (r) (hr : r ∈ Icc 0 T) :
      Cap.moment (a r) 2 + 2 * Cap.moment (b r) (2*m+2) ≤ gronwallCost B E m := by
    have hA := Summable.tsum_le_tsum
      (moment_major (n := 2) (h₅ r hr) (hg r hr).2 (hb r hr))
      (hm r hr) (summable_major 2 B)
    have hD := moment_control (hΦ r hr) (hE r hr) (2*m+2)
    exact add_le_add (hA.trans (le_abs_self _))
      (mul_le_mul_of_nonneg_left (hD.trans (le_abs_self _)) (by norm_num))
  obtain ⟨C,hC⟩ := hc.coeff_bound hT
  unfold rapidCost
  apply Cap.recover m (hm t ht)
  intro n
  refine (Cap.bound (a := a) (b := b) (C := C) ha hu m (moments h₀) hm
    (fun r hr => moments (hΦ r hr) _) (fun _ _ => fourier_symmetric _)
    (fun r hr j => (hc.coeff_deriv hT j hr).congr_deriv (hh r hr j))
    (summable_major 2 B)
    (fun r hr => norm_major (n := 2) (h₅ r hr) (hg r hr).2 (hb r hr))
    (fun r hr j => (congrArg (fun z : ℂ => ‖z‖) (hh r hr j)).symm.trans_le (hC r hr j))
    (show 0 ≤ gronwallCost B E m by unfold gronwallCost; positivity) hK n ht).trans ?_
  exact mul_le_mul_of_nonneg_right (initial_control h₀ hi m) (Real.exp_pos _).le

end GsqgSingular.FirstProfile
