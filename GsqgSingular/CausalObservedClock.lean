/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedMotion

@[expose] public section

/-!
# Matrix bounds for any clocked trial with a physical comparison prefix

Only the labels which carry a nonzero centered summand are used. The
only properties of the clock entering the estimate are its unit spatial
Jacobian and the fact that it can only slow the physical velocity.
-/

noncomputable section

open Set
namespace GsqgSingular.Causal.Observed
open Schauder FiniteHistory SmoothStability PV
variable {α T S D N : ℝ} {W : ℕ → Window} {lo hi : ℕ → ℝ} {t : ℝ}

section Velocity

variable (hα : 1 < α) (hu : α ≤ 2) (B : ℝ) (hT : 0 < T) (n : ℕ)

theorem total (x : Trials W lo hi) (ht : t ∈ Icc 0 T) :
    Clock.physicalVelocity hα hu B (datum n x) t = speed hα hu B hT n x n t := by
  obtain ⟨_, hc, hp, hl⟩ := StripLimit.velocity_sum_law hu (Finset.range (n+1))
    (amplitude x) (fun k => strip hα hu B hT n x k t)
    (fun k _ => strip_regular hα hu B hT n x k ht)
  rw [← funext (superposition hα hu B hT n x ht)] at hl
  exact FourierUnique.velocity_unique
    (Synthesis.velocity_smooth hu (Clock.state hα hu B (datum n x) t).regular).continuous hc
    (Synthesis.velocity_periodic _ _) hp (Clock.physical_law hα hu B (datum n x) t) hl

def clockWind (x : Trials W lo hi) : Velocity :=
  TorusFlow.lift hT (Clock.advectionHistory hα hu B T (datum n x))

theorem clockRegular (x : Trials W lo hi) : TorusFlow.Regular T (clockWind hα hu B hT n x) :=
  TorusFlow.lift_regular hT _

theorem clockWind_le (x : Trials W lo hi) (ht : t ∈ Icc 0 T) (z : Point) :
    ‖clockWind hα hu B hT n x t z‖ ≤ ‖speed hα hu B hT n x n t z‖ := by
  have hf := Clock.one_le_factor B (Clock.transported hα hu B (datum n x) t)
  rw [clockWind, Clock.lifted_eq hα hu B hT _ ht, total hα hu B hT n x ht, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hf))]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hf)

end Velocity

/-- A quantitative form of equation `gc:observedtime`. Here N bounds
the sum of the instantaneous rates and D controls the radial speed on the
active parts of the profiles. Neither constant depends on time. -/
theorem matrix_lipschitz (hα : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {W : ℕ → Window} {lo hi : ℕ → ℝ} {T S D N : ℝ} (B : ℝ)
      (hT : 0 < T) (n : ℕ) (x : Trials W lo hi) (i : ℕ) (δ : ℕ → ℝ → ℝ),
      S ≤ T → 0 ≤ D →
      (∀ k ≤ i, ∀ r ∈ Icc 0 S, 0 < δ k r) →
      (∀ k ≤ i, ∀ r ∈ Icc 0 S, ∀ z, radius z ≤ δ k r/2 → strip hα hu.le B hT n x k r z = 1) →
      (∀ r ∈ Icc 0 S, (∑ k ∈ Finset.range (i+1), |amplitude x k| * (δ k r)^(-α)) ≤ N) →
      (∀ k ≤ i, ∀ r ∈ Icc 0 S, ∀ z, strip hα hu.le B hT n x k r z ≠ 1 →
        ‖speed hα hu.le B hT n x n r z‖ ≤ D * radius z) →
      ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
        ‖matrix hα hu.le B hT n x i t - matrix hα hu.le B hT n x i s‖ ≤
          C * D * N * |t-s| := by
  obtain ⟨C, hC, hchange⟩ := gradient_transport hα hu
  refine ⟨C, hC, ?_⟩
  intro W lo hi T S D N B hT n x i δ hST hD hδ hz hN hv
  have hsub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hST
  refine extend_short (D := D) ?_
  intro s hs t ht hst hsmall
  have hs' := hsub hs
  have ht' := hsub ht
  rw [matrix_sum hα hu.le B hT n x i ht', matrix_sum hα hu.le B hT n x i hs',
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  let K := C * D * (t-s)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC.le hD) (sub_nonneg.mpr hst)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hN s hs) hK).trans_eq (by unfold K; ring))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hvel (r) (hr : r ∈ Icc s t) (z) (hne : strip hα hu.le B hT n x k r z ≠ 1) :
      ‖clockWind hα hu.le B hT n x r z‖ ≤ D * radius z := by
    have hr' : r ∈ Icc 0 S := ⟨hs.1.trans hr.1,hr.2.trans ht.2⟩
    exact (clockWind_le hα hu.le B hT n x (hsub hr') z).trans (hv k hk' r hr' z hne)
  have hm := hchange (clockRegular hα hu.le B hT n x) (profile x k).val hs' ht'
    hst hD hsmall (Clock.clockFlow_jacobian hα hu.le B hT (datum n x) _ _)
    (δ k s) (δ k t) (hδ k hk' s hs) (hδ k hk' t ht)
    (strip_regular hα hu.le B hT n x k hs') (strip_regular hα hu.le B hT n x k ht')
    (strip_value hα hu.le B hT n x k hs') (strip_value hα hu.le B hT n x k ht')
    (hz k hk' s hs) (hz k hk' t ht) hvel
  have hnorm (a : ℝ) (V U : Point →L[ℝ] Point) : ‖a • V - a • U‖ = |a| * ‖V - U‖ := by
    rw [← _root_.smul_sub a V U, norm_smul, Real.norm_eq_abs]
  refine le_trans (hnorm (amplitude x k) _ _).le ?_
  exact (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans_eq (by unfold K; ring)

end GsqgSingular.Causal.Observed
