/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyBasic
public import GsqgSingular.RecoveryEnergyGap

@[expose] public section

/-!
# The actual width and the elapsed time on each subinterval

The comparison constants are uniform in the number of pieces. All width
estimates here use the real row of frames and the matched amplitudes.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

variable {b c C C' c' α first S M m β : ℝ} {n j i N : ℕ} {Ω : ℕ → Window}
  {z : Trials Ω α b first c C} {y : ℕ → Stage b} {t : ℝ} {τ ℓ : ℕ → ℝ}

def Matched (n : ℕ) (z : Trials Ω α b first c C) (y : ℕ → Stage b) : Prop :=
  ∀ i ≤ n, Schauder.amplitude z i = LayerScale.amplitude α b first (lengths y) i

theorem matched_of_agrees {p : ℕ → Entry (Trials Ω α b first c C) b} (h : agrees n p z) :
    Matched n z (fun i => (p i).y z) := fun i hi => (h i hi).2

theorem factor_bound (hα : 1 < α) (hu : α < 2)
    (hf : 0 < first) (hg : Growth b c' C' n (lengths y)) (ha : Matched n z y)
    (hj : j ≤ n) (ht : t ∈ Icc 0 (T b)) :
    GlobalEnergy.factor α (Schauder.amplitude z j) (width b first (lengths y) j t)
      ≤ 4 * H b j := by
  rw [ha j hj]
  cases j with
  | zero =>
    have hs := hg.rate_terminal α hf (i := 0) (by omega)
    change LayerScale.amplitude α b first (lengths y) 0 * first ^ (-α) = H b 0 at hs
    exact hs.trans_le (le_mul_of_one_le_left (H_pos b 0).le (by norm_num))
  | succ j =>
    have hi : j ≤ n := by omega
    exact (GlobalEnergy.physical_factor hα hu (w_pos b j) (hg.pos hi ht)
      (hg.pos hi (right_mem_Icc.mpr (T_pos _).le)) (H_pos b (j+1)).le
      (hg.ratio j hi t (T b) ht.1 ht.2 le_rfl)).2

theorem width_cost (hb : 40 ≤ b) (hC : C'+2 ≤ b) (hm : 2 ≤ m)
    (hg : Growth b c' C' n (lengths y)) (hi : i ≤ n) (ht : t ∈ Icc 0 (T b)) :
    (width b first (lengths y) (i+1) t)⁻¹ ≤ Real.exp (Q b (i+1)^m) := by
  have hL := one_lt_L (by linarith : 0 < b) i
  have hx : 2 * Real.exp (C'*L b i) ≤ Real.exp ((C'+1)*L b i) := by
    rw [add_mul, one_mul, Real.exp_add, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (L b i)])
      (Real.exp_pos _).le
  exact (GlobalEnergy.width_cost (C := C'+1) hb (by linarith) hm i (hg.pos hi ht)
    ((hg.upper hi ht).trans hx)).2

def Divided (N : ℕ) (S : ℝ) (τ ℓ : ℕ → ℝ) : Prop :=
  τ 0 = 0 ∧ τ (N+1) = S ∧
  (∀ r < N+1, τ (r+1) = ℓ r + τ r) ∧
  ∀ r < N+1, 0 < ℓ r ∧ 0 ≤ τ r ∧ ℓ r + τ r ≤ S

theorem Divided.mem (h : Divided N S τ ℓ) (hi : i < N+1) (ht : t ∈ Icc 0 (ℓ i)) :
    t+τ i ∈ Icc 0 S :=
  GlobalEnergy.shift_mem (h.2.2.2 i hi).2.1 (h.2.2.2 i hi).2.2 ht

theorem Divided.cover (h : Divided N S τ ℓ) (ht : t ∈ Icc 0 S) :
    ∃ r < N+1, ∃ s ∈ Icc 0 (ℓ r), s + τ r = t := by
  have hl : ∀ k ≤ N, t ≤ τ (k+1) → ∃ r < N+1, ∃ s ∈ Icc 0 (ℓ r), s+τ r = t := by
    intro k
    induction k with
    | zero =>
      intro _ hk
      rw [h.2.2.1 0 (by omega),h.1,add_zero] at hk
      exact ⟨0,by omega,t,⟨ht.1,hk⟩,by rw [h.1,add_zero]⟩
    | succ k ih =>
      intro hk hh
      by_cases ha : t ≤ τ (k+1)
      · exact ih (by omega) ha
      rw [h.2.2.1 (k+1) (by omega)] at hh
      exact ⟨k+1,by omega,t - τ (k+1),⟨by linarith,by linarith⟩,sub_add_cancel _ _⟩
  exact hl N le_rfl (ht.2.trans_eq h.2.1.symm)


def stretch (y : ℕ → Stage b) (i : ℕ) (t : ℝ) : ℝ :=
  MovingFrame.chi ((y i).M t) ((y i).F.e t)

theorem delta_continuous (hS : S ≤ T b) (h : Divided N S τ ℓ) {r} (hr : r < N+1) :
    ContinuousOn (fun s => width b first (lengths y) (i+1) (s+τ r)) (Icc 0 (ℓ r)) := by
  have hd : ContinuousOn ((y i).F.δ (w b i)) (Icc 0 (T b)) :=
    fun _ ht => ((y i).F.dδ _ ht).continuousWithinAt
  exact hd.comp (continuousOn_id.add continuousOn_const)
    (fun _ ht => Icc_subset_Icc_right hS (h.mem hr ht))

theorem delta_speed (hS : S ≤ T b) (h : Divided N S τ ℓ) {r} (hr : r < N+1)
    (ht : t ∈ Ioo 0 (ℓ r))
    (hc : |stretch y i (t+τ r)| ≤ M * H b (i+1)) :
    let δ := fun s => width b first (lengths y) (i+1) (s+τ r)
    ∃ v, HasDerivAt δ v t ∧ |v / δ t| ≤ M * H b (i+1) := by
  intro δ
  have hx := h.2.2.2 r hr
  have h₀ : t+τ r ∈ Ioo 0 (T b) :=
    ⟨add_pos_of_pos_of_nonneg ht.1 hx.2.1,
      (add_lt_add_left ht.2 (τ r)).trans_le (hx.2.2.trans hS)⟩
  have h₁ := Ioo_subset_Icc_self h₀
  have hd := ((y i).F.dδ (w b i) h₁).hasDerivAt (Icc_mem_nhds h₀.1 h₀.2)
  have hv := hd.comp t ((hasDerivAt_id' t).add_const (τ r))
  rw [mul_one] at hv
  have hδ : 0 < δ t := (y i).F.δ_pos (w_pos b i) h₁
  refine ⟨-(stretch y i (t+τ r)) * δ t,hv,?_⟩
  rw [mul_div_cancel_right₀ _ hδ.ne', abs_neg]
  exact hc

/-- The square kernel in physical coordinates uses the inverse frame.
Its physical length is d times the current width. -/
def cutLength (α b : ℝ) (i : ℕ) (δ : ℝ) : ℝ :=
  δ * (Real.exp (α / 100 * √(L b i)) ^ (1-(α-1)/20))

theorem cutLength_pos {δ : ℝ} (hδ : 0 < δ) (α b : ℝ) (i : ℕ) :
    0 < cutLength α b i δ :=
  mul_pos hδ (Real.rpow_pos_of_pos (Real.exp_pos _) _)

theorem transpose_radius {e : Point} (he : MovingFrame.dot e e = 1) (x : Point) :
    PV.radius (MovingFrame.transpose e x) = PV.radius x := by
  rw [← frame_radius he (MovingFrame.transpose e x), MovingFrame.rotation_transpose he]

end GsqgSingular.RecoveryEnergy
