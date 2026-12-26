/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowScaledJets
public import GsqgSingular.OldFlowStopping

@[expose] public section

/-!
# High labels cannot saturate the derivative test

On all matched windows at once, normalized errors from any fixed finite
list of derivative orders tend to zero. No bound on the number of labels
and no smallness assumption on the motion of the clock is used.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter SmoothStability Scales FrameChain FiniteHistory RecoveryEnergy
open TrialUpdate (Domain)
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {α b first c C τ β m B S V D ε : ℝ} {K : ℕ → ℝ} {N n i : ℕ}
    {ha : 1 < α} {hu : α < 2} {x : Domain α b first c C K} {y : ℕ → Stage b}
    {W : ℕ → Path}

theorem Quiet.jet (h : Quiet b τ V S N n y) (hV : 0 < V) (hs : S ≤ T b)
    (hi : i ≤ n) {t : ℝ} (ht : t ∈ Icc 0 S) {v : List Bool} {M : ℝ}
    (hm : referenceWidth b first (i+1) ^ v.length *
      ‖SmoothStability.jet v (sample ha hu B n x (i+1) t)‖ ≤ M) :
    jetScore ha hu B D n x y (i+1) v t ≤
      Real.exp (2*V*T b) ^ v.length * M / (Q b (i+1) ^ D) := by
  have h₀ := (h.1 i hi t ht).2.1.1
  have hp : 0 < (y i).F.g t := (Real.exp_pos _).trans_le h₀
  have hinv : ((y i).F.g t)⁻¹ ≤ Real.exp (2*V*T b) := by
    refine ((inv_le_inv₀ hp (Real.exp_pos _)).mpr h₀).trans ?_
    rw [← Real.exp_neg,neg_neg,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (ht.2.trans hs) (by positivity)
  have hδ : 0 < span y first t (i+1) := div_pos (w_pos _ _) hp
  have hwidth : span y first t (i+1) ≤ Real.exp (2*V*T b)*referenceWidth b first (i+1) := by
    change w b i / (y i).F.g t ≤ Real.exp (2*V*T b)*w b i
    rw [div_eq_mul_inv,mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left hinv (w_pos _ _).le
  rw [jetScore,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hδ _)]
  apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos (Q_pos _ _) _).le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hwidth v.length)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (pow_nonneg (Real.exp_pos _).le _)

theorem Survives.jet_decay (h : Survives α b first c C K)
    (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first) (hf' : first ≤ 1)
    (hc : 0 < c) (hV : 0 < V) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ v : List Bool, v.length ≤ k →
      ∀ {B S D τ : ℝ} {N n : ℕ} {x : Domain α b first c C K} {y : ℕ → Stage b},
        i ≤ n → 1 ≤ D → S ≤ T b → Quiet b τ V S N n y →
        ∀ t ∈ Icc 0 S, jetScore ha hu B D n x y (i+1) v t < ε := by
  let P (i : ℕ) (v : List Bool) := ∀ {B S D τ : ℝ} {N n : ℕ}
      {x : Domain α b first c C K} {y : ℕ → Stage b},
      i ≤ n → 1 ≤ D → S ≤ T b → Quiet b τ V S N n y →
      ∀ t ∈ Icc 0 S, jetScore ha hu B D n x y (i+1) v t < ε
  have hall : ∀ᶠ i : ℕ in atTop, ∀ v ∈ GlobalEnergy.words k, P i v := by
    apply (eventually_all_finset _).mpr
    intro v _
    obtain ⟨M,_,hm⟩ := h.initial_jets ha hu hb hf hf' hc v
    let A := Real.exp (2*V*T b)^v.length*M
    obtain ⟨j,hj⟩ := eventually_atTop.1 ((tendsto_Q hb).eventually (eventually_gt_atTop (A/ε)))
    filter_upwards [eventually_ge_atTop j] with i hi
    intro B S D τ N n x y hin hD hs hq t ht
    have hQ : Q b (i+1) ≤ Q b (i+1) ^ D := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (one_le_Q b (i+1)) hD
    have hbound : A/ε < Q b (i+1)^D := (hj (i+1) (Nat.le_succ_of_le hi)).trans_le hQ
    refine (hq.jet (D:=D) hV hs hin ht (hm B n x (i+1) t (Icc_subset_Icc_right hs ht))).trans_lt ?_
    exact (div_lt_iff₀ (Real.rpow_pos_of_pos (Q_pos _ _) _)).mpr
      ((div_lt_iff₀' hε).mp hbound)
  exact hall.mono (fun i hi v hv => hi v (GlobalEnergy.mem_words.mpr hv))

/-- Above a fixed index, only the comparison in the box or the upper
plateau can stop the construction. -/
def GeometricStop (ha : 1 < α) (hu : α < 2) (B S m : ℝ) (n : ℕ)
    (x : Domain α b first c C K) (y : ℕ → Stage b) (W : ℕ → Path) (i : ℕ) : Prop :=
  boxScore ha hu B m n x y W i S = 1 ∨
  ∃ z : Point, |z.1| < 2*GlobalEnergy.testRadius α b i ∧ |z.2| < 11/20 ∧
    strip ha hu.le B (T_pos b) n x (i+1) S
      (TrialGap.axes (TrialUpdate.axis y (i+1) S) (span y first S (i+1)) z) ≠ 1

theorem Survives.high_contacts (h : Survives α b first c C K)
    (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first) (hf' : first ≤ 1)
    (hc : 0 < c) (hV : 0 < V) :
    ∀ᶠ i : ℕ in atTop, ∀ {B S τ β m : ℝ} {N n : ℕ}
      {x : Domain α b first c C K} {y : ℕ → Stage b} {W : ℕ → Path},
      i < n → 1 ≤ β → Early ha hu B S τ β m V N n x y W → S ≤ T b →
      Obstruction ha hu B S (β+3) m n x y W i → GeometricStop ha hu B S m n x y W i := by
  filter_upwards [h.jet_decay ha hu hb hf hf' hc hV zero_lt_one 4] with i hi
  intro B S τ β m N n x y W hin hβ he hs ho
  exact Or.resolve_left ho (fun ⟨v,hv,heq⟩ =>
    (hi v hv (B:=B) (x:=x) hin.le (by linarith : 1 ≤ β+3) hs he.2.1 S
      (right_mem_Icc.mpr he.1.1.le)).ne heq)

end GsqgSingular.OldFlow
end
