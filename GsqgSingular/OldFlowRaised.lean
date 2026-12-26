/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowMarked
public import GsqgSingular.CausalObservedClock
public import GsqgSingular.GlobalEnergyPassive

@[expose] public section

/-!
# Arbitrary powers of the width for the velocity of younger marks

Increase their initial amplitudes by the inverse power of the older
width. The raised passive datum lies in a second compact set with a
weaker exponential cap. It does not change the active datum, which
continues to drive every mark. Neither the trial energy nor the
geometry of its supports is needed.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter SmoothStability TorusFlow Scales LayerScale FiniteHistory
open TrialUpdate (Domain)
open Causal.Observed (total speed)
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {α b first c C : ℝ} {K : ℕ → ℝ} {i j n : ℕ}

theorem raise_cost (hb : 0 < b) (ha : 0 < α) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ i : ℕ in atTop, (w b i ^ k)⁻¹ ≤ Real.exp ((α*c/4) * L b i) := by
  have hw := Subexponential.scale_w hb 0 (p:=1) (by norm_num)
  simpa only [Nat.add_zero,Real.rpow_one] using
    (hw.pow k).inv.eventually_le (by positivity : 0 < α*c/4)

private theorem raised_cap (hb : 0 < b) (ha : 0 < α) (hc : 0 < c)
    {a : ℝ} (h : a ≤ Real.exp ((α*c/4)*L b i)) (hij : i < j) :
    a * upper α b first c j ≤ upper α b first (c/2) j := by
  cases j with
  | zero => omega
  | succ j =>
    simp only [upper]
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have hh := (L_strictMono hb).monotone (Nat.le_of_lt_succ hij)
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ α*c/4)]

private theorem unraised_cap (ha : 0 < α) (hc : 0 < c) :
    upper α b first c j ≤ upper α b first (c/2) j := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    simp only [upper]
    rw [Real.exp_le_exp]
    have h := L_pos b j
    linarith only [show 0 < α*c*L b j from by positivity]

private theorem raised_interval (hb : 0 < b) (ha : 0 < α) (hf : 0 < first) (hc : 0 < c)
    {a v : ℝ} (ha' : 1 ≤ a) (h : a ≤ Real.exp ((α*c/4)*L b i))
    {s : Finset ℕ} (hs : ∀ j ∈ s, i < j)
    (hv : v ∈ Icc (lower α b first C j) (upper α b first c j)) :
    (if j ∈ s then a*v else v) ∈ Icc (lower α b first C j) (upper α b first (c/2) j) := by
  have hv' := (lower_pos hf).trans_le hv.1
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj]
    exact ⟨hv.1.trans (le_mul_of_one_le_left hv'.le ha'),
      (mul_le_mul_of_nonneg_left hv.2 (zero_le_one.trans ha')).trans
        (raised_cap hb ha hc h (hs j hj))⟩
  rw [ite_eq_right hj]
  exact ⟨hv.1,hv.2.trans (unraised_cap ha hc)⟩

private theorem reweight {Ω : ℕ → Schauder.Window} {lo hi hi' : ℕ → ℝ}
    (x : Schauder.Trials Ω lo hi) (a : ℝ) (s : Finset ℕ)
    (h : ∀ j, (if j ∈ s then a*Schauder.amplitude x j else Schauder.amplitude x j) ∈
      Icc (lo j) (hi' j)) :
    Schauder.times a (Schauder.assembled s x) ∈ Schauder.family Ω lo hi' := by
  let A (j : ℕ) := if j ∈ s then a * Schauder.amplitude x j else Schauder.amplitude x j
  let x' : Schauder.Trials Ω lo hi' := (x.1,fun j => ⟨A j,h j⟩)
  have he : Schauder.times a (Schauder.assembled s x) = Schauder.assembled s x' := by
    refine Spatial.ext (funext fun z => ?_)
    change a * (∑ j ∈ s, Schauder.amplitude x j * (Schauder.profile x j).val z) =
      ∑ j ∈ s, A j * (Schauder.profile x j).val z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by simp only [A,ite_eq_left hj,mul_assoc]
  rw [he]
  exact Schauder.assembled_mem s x'

theorem raised_sum (hb : 0 < b) (ha : 0 < α) (hf : 0 < first) (hc : 0 < c)
    (k : ℕ) (h : (w b i ^ k)⁻¹ ≤ Real.exp ((α*c/4) * L b i))
    (x : Domain α b first c C K) (s : Finset ℕ) (hs : ∀ j ∈ s, i < j) :
    Schauder.times ((w b i ^ k)⁻¹) (Schauder.assembled s x) ∈
      candidates α b first (c/2) C K := by
  let a := (w b i ^ k)⁻¹
  have h₁ : 1 ≤ a := (one_le_inv₀ (pow_pos (w_pos b i) k)).mpr
    (pow_le_one₀ (w_pos b i).le (w_lt_one b i).le)
  refine reweight (hi' := upper α b first (c/2)) x a s (fun j => ?_)
  exact raised_interval (j := j) (v := Schauder.amplitude x j) (C := C)
    hb ha hf hc h₁ h hs (x.2 j).property

private theorem passive_scale {S : ℝ} (ha : 1 < α) (hu : α ≤ 2) (B : ℝ)
    (hs : 0 < S) (f g : Smooth) (t : Icc 0 S) (a : ℝ) :
    Clock.passiveHistory ha hu B hs (f,Schauder.times a g) t =
      Schauder.times a (Clock.passiveHistory ha hu B hs (f,g) t) := rfl

theorem velocity_on_ball (hu : α ≤ 2) {Z : Set Smooth} (hz : IsCompact Z) :
    ∃ M > 0, ∀ f ∈ Z, ∀ z : Point, ‖z‖ ≤ 1 → ‖Synthesis.velocity α f.val z‖ ≤ M := by
  let G (p : Smooth × Point) := ‖Synthesis.velocity α p.1.val p.2‖
  have hg : Continuous G := (family_vector (continuous_drift hu)).continuous.norm
  obtain ⟨M,hM⟩ := (hz.prod (isCompact_closedBall (0:Point) 1)).bddAbove_image hg.continuousOn
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro f hf z hw
  exact (hM (mem_image_of_mem G (show (f,z) ∈ Z ×ˢ Metric.closedBall 0 1 from
    ⟨hf,mem_closedBall_zero_iff.mpr hw⟩))).trans (le_max_right _ _)

theorem mark_tail (ha : 1 < α) (hu : α ≤ 2) (B : ℝ)
    (x : Domain α b first c C K) (hi : i ≤ n) (t : Icc 0 (T b)) (z : Point) :
    Synthesis.velocity α
      (mark ha hu B n x (Finset.range (n+1) \ Finset.range (i+1)) t).val z =
    Clock.physicalVelocity ha hu B (datum n x) t z - speed ha hu B (T_pos b) n x i t z := by
  rw [mark_velocity,total ha hu B (T_pos b) n x t.property]
  apply eq_sub_of_add_eq
  unfold speed
  exact Finset.sum_sdiff (f := fun j => Schauder.amplitude x j •
    Synthesis.velocity α (strip ha hu B (T_pos b) n x j t) z)
    (Finset.range_mono (Nat.succ_le_succ hi))

theorem Survives.younger (h : Survives α b first c C K)
    (ha : 1 < α) (hu : α ≤ 2) (hb : 0 < b) (hf : 0 < first) (hc : 0 < c) (k : ℕ) :
    ∃ M > 0, ∀ᶠ i : ℕ in atTop, ∀ (B : ℝ) (n : ℕ)
      (x : Domain α b first c C K), i ≤ n → ∀ t ∈ Icc 0 (T b), ∀ z : Point, ‖z‖ ≤ 1 →
      ‖Clock.physicalVelocity ha hu B (datum n x) t z - speed ha hu B (T_pos b) n x i t z‖ ≤
        M * w b i ^ k := by
  have ha' := zero_lt_one.trans ha
  obtain ⟨Z,hZ,hmem⟩ := compact_passives ha hu (T_pos b)
    (compact_candidates ha' hb hf hc C K)
    (compact_candidates ha' hb hf (half_pos hc) C K) h
  obtain ⟨M,hM,hv⟩ := velocity_on_ball hu hZ
  refine ⟨M,hM,?_⟩
  filter_upwards [raise_cost hb ha' hc k] with i hi
  intro B n x hin t ht z hz
  let s := Finset.range (n+1) \ Finset.range (i+1)
  let q := mark ha hu B n x s ⟨t,ht⟩
  let a := (w b i ^ k)⁻¹
  have hs (j : ℕ) (hj : j ∈ s) : i < j :=
    lt_of_not_ge (fun hji => (Finset.mem_sdiff.mp hj).2
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hji)))
  have hq := hmem (datum n x) (Schauder.assembled_mem (Finset.range (n+1)) x)
    (Schauder.times a (Schauder.assembled s x)) (raised_sum hb ha' hf hc k hi x s hs) B ⟨t,ht⟩
  rw [passive_scale] at hq
  have hh := hv (Schauder.times a q) hq z hz
  change ‖Synthesis.velocity α (a • q.val) z‖ ≤ M at hh
  have hp := pow_pos (w_pos b i) k
  rw [GlobalEnergy.velocity_smul hu q.regular,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp)] at hh
  have hq' := (inv_mul_le_iff₀ hp).mp hh
  rw [← mark_tail ha hu B x hin ⟨t,ht⟩ z,mul_comm M]
  exact hq'

end GsqgSingular.OldFlow
end
