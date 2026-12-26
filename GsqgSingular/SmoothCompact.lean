/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SmoothTopology
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Extracting one smooth periodic datum

Uniform control of every fixed spatial derivative gives a single subsequence
converging in the smooth topology. The Fourier coefficients of its limit
are constructed before applying any infinite energy estimate.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.SmoothLimit
open SmoothStability Galerkin

variable {g : ℕ → Smooth}

/-- Each fixed coordinate derivative is bounded on the cell independently
of the sequence index. The bound may depend on the derivative. -/
def BoundedJets (g : ℕ → Smooth) : Prop :=
  ∀ w : List Bool, ∃ M : ℝ, ∀ n, ‖jet w (g n)‖ ≤ M

def BoundedEnergies (g : ℕ → Smooth) : Prop :=
  ∀ m : ℕ, ∃ M : ℝ, ∀ n, hsEnergy m (fourier (g n).val) ≤ M

private def nullField : Smooth := ⟨fun _ => 0, contDiff_const, fun _ _ => rfl⟩

private theorem null_energy (m : ℕ) (f : Smooth) :
    sqDist m nullField.val f.val = hsEnergy m (fourier f.val) := by
  have hz : fourier nullField.val = 0 := by funext k; simp [fourier, nullField]
  rw [sqDist, hz, sub_zero]

private theorem increase (m : ℕ) (f : Smooth) :
    hsEnergy (m+1) (fourier f.val) =
      hsEnergy m (fourier f.val) + hsEnergy m (fourier (dx f).val) +
        hsEnergy m (fourier (dy f).val) := by
  have hx : dx nullField = nullField := by
    refine Spatial.ext (funext fun x => ?_)
    simp [dx, nullField]
  have hy : dy nullField = nullField := by
    refine Spatial.ext (funext fun x => ?_)
    simp [dy, nullField]
  simpa only [hx, hy, null_energy] using succ_dist m nullField f

theorem BoundedJets.energies (h : BoundedJets g) : BoundedEnergies g := by
  intro m
  induction m generalizing g with
  | zero =>
    obtain ⟨M, hb⟩ := h []
    refine ⟨M ^ 2, fun n => ?_⟩
    rw [← null_energy]
    refine (zero_dist_le _ _).trans ?_
    have he : onCell nullField = 0 := rfl
    rw [he, dist_zero_right]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb n) 2
  | succ m ih =>
    obtain ⟨M, hm⟩ := ih h
    obtain ⟨X, hx⟩ := ih (g := fun n => dx (g n)) fun w => h (false :: w)
    obtain ⟨Y, hy⟩ := ih (g := fun n => dy (g n)) fun w => h (true :: w)
    refine ⟨M + X + Y, fun n => ?_⟩
    rw [increase]
    exact add_le_add (add_le_add (hm n) (hx n)) (hy n)

theorem BoundedEnergies.decay (h : BoundedEnergies g) (m : ℕ) :
    ∃ M : ℝ, ∀ n k, Decay.weight k ^ m * ‖fourier (g n).val k‖ ≤ M := by
  obtain ⟨B, hb⟩ := h m
  refine ⟨Real.sqrt (3 ^ m * B), fun n k => Real.le_sqrt_of_sq_le ?_⟩
  have hk := (Wiener.summable_hs (g n).regular m).le_tsum k
    (fun _ _ => mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _))
  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
  calc
    _ ≤ (3 * (1 + freq k ^ 2)) ^ m * ‖fourier (g n).val k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (Wiener.weight_sq_le k) m)
        (sq_nonneg _)
    _ ≤ 3 ^ m * B := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hk.trans (hb n)) (by positivity)

private theorem coefficient_subsequence (h : BoundedEnergies g) :
    ∃ a : Coeff, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, Tendsto (fun n => fourier (g (φ n)).val k) atTop (𝓝 (a k)) := by
  obtain ⟨M, hm⟩ := h.decay 0
  have hk : IsCompact (Set.pi (univ : Set Mode) (fun _ => Metric.closedBall (0:ℂ) M)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hb (n : ℕ) : fourier (g n).val ∈
      Set.pi (univ : Set Mode) (fun _ => Metric.closedBall (0:ℂ) M) := by
    intro k _
    simpa only [Metric.mem_closedBall, dist_zero_right, pow_zero, one_mul] using hm n k
  obtain ⟨a, _, φ, hφ, ha⟩ := hk.tendsto_subseq (x := fun n => fourier (g n).val) hb
  exact ⟨a, φ, hφ, tendsto_pi_nhds.mp ha⟩

private theorem uniform_tail {a : Coeff} (h : BoundedEnergies g)
    (ha : ∀ k, Tendsto (fun n => fourier (g n).val k) atTop (𝓝 (a k))) (m : ℕ) :
    ∃ B : Mode → ℝ, Summable B ∧ ∀ n k,
      ‖hsWeight m k * ‖fourier (g n).val k - a k‖ ^ 2‖ ≤ B k := by
  obtain ⟨C, hc⟩ := h.decay (m+2)
  refine ⟨_, Decay.summable_plane.mul_left ((C + C) ^ 2), fun n k => ?_⟩
  have ha' : Decay.weight k ^ (m+2) * ‖a k‖ ≤ C :=
    le_of_tendsto (tendsto_const_nhds.mul (ha k).norm)
      (Eventually.of_forall fun i => hc i k)
  have hD : Decay.weight k ^ (m+2) * ‖fourier (g n).val k - a k‖ ≤ C+C := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
      (pow_nonneg (Decay.weight_pos k).le (m+2))).trans ?_
    rw [mul_add]
    exact add_le_add (hc n k) ha'
  rw [Real.norm_of_nonneg (mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _)),
    ← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos (Decay.weight_pos k) _)]
  calc
    _ ≤ Decay.weight k ^ (2*m) * ‖fourier (g n).val k - a k‖ ^ 2 * Decay.weight k ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Rate.weight_le m k) (sq_nonneg _)) (pow_nonneg (Decay.weight_pos _).le _)
    _ = (Decay.weight k ^ (m+2) * ‖fourier (g n).val k - a k‖) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀
      (mul_nonneg (pow_nonneg (Decay.weight_pos _).le _) (norm_nonneg _)) hD 2

theorem BoundedEnergies.tendsto_of_coefficients (h : BoundedEnergies g) {a : Coeff}
    (ha : ∀ k, Tendsto (fun n => fourier (g n).val k) atTop (𝓝 (a k))) :
    ∃ f : Smooth, fourier f.val = a ∧ Tendsto g atTop (𝓝 f) := by
  have hs : Synthesis.Symmetric a := by
    intro k
    refine tendsto_nhds_unique (ha k).star ?_
    exact (ha (-k)).congr fun n => (Synthesis.fourier_symmetric (g n).val k).symm
  have hm : Synthesis.Moments a := by
    intro m
    obtain ⟨M, hb⟩ := h.decay (m+4)
    refine Decay.summable_weighted_of_bound m (C := M) fun k => ?_
    exact le_of_tendsto (tendsto_const_nhds.mul (ha k).norm)
      (Eventually.of_forall fun n => hb n k)
  let f : Smooth := ⟨Synthesis.realSeries a, Synthesis.realSeries_smooth hm,
    Synthesis.realSeries_periodic _⟩
  have he : fourier f.val = a := funext (Synthesis.coefficient hs hm.summable)
  refine ⟨f, he, observe_embedding.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr ?_)⟩
  intro m
  obtain ⟨B, hB, hb⟩ := uniform_tail h ha m
  have ht : Tendsto (fun n => sqDist m f.val (g n).val) atTop (𝓝 0) := by
    have H : Tendsto (fun n => ∑' k, hsWeight m k * ‖fourier (g n).val k - a k‖ ^ 2)
        atTop (𝓝 (∑' _ : Mode, (0:ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence
        (f := fun n k => hsWeight m k * ‖fourier (g n).val k - a k‖ ^ 2)
        (g := fun _ => 0) hB (fun k => ?_) (Eventually.of_forall hb)
      simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
        (tendsto_const_nhds (x := hsWeight m k)).mul
          (((ha k).sub (tendsto_const_nhds (x := a k))).norm.pow 2)
    simp only [sqDist, hsEnergy, he, Pi.sub_apply, tsum_zero] at H ⊢
    exact H
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
  rw [← dist_sq_eq] at hn
  exact (sq_lt_sq₀ _root_.dist_nonneg hε.le).mp hn

theorem BoundedEnergies.subsequence (h : BoundedEnergies g) :
    ∃ f : Smooth, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 f) := by
  obtain ⟨a, φ, hφ, ha⟩ := coefficient_subsequence h
  have h' : BoundedEnergies (g ∘ φ) := by
    intro m
    obtain ⟨M, hm⟩ := h m
    exact ⟨M, fun n => hm (φ n)⟩
  obtain ⟨f, _, hf⟩ := h'.tendsto_of_coefficients ha
  exact ⟨f, φ, hφ, hf⟩

/-- One subsequence converges for every derivative on the cell. -/
theorem BoundedJets.subsequence (h : BoundedJets g) :
    ∃ f : Smooth, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 f) :=
  h.energies.subsequence

end GsqgSingular.SmoothLimit
