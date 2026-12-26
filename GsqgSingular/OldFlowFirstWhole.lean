/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowFirstFar
public import GsqgSingular.OldFlowCost
public import GsqgSingular.OldFlowObservation
public import GsqgSingular.CausalObservedClose

@[expose] public section

/-!
# The first trial at arbitrary horizontal phase
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain LayerScale FiniteHistory
open TrialUpdate (Trials)
open TrialWidths (TailBound younger_bound)
open TrialYoung (younger younger_even)
open Causal.Observed (first_width speed speed_solenoidal)
open OldField (Uniform rowVelocity strip_shear)
open FirstProfile (Perturbation leading flat harmonic)
open GraphLevel (signedDensity)
open GraphKernel (firstWave)
open FirstStretch (trivialFrame)
open PV.Convolution (exteriorVelocity)
set_option maxRecDepth 4096

variable {α b first B c C c' C' t e k κ kmax f fmax D P S : ℝ}
    {n : ℕ} {W : ℕ → Schauder.Window} {z : Trials W α b first c C}
    {y : ℕ → Stage b} {φ : ℝ → ℝ} {u : ℝ → ℂ}

set_option maxHeartbeats 1400000 in
theorem first_whole (ha : 1 < α) (hu : α < 2) (hc : 0 < c)
    (hp : Band.Bump e φ) (he : e ≤ 1/10)
    (hk : 0 ≤ k) (hkmax : 0 < kmax) (hD : 0 ≤ D) (C P₀ fmax : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ᶠ b : ℝ in atTop,
      ∀ {first B c' C' S β f κ P : ℝ} {n : ℕ} {W : ℕ → Schauder.Window}
        {z : Trials W α b first c C} {y : ℕ → Stage b} {u : ℝ → ℂ} {F F' : Path}
        (hP : 0 < P),
        0 < first → first ≤ 1 → L b 0 ^ (-P₀) ≤ first^α → first * P = 2*π →
        0 < κ → κ ≤ kmax → first = κ / (FirstScale.waveCount α (L b 0) : ℝ) →
        0 < f → f ≤ fmax →
        LayerScale.Growth b c' C' n (lengths y) →
        (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
        S ≤ T b → physical ha hu n B z S → RecoveryEnergy.Seed ha hu B S β n z F F' →
        Perturbation first f (L b 0) D (flat hP first (signedDensity φ))
          (leading hP κ first (signedDensity φ) (firstWave u)) F →
        Uniform k (harmonic κ (signedDensity φ) u) →
        ∀ V : Velocity, V = speed ha hu.le B (T_pos b) n z 0 ∨ V = rowVelocity ha hu B n z y 0 →
        ∀ x : Point, ∀ t ∈ Icc 0 S, |x.2| ≤ ((L b 0)⁻¹)^30 →
        WaveDefect α (L b 0) 1 (FirstStretch.waveAt (L b 0) f t) N (OldField.strip φ)
          (harmonic κ (signedDensity φ) u) ((trivialFrame (T b)).residual first V t) x := by
  obtain ⟨N,hN,huniform⟩ := first_uniform ha hu hp he hk
    (rpow_pos_of_pos hkmax (α-1)).le hD fmax
  obtain ⟨K,hK,hjac⟩ := row_jacobian ha hu
  have hK' := zero_le_one.trans hK
  refine ⟨N+K,add_nonneg hN hK',?_⟩
  filter_upwards [hjac,row_forcing ha hu,eventually_first_separation P₀,
    TrialWidths.eventually_tail (zero_lt_one.trans ha) hc C P₀,
    eventually_all_L (eventually_ge_atTop 4),eventually_all_L (eventually_ge_atTop (4*kmax))]
    with b hj hv hsep htail hL hmax
  intro first B c' C' S β f κ P n W z y u F F' hP hf hf' hfloor hπ hκ hκ' hfreq
    hpos hhi hg ham hS hphys hseed hpert hY V hV x t ht hy
  have hl : 1 ≤ L b 0 := by linarith only [hL 0]
  have hl' := L_pos b 0
  obtain ⟨hr,hperiod⟩ := first_period_cost ha hu hl (hmax 0) hκ hκ' hfreq
  have ht' := Icc_subset_Icc_right hS ht
  have ht₀ : t ∈ FirstStretch.full (L b 0) := ht'
  have hbound (x : Point) : |F t x| ≤ 1 := by
    have hq := TrialYoung.strip_range ha hu.le B n z 0 ⟨t,ht'⟩ x
    rw [← hseed.exact hphys hf hS ht]
    exact (abs_of_nonneg hq.1).trans_le hq.2
  have hsmall : (L b 0)⁻¹ ≤ 1/4 :=
    (inv_le_iff_one_le_mul₀ hl').mpr (by linarith only [hL 0])
  have hy' := hy.trans ((pow_le_of_le_one (inv_pos.mpr hl').le
    (inv_le_one_of_one_le₀ hl) (by decide : (30:ℕ) ≠ 0)).trans hsmall)
  have hlin := huniform hP hl hr hperiod hpos hhi hπ hpert hY ht₀ hbound x hy'
  have hi := Nat.zero_le n
  have hs : speed ha hu.le B (T_pos b) n z 0 t = first^α • Synthesis.velocity α (F t) := by
    rw [← hseed.exact hphys hf hS ht]
    funext u
    simp [speed,ham 0 hi]
  rw [← hs] at hlin
  have hN' := (first_noise hl hpos hhi ht₀ hD).1
  have hsm := (speed_solenoidal ha hu B (T_pos b) n z 0 ht').smooth
  have hm := htail first hfloor W z n
  rw [trivial_residual]
  rcases hV with rfl|rfl
  · refine hlin.perturb_first hf hK hN' hsm hsm ?_ ?_
    · intro x
      rw [sub_self,show PV.radius 0 = 0 by simp [PV.radius,PV.sqLen]]
      positivity
    · intro x
      rw [sub_self,norm_zero]
      positivity
  · have hsep' : separation (L b 0) ≤ 1 := by
      rw [separation,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.rpow_nonneg hl'.le _)
    have hwidth := (div_le_one hf).mp
      ((hsep first (first_width ha hf hf' hfloor)).trans hsep')
    have hw : (y 0).F.δ (w b 0) t ≤ first :=
      (TrialWidths.width_succ_le (first := first) hg hi ht').trans hwidth
    have hsm' := (row_solenoidal ha hu B hf hg hm ham hi ht').smooth
    refine hlin.perturb_first hf hK hN' hsm hsm' ?_ (hj hf hg hm ham 0 hi t ht')
    intro z₀
    exact (hv hf hg hm ham 0 hi t ht' z₀).trans (mul_le_mul_of_nonneg_right hw (by positivity))

end GsqgSingular.OldFlow
end
