/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowFirstCost
public import GsqgSingular.OldFlowObservation
public import GsqgSingular.OldFlowExterior

@[expose] public section

/-!
# The first trial strip and its two actual velocities
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain LayerScale FiniteHistory
open TrialUpdate (Trials)
open TrialWidths (TailBound younger_bound)
open TrialYoung (younger younger_even)
open Causal.Observed (cutoff cutoff_pos speed)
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

theorem seed_split (ha : 1 < α) (hu : α < 2) (hf : 0 < first)
    (hg : LayerScale.Growth b c' C' n (lengths y)) (hm : TailBound n z)
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (ht : t ∈ Icc 0 (T b))
    {V : Point → Point} (hV : V = speed ha hu.le B (T_pos b) n z 0 t ∨
      V = rowVelocity ha hu B n z y 0 t) :
    let Δ := width b first (lengths y) 1 t
    let g := strip ha hu.le B (T_pos b) n z 0 t
    let p := (y 0).F.e t
    ∃ G : Field, Measurable G ∧ (∀ x, |G x| ≤ 8*H b 1*Δ^α) ∧ (∀ x, G (-x) = G x) ∧
      V = first^α • Synthesis.velocity α g +
        exteriorVelocity α (Δ*cutoff α b 0) (transpose p) G := by
  intro Δ g p
  have h0 : 0 ≤ n := Nat.zero_le _
  have hv : speed ha hu.le B (T_pos b) n z 0 t = first^α • Synthesis.velocity α g := by
    funext x
    simp [speed,he 0 h0,g]
  rcases hV with rfl|rfl
  · refine ⟨0,measurable_const,fun x => ?_,fun _ => rfl,by rw [zero_exterior,add_zero,hv]⟩
    have hΔ : 0 < Δ := TrialWidths.positive hg hf (Nat.succ_le_succ h0) ht
    have hH := H_pos b 1
    simp only [Pi.zero_apply,abs_zero]
    positivity
  · refine ⟨_,younger_measurable ha hu B n z 0 ht,
      younger_bound ha hu.le hf hg hm he h0 ⟨t,ht⟩,younger_even ha hu.le B n z 0 ⟨t,ht⟩,?_⟩
    rw [rowVelocity,hv]


set_option maxHeartbeats 950000 in
theorem first_trial (ha : 1 < α) (hu : α < 2) (hc : 0 < c)
    (hp : Band.Bump e φ) (he : e ≤ 1/10)
    (hk : 0 ≤ k) (hkmax : 0 < kmax) (hD : 0 ≤ D) (C P₀ fmax : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ᶠ b : ℝ in atTop,
      ∀ {first B c' C' S β f κ P : ℝ} {n : ℕ} {W : ℕ → Schauder.Window}
        {z : Trials W α b first c C} {y : ℕ → Stage b} {u : ℝ → ℂ} {F F' : Path}
        (hP : 0 < P),
        0 < first → L b 0 ^ (-P₀) ≤ first^α → first * P = 2*π →
        0 < κ → κ ≤ kmax → first = κ / (FirstScale.waveCount α (L b 0) : ℝ) →
        0 < f → f ≤ fmax →
        LayerScale.Growth b c' C' n (lengths y) →
        (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
        S ≤ T b → physical ha hu n B z S → RecoveryEnergy.Seed ha hu B S β n z F F' →
        Perturbation first f (L b 0) D (flat hP first (signedDensity φ))
          (leading hP κ first (signedDensity φ) (firstWave u)) F →
        Uniform k (harmonic κ (signedDensity φ) u) →
        ∀ V : Velocity, V = speed ha hu.le B (T_pos b) n z 0 ∨ V = rowVelocity ha hu B n z y 0 →
        Approximation (trivialFrame (T b)) V first α 0 S (L b 0) (Q b 0)
          (L b 0 ^ 6) f N (fun t => t-T b) (fun _ => 1)
          (OldField.strip φ) (fun _ => harmonic κ (signedDensity φ) u) := by
  obtain ⟨A₁,A₂,A₃,h₁,h₂,h₃,hlin⟩ := first_linearization ha hu
  have hK := (Real.rpow_pos_of_pos hkmax (α-1)).le
  have hN : 0 ≤ 2*D*exp fmax := by positivity
  refine ⟨_,firstCost.nonneg h₁.le h₂.le h₃.le hk hK hN,?_⟩
  filter_upwards [first_exterior_small ha hu,
    TrialWidths.eventually_tail (zero_lt_one.trans ha) hc C P₀,
    eventually_all_L (eventually_ge_atTop 4),eventually_all_L (eventually_ge_atTop (4*kmax))]
    with b hext htail hL hmax
  intro first B c' C' S β f κ P n W z y u F F' hP hf hfloor hπ hκ hκ' hfreq
    hpos hhi hg ham hS hphys hseed hpert hY V hV
  have hl : 1 ≤ L b 0 := by linarith only [hL 0]
  have hl' := L_pos b 0
  obtain ⟨hr,hperiod⟩ := first_period_cost ha hu hl (hmax 0) hκ hκ' hfreq
  have hw : 4 ≤ first⁻¹ := by
    rw [← one_div,le_div_iff₀ hf]
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ 4*first)
      (one_le_pow₀ hl (n := 6))).trans hr
  constructor
  · intro t ht
    exact ((lt_of_lt_of_le ht.2 (min_le_left _ _)).not_ge ht.1.le).elim
  intro t ht x hx hy
  have ht' := Icc_subset_Icc_right hS ht
  have ht₀ : t ∈ FirstStretch.full (L b 0) := ht'
  have hbound (x : Point) : |F t x| ≤ 1 := by
    have hq := TrialYoung.strip_range ha hu.le B n z 0 ⟨t,ht'⟩ x
    rw [← hseed.exact hphys hf hS ht]
    exact (abs_of_nonneg hq.1).trans_le hq.2
  obtain ⟨hprof,hscalar⟩ := first_profile hpert hp he hπ hw
    (pow_pos (inv_pos.mpr hl') 400) ht₀ hbound
  obtain ⟨h₀,h₄,h₅,h₆⟩ := first_noise hl hpos hhi ht₀ hD
  have hv : V t = speed ha hu.le B (T_pos b) n z 0 t ∨
      V t = rowVelocity ha hu B n z y 0 t :=
    hV.imp (fun h => congrFun h t) (fun h => congrFun h t)
  obtain ⟨G,hG,hG₁,hG₂,hg'⟩ := seed_split ha hu hf hg (htail first hfloor W z n) ham ht' hv
  rw [hseed.exact hphys hf hS ht] at hg'
  have hΔ := TrialWidths.positive hg hf (Nat.succ_le_succ (Nat.zero_le _)) ht'
  have hν := mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (H_pos b 1).le
  have hsmall : (L b 0)⁻¹ ≤ 1/4 :=
    (inv_le_iff_one_le_mul₀ hl').mpr (by linarith only [hL 0])
  have hy' := hy.trans ((pow_le_of_le_one (inv_pos.mpr hl').le
    (inv_le_one_of_one_le₀ hl) (by decide : (30:ℕ) ≠ 0)).trans hsmall)
  rw [trivial_residual,hg']
  exact hlin hl hΔ (cutoff_pos _ _ _) hν ((y 0).F.unit t ht') hG hG₁ hG₂
    hr (hext 0) hprof hperiod hK hN (strip_shear hp he).toUniform hY h₀ h₄ h₅ h₆
    hscalar hx hy'

end GsqgSingular.OldFlow
end
