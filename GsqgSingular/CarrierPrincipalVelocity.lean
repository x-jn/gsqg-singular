/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalMotion
public import GsqgSingular.PropagatorWaveCore

@[expose] public section

/-!
# Time derivative of the comparison with the frozen mode

On the last clock interval, the error relative to r has the same
order Q^(-1/4) after one derivative in the moving time variable.
The constant is independent of the motion, the cutoff and L.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
namespace GsqgSingular.Carrier.Principal
open Set Filter Horizontal Horizontal.VerticalJet Propagator LateGraph
open FirstScale (duration)
open Hyperplane (scaleMu scaleQ scaleQ_ge_one scaleQ_pos)

variable {α ε R K M C E L k B a h r δ : ℝ} {m i : ℕ} {φ : ℝ → ℝ}
    (w : StripProfile α ε φ) {u v : Jet (domain ε) m}

theorem speed_comparison (hC : 0 ≤ C) (hs : w.WaveSlope m K 1 C)
    (ha : a ∈ Icc 0 K) (hk : k ∈ Icc 0 K) (hB : B ∈ Icc 0 1)
    (he : w.graphMatrix m (k,0) u = h • u)
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (hu : ‖u‖ ≤ M)
    (h₁ : |a-k| + B ≤ δ) (h₂ : ‖v - r • u‖ ≤ δ*r) :
    ‖w.graphMatrix m (a,B) v - h • (r • u)‖ ≤ C*(K+1+M)*δ*r := by
  let A := w.graphMatrix m (a,B)
  let D := w.graphMatrix m (k,0)
  have hM := (norm_nonneg _).trans hu
  have hK := ha.1.trans ha.2
  have hz : w.graphMatrix m (0,0) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change w.generatorCLM m 0 0 x = 0
    exact DFunLike.congr_fun (w.generatorCLM_zero m 0) x
  have hc := hs a B 0 ha ⟨le_rfl,hK⟩ hB (v-r • u)
  rw [hz, sub_zero, sub_zero, abs_of_nonneg ha.1] at hc
  have hx : ‖A (v-r • u)‖ ≤ C*(K+1)*(δ*r) :=
    hc.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add ha.2 hB.2) hC)
      h₂ (norm_nonneg _) (by positivity))
  have hu' : ‖r • u‖ ≤ r*M := by
    rw [norm_smul,Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hu hr
  have hy : ‖(A-D) (r • u)‖ ≤ C*δ*(r*M) :=
    (hs a B k ha hk hB _).trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC)
      hu' (norm_nonneg _) (by positivity))
  have he' : D (r • u) = h • (r • u) := by
    rw [map_smul,show D u = h • u from he,smul_comm r h]
  have hsum : A (v-r • u)+(A-D) (r • u) = A v - h • (r • u) := by
    rw [map_sub]
    change A v - A (r • u) + (A (r • u) - D (r • u)) = _
    rw [he']
    abel
  exact (congrArg norm hsum.symm).trans_le ((norm_add_le ..).trans
    ((add_le_add hx hy).trans_eq (by ring)))

theorem moving_speed (m : ℕ) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {L E : ℝ} (A : Motion L E) (b c i : ℕ)
      (u : Jet (domain ε) m) (U : C(Icc A.s (0:ℝ), Jet (domain ε) m)),
      A.f ≤ R → ‖u‖ ≤ M →
      w.graphMatrix m (A.f,0) u = (A.f * scaleMu L) • u →
      InTime (A.clock α b c) i u U →
      ∀ t : Icc A.s (0:ℝ), (t:ℝ) ∈ (A.clock α b c).J →
        let P := A.clock α b c
        ‖rate w A.scalePath A.shearPath U t - (A.f * scaleMu L) • reference P u t‖ ≤
          C * scaleQ L ^ (-(1/4):ℝ) * P.r t := by
  obtain ⟨C,hC,hs⟩ := w.wave_slope m (by positivity : 0 ≤ R+1) zero_le_one
  refine ⟨C*(R+1+1+M),by positivity,?_⟩
  intro L E A b c i u U hf hu he h t ht P
  have ht' : (t:ℝ) ∈ Icc (-2 * duration A.c₀ A.f L) 0 := by
    have hs' : -duration A.c₀ A.f L ≤ (t:ℝ) := ht.1
    exact ⟨by linarith only [hs',A.time_pos],t.property.2⟩
  let δ := scaleQ L ^ (-(1/4):ℝ)
  have hd : 0 ≤ δ := Real.rpow_nonneg (scaleQ_pos _).le _
  have hd₁ : δ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (scaleQ_ge_one _) (by norm_num)
  have h₁ : |A.lam t - A.f| + A.B t ≤ δ :=
    (A.law.terminal t ht').trans (Real.rpow_le_rpow_of_exponent_le
      (scaleQ_ge_one _) (by norm_num))
  obtain ⟨ha,hB⟩ := A.law.pos t t.property
  have ha' : A.lam t ∈ Icc 0 (R+1) :=
    ⟨ha.le,by linarith only [h₁,hd₁,hf,hB,le_abs_self (A.lam t-A.f)]⟩
  have hB' : A.B t ∈ Icc 0 1 :=
    ⟨hB.le,by linarith only [h₁,hd₁,abs_nonneg (A.lam t-A.f)]⟩
  exact speed_comparison w hC.le hs ha' ⟨A.freq.le,hf.trans (by linarith)⟩ hB' he
    (P.r_pos _).le hd hu h₁ (h.2 t ht)

end GsqgSingular.Carrier.Principal
