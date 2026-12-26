/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowFirstWhole
public import GsqgSingular.OldFlowMeasured

@[expose] public section

/-!
# Common central comparison for the entire first cylinder
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter Real MovingFrame Scales FrameChain LayerScale
open TrialUpdate (Trials)
open TrialWidths (TailBound)
open FirstStretch (trivialFrame waveAt)
open Causal.Observed (speed speed_solenoidal matrix matrix_speed)
open OldField (Uniform Harmonic Solenoidal rowVelocity β₀ β₁ Control)
set_option maxRecDepth 4096

variable {α b first B c C c' C' S A A' D K N J f β κ : ℝ}
    {ha : 1 < α} {hu : α < 2} {n : ℕ} {Ω : ℕ → Schauder.Window}
    {z : Trials Ω α b first c C} {y : ℕ → Stage b} {p : Field}

def cylinder (first b : ℝ) (t : ℝ) : Set Point :=
  {x | |((trivialFrame (T b)).B first t x).2| ≤ ((L b 0)⁻¹)^30}

theorem cylinder_mem (hf : 0 < first) (t : ℝ) (x : Point) :
    x ∈ cylinder first b t ↔ |x.2| ≤ first*((L b 0)⁻¹)^30 := by
  simp [cylinder,trivialFrame,Frame.B,Frame.δ,transpose_apply,dot,J_apply,abs_mul,
    abs_of_pos hf,inv_mul_le_iff₀ hf]

def CylinderObserved (ha : 1 < α) (hu : α < 2) (B S N A β : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (f : ℝ) (p : Field) : Prop :=
  ∃ (ξ : ℝ) (g : Field), Harmonic A ξ g ∧ β₁ α g = β ∧
    ∀ U : Velocity, U = speed ha hu.le B (T_pos b) n z 0 ∨ U = rowVelocity ha hu B n z y 0 →
      ∀ x : Point, ∀ t ∈ Icc 0 S, |x.2| ≤ ((L b 0)⁻¹)^30 →
      WaveDefect α (L b 0) 1 (waveAt (L b 0) f t) N p g
        ((trivialFrame (T b)).residual first U t) x

theorem CylinderObserved.observed (h : CylinderObserved ha hu B S N A' β n z y f p)
    (hN : 0 ≤ N) :
    Observed ha hu B S N A' β n z y 0 (trivialFrame (T b))
      first 0 f (fun t => t-T b) (fun _ => 1) p := by
  obtain ⟨ξ,g,hg,hβ,happ⟩ := h
  refine ⟨fun _ => ξ,fun _ => g,fun _ _ => hg,?_,?_⟩
  · intro t ht
    rw [hβ,sub_self,abs_zero]
    exact mul_nonneg hN (pow_nonneg (inv_nonneg.mpr (L_pos _ _).le) _)
  intro U hU
  constructor
  · intro t ht
    exact ((lt_of_lt_of_le ht.2 (min_le_left _ _)).not_ge ht.1.le).elim
  exact fun t ht x _ hx => happ _ hU x t ht hx

set_option maxHeartbeats 1200000 in
theorem CylinderObserved.growth (h : CylinderObserved ha hu B S N A' β n z y f p)
    (hF : FrameBounds (trivialFrame (T b)) (y 0).F 0 (L b 0) (Q b 0) J f K
      (fun t => t-T b) (fun _ => 1))
    (hr : Range K (L b 0) (Q b 0) (Q b 1) (T b))
    (hb : OldField.Shear A p) (hc : Control α D) (hp : Coefficients K (β₀ α p) β κ)
    (hs : S ∈ Icc 0 (T b)) (hf : 0 < first) (hN : 0 ≤ N)
    (hk : 8 ≤ K) (hJ : J ≤ K) (hk' : 2*N+D*(A+A') ≤ K/2)
    (hg : LayerScale.Growth b c' C' n (lengths y)) (hm : TailBound n z)
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hM : EqOn (y 0).M (matrix ha hu.le B (T_pos b) n z 0) (Icc 0 S)) :
    CommonGrowth (samples (rowVelocity ha hu B n z y 0)
      (speed ha hu.le B (T_pos b) n z 0) (cylinder first b)) (y 0).F.g 0 S (Q b 1^5) := by
  obtain ⟨ξ,g,hY,hβ,happ⟩ := h
  have h₀ : 1 ≤ L b 0 := by linarith only [hr.large]
  have hη : |β₁ α g - β| ≤ N*((L b 0)⁻¹)^30 := by
    rw [hβ,sub_self,abs_zero]
    exact mul_nonneg hN (pow_nonneg (inv_nonneg.mpr (L_pos _ _).le) _)
  refine growth_of_derivatives hF hr hJ hk hf hs hp ?_ ?_ ?_
  · intro t ht
    exact ((lt_of_lt_of_le ht.2 (min_le_left _ _)).not_ge ht.1.le).elim
  · intro t ht U hU x hx
    have ht' := Icc_subset_Icc_right hs.2 ht
    have hu' : Solenoidal (U t) := by
      rcases hU with rfl|rfl
      · exact row_solenoidal ha hu B hf hg hm he (Nat.zero_le _) ht'
      · exact speed_solenoidal ha hu B (T_pos b) n z 0 ht'
    have hw := happ U hU.symm ((trivialFrame (T b)).B first t x) t ht hx
    exact WaveDefect.late (F := trivialFrame (T b)) (U := U) (w := first) (x := x)
      (s := fun t => t-T b) (ν := fun _ => 1) (t := t) (f := f) (l := L b 0)
      hw hb hY ha hc hu' hF.clock ht' zero_lt_one h₀ hx
      hN hη hk'
  · intro t ht
    have ht' := Icc_subset_Icc_right hs.2 ht
    have hh : |(0:Point).2| ≤ ((L b 0)⁻¹)^30 := by
      rw [Prod.snd_zero,abs_zero]
      positivity
    have hw := happ _ (Or.inl rfl) 0 t ht hh
    exact WaveDefect.central (F := trivialFrame (T b)) (U := speed ha hu.le B (T_pos b) n z 0)
      (w := first) (s := fun t => t-T b) (ν := fun _ => 1) (t := t) (f := f) (l := L b 0) (D := (y 0).M)
      hw hb hY ha hc
      (speed_solenoidal ha hu B (T_pos b) n z 0 ht') hF.clock ht' le_rfl hf
      zero_lt_one h₀ hN hη hk'
      ((hM ht).trans (matrix_speed ha hu.le B (T_pos b) n z 0 ht'))

end GsqgSingular.OldFlow
end
