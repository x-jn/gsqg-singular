/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowObservation
public import GsqgSingular.OldFlowExterior
public import GsqgSingular.RecoveryEnergyNesting

@[expose] public section

/-!
# Both comparisons in the actual finite row

The support estimate uses the cumulative velocity. The common comparison
applies to arbitrary convex selections from its derivatives and those of
the exterior-corrected velocity.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain LayerScale
open TrialUpdate (Trials)
open TrialWidths (TailBound)
open Causal.Observed (speed speed_solenoidal matrix matrix_speed)
open OldField (Uniform Control Harmonic β₀ β₁ rowVelocity)
set_option maxRecDepth 4096

variable {α b first B c C c' C' S a f v K J A A' D N β κ : ℝ}
    {ha : 1 < α} {hu : α < 2} {n i : ℕ} {W : ℕ → Schauder.Window}
    {z : Trials W α b first c C} {y : ℕ → Stage b}
    {M : ℝ → Mat} {F : Frame (T b) M} {s ν ξ : ℝ → ℝ}
    {p : Field} {g : Path}

theorem prefix_of_plateaus (h : RecoveryEnergy.Plateaus ha hu B S n z y)
    (hf : 0 < first) (hf' : first ≤ 1) (hi : i ≤ n) :
    OldField.PlateauPrefix ha hu B n z y i 1 S := by
  intro t ht j hj x hx hy
  apply h t ht j (hj.trans hi) x _ hy
  cases j with
  | zero =>
    change |x.1| ≤ (π+1)/first
    change |x.1| ≤ 1 + 1/4 at hx
    rw [le_div_iff₀ hf]
    exact (mul_le_of_le_one_right (abs_nonneg _) hf').trans
      (by linarith only [Real.pi_gt_three,hx])
  | succ j => exact hx

def Measured (ha : 1 < α) (hu : α < 2) (B S K : ℝ) (n : ℕ)
    (z : Trials W α b first c C) (y : ℕ → Stage b) (i : ℕ)
    (F : Frame (T b) M) (v a f : ℝ) (s ν : ℝ → ℝ) : Prop :=
  Local ha hu B S K n z i F v a f s ν ∧
  CommonGrowth (samples (rowVelocity ha hu B n z y i)
    (speed ha hu.le B (T_pos b) n z i) (narrow F v (L b i) (L b i ^ 6)))
    (y i).F.g 0 S (Q b (i+1)^5)

def Observed (ha : 1 < α) (hu : α < 2) (B S N A β : ℝ) (n : ℕ)
    (z : Trials W α b first c C) (y : ℕ → Stage b) (i : ℕ)
    (F : Frame (T b) M) (v a f : ℝ) (s ν : ℝ → ℝ) (p : Field) : Prop :=
  ∃ (ξ : ℝ → ℝ) (g : Path),
    (∀ t ∈ Icc a S, Harmonic A (ξ t) (g t)) ∧
    (∀ t ∈ Icc a S, |β₁ α (g t)-β| ≤ N*((L b i)⁻¹)^30) ∧
    ∀ U : Velocity, U = speed ha hu.le B (T_pos b) n z i ∨ U = rowVelocity ha hu B n z y i →
      Approximation F U v α a S (L b i) (Q b i) (L b i ^ 6) f N s ν p g

theorem Observed.measured
    (h : Observed ha hu B S N A' β n z y i F v a f s ν p)
    (hF : FrameBounds F (y i).F a (L b i) (Q b i) J f K s ν)
    (hr : Range K (L b i) (Q b i) (Q b (i+1)) (T b))
    (hb : OldField.Shear A p) (hc : Control α D)
    (hp : Coefficients K (β₀ α p) β κ)
    (hs : S ∈ Icc 0 (T b)) (hv : 0 < v) (hN : 0 ≤ N) (hA' : 0 ≤ A')
    (hk : 8 ≤ K) (hJ : J ≤ K) (hk' : 2*N+D*(A+A') ≤ K/8)
    (hf : 0 < first) (hg : LayerScale.Growth b c' C' n (lengths y))
    (hm : TailBound n z) (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hi : i ≤ n) (hM : EqOn (y i).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S)) :
    Measured ha hu B S K n z y i F v a f s ν := by
  obtain ⟨ξ,g,hg₀,hβ,happ⟩ := h
  have h₀ := mul_nonneg hc.pos.le hb.nonneg
  have h₁ := mul_nonneg hc.pos.le hA'
  have hk₀ : 4*D*A ≤ K := by linarith only [hk',hN,h₀,h₁]
  have hk₁ : 1+4*N ≤ K := by linarith only [hk,hk',h₀,h₁]
  have hV := happ _ (Or.inl rfl)
  have hU := happ _ (Or.inr rfl)
  refine ⟨hV.local hF hr hb hA' (fun t ht => (hg₀ t ht).toUniform) hc hs.2 hN
    le_rfl hk₀ hk₁ (by linarith only [hk',hN]),?_⟩
  refine approximation_growth hU hV hF hr hb hg₀ ha hc hs hv hN (pow_nonneg (L_pos _ _).le _)
    hk hJ hk₀ hk₁ (by linarith only [hk,hk']) hβ hp ?_ ?_ ?_
  · exact fun _ ht => row_solenoidal ha hu B hf hg hm he hi (Icc_subset_Icc_right hs.2 ht)
  · exact fun _ ht => speed_solenoidal ha hu B (T_pos b) n z i (Icc_subset_Icc_right hs.2 ht)
  · intro t ht
    have ht' := Icc_subset_Icc_left hF.entry.1 ht
    exact (hM ht').trans (matrix_speed ha hu.le B (T_pos b) n z i (Icc_subset_Icc_right hs.2 ht'))

theorem Measured.supports
    (h : Measured ha hu B S K n z y i F v a f s ν)
    (hF : FrameBounds F (y i).F a (L b i) (Q b i) C f K s ν)
    (hr : Range K (L b i) (Q b i) (Q b (i+1)) (T b))
    (hm : Margins K C (L b i) (Q b i))
    (hJ : C ≤ K) (hk : 8 ≤ K) (hs : S ∈ Icc 0 (T b)) (hv : 0 < v)
    (hsep : 2*w b i/v ≤ separation (L b i)) :
    Confines ha hu B S n z y i F v a := h.1.confines hF hr hm hJ hk hs hv hsep

theorem eventually_exterior (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ {first B c C c' C' S a v : ℝ} {n i : ℕ}
      {W : ℕ → Schauder.Window} {z : Trials W α b first c C} {y : ℕ → Stage b}
      {M : ℝ → Mat} {F : Frame (T b) M},
      S ≤ T b → 0 < first → LayerScale.Growth b c' C' n (lengths y) → TailBound n z →
      (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
      i ≤ n → Confines ha hu B S n z y i F v a →
      Supports F v (L b i) a S (rowVelocity ha hu B n z y i)
        ((y i).F.δ (w b i)) (allowance (L b i)/2) := by
  filter_upwards [row_forcing ha hu,eventually_force_budget 0,eventually_gt_atTop 0]
    with b h hcost hb
  intro first B c C c' C' S a v n i W z y M F hs hf hg hm he hi hconf
  have hl := one_lt_L hb i
  have hp := (inv_pos.mpr (L_pos b i)).le
  have hq := pow_le_one₀ hp (inv_le_one_of_one_le₀ hl.le) (n := 400)
  have h₀ : T b ≤ allowance (L b i)/2 := by
    simpa only [Real.rpow_zero,mul_one] using hcost i
  exact Supports.exterior hconf (pow_nonneg hp 400)
    (fun _ ht => h (B := B) hf hg hm he i hi _ (Icc_subset_Icc_right hs ht))
    ((mul_le_mul_of_nonneg_right hs (pow_nonneg hp 400)).trans
      ((mul_le_of_le_one_right (T_pos b).le hq).trans h₀))

end GsqgSingular.OldFlow
end
