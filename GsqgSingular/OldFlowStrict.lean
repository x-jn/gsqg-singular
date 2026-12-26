/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowTrial
public import GsqgSingular.RecoveryEnergyTwoTime

@[expose] public section

/-!
# The closed-support half of the strict continuation test
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame Scales FrameChain FiniteHistory LayerScale
open Filter
open SmoothStability (Smooth)
open TrialUpdate (Trials Entry phased agrees)
set_option maxRecDepth 4096
open RecoveryEnergy (coord)
open RecoveryEnergy.Geometry (Time Confined)

variable {α b first B S c C : ℝ} {hα : 1 < α} {hu : α < 2}
    {n : ℕ} {W : ℕ → Schauder.Window} {z : Trials W α b first c C}
    {y : ℕ → Stage b}

theorem Tight.confined (h : Tight hα hu B S n z y) (hf : 0 < first)
    (t : Time b) (ht : t.val ≤ S) : Confined hα hu B n z y t := by
  intro j hj x hx hs
  have htime : t.val ∈ Icc 0 S := ⟨t.property.1,ht⟩
  cases j with
  | zero =>
    change |(coord (1,0) first x).1| < (π+1)/first ∧
      |(coord (1,0) first x).2| < 1/8
    have he : coord (1,0) first x = first⁻¹ • x := by
      change first⁻¹ • transpose (1,0) x = _
      simp [transpose_apply,dot,J_apply]
    have hx' : |x.1| ≤ π := abs_le.mpr ⟨hx.1.1,hx.2.1⟩
    rw [he,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,
      abs_of_pos (inv_pos.mpr hf),← div_eq_inv_mul,inv_mul_lt_iff₀ hf]
    exact ⟨div_lt_div_of_pos_right (by linarith only [hx']) hf,
      (h.1 _ htime _ hx hs).trans_eq (by ring)⟩
  | succ i => exact h.2 _ htime i hj x hx hs

variable {τ c₀ K D : ℝ} {d : WaveBounds}

set_option maxHeartbeats 500000 in
theorem trial_confined (ha : 1 < α) (hu : α < 2) (hD : 0 ≤ D)
    (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (hk : 8 ≤ K) (hk' : 1 ≤ K*d.lo) (hcK : C ≤ K) (P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {W : ℕ → Schauder.Window} {first : ℝ} {n : ℕ}
      (B : ℝ) (z : Trials W α b first c C)
      {s : Trials W α b first c C → Wave → Smooth → Prop}
      {r : ℕ → Trials W α b first c C → Stage b → Wave → Smooth → Prop}
      (o : ℕ → Entry (Trials W α b first c C) b),
      0 < first → first ≤ 1 → L b 0 ^ (-P) ≤ first^α →
      laws d α b c C τ c₀ → phased W s r d α c C τ c₀ n o → agrees n o z → Starts n z →
      let y := fun i => (o i).y z
      let f := fun i => ((o i).wave z).f
      Confined ha hu B n z y ⟨0,left_mem_Icc.mpr (T_pos _).le⟩ ∧
      ∀ S ≤ T b, physical ha hu n B z S →
        ∀ (m : ℝ) (V : ℕ → Path), RecoveryEnergy.Bounds ha hu B S D m n z y V →
        Locals ha hu B S c₀ K n z y f → ∀ t : Time b, t.val ≤ S → Confined ha hu B n z y t := by
  filter_upwards [trial_support ha hu hD hd hc hC hτ hτ' h₀ h₀' hk hk' hcK P] with b h
  intro W first n B z s r o hf hf' hfa hchain ho hz hstart y f
  obtain ⟨hinit,hstep⟩ := h B z o hf hf' hfa hchain ho hz hstart
  refine ⟨hinit.confined hf _ le_rfl,?_⟩
  intro S hs hp m V hB hlocal t ht
  exact (hstep S hs hp m V hB hlocal).confined hf t ht

end GsqgSingular.OldFlow
end
