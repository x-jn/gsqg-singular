/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartInputs
public import GsqgSingular.CarrierPrincipalShell
public import GsqgSingular.CarrierPrincipalOrder

@[expose] public section

/-!
# The initial first harmonics in both moving time intervals
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1250000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open Carrier Carrier.Principal
open StripTimes PacketBudget Filter

variable {α ε R J e δ θ K W Ω U μ ω : ℝ} {m p i : ℕ}
    {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ} {G : Grid} {P : Moving}

/-- The first bound pays for either principal wave on I, and the second
one pays for either wave and its reference error on J. -/
def MainCaps (m : ℕ) (W Ω U Q J : ℝ) : Prop :=
  4 * W * (2 * exp Ω * 2^m) ≤ Q ∧ 4 * W * (2 * exp Ω * 2^m * (1+U)) ≤ J

theorem main_caps (m : ℕ) (W Ω U : ℝ) : ∀ᶠ l : ℝ in atTop,
    MainCaps m W Ω U (q l) (nextScale l^2) := by
  filter_upwards [tendsto_q.eventually_ge_atTop (4 * W * (2 * exp Ω * 2^m)),
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_next).eventually_ge_atTop
      (4 * W * (2 * exp Ω * 2^m * (1+U)))] with l h h'
  exact ⟨h,h'⟩

theorem principal_inputs (G : Grid) (K : ℝ) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (h : Margins P R J e δ θ) (hW : 1 ≤ W) (hf : P.f ≤ Ω)
    (hc : MainCaps m W Ω U P.Q J)
    (hQ : 1 ≤ P.Q) (hR : P.Q^(i+1) ≤ R) (hδ : P.Q^(-(1/4):ℝ) ≤ δ)
    (s : Solution α ε ω μ φ f p Z)
    {u : Jet (domain ε) m} {V : C(P.Time,Jet (domain ε) m)}
    (hV : InTime P i u V) (hu : ‖u‖ ≤ U) (hz : value 0 u = Z 1 1) :
    PrincipalSizes P W R J δ (ell G (ENNReal.ofReal K) P.W h₀ hε V)
      (primitive G (ENNReal.ofReal K) P.W h₀ hε V)
      (Lift.Allowance.shellPath P G K m s.regular 1) := by
  have hU := (norm_nonneg _).trans hu
  have hW₀ := zero_le_one.trans hW
  have hQ₀ := pow_nonneg P.Qpos.le i
  let x := 2 * exp Ω * 2^m
  have hx : 0 ≤ x := by unfold x; positivity
  have pay : W * (x * P.Q^i) ≤ R/4 := by
    refine (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr ?_
    refine le_trans ?_ hR
    rw [pow_succ']
    exact (show W * (x * P.Q^i) * 4 = (4*W*x) * P.Q^i by ring).trans_le
      (mul_le_mul_of_nonneg_right hc.1 hQ₀)
  have pay' : W * (x * (1+U)) ≤ J/4 :=
    (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
      ((show W * (x * (1+U)) * 4 = 4 * W * (x * (1+U)) by ring).trans_le hc.2)
  have he (t : P.Time) (ht : (t:ℝ) ∈ P.I) : ‖V t‖ ≤ P.Q^i * P.allowance t := by
    rw [P.allowance_early ht.2]
    exact hV.1 t ht
  have hl (t : P.Time) (ht : (t:ℝ) ∈ P.J) : ‖V t‖ ≤ (1+U) * P.allowance t := by
    rw [P.allowance_late ht.1]
    exact hV.late hQ hu t ht
  have hn : 0 ≤ 1+U := by positivity
  have mass {v : P.Paths G K (domain ε) m}
      (hi : P.sliceMass P.I v ≤ x * P.Q^i) (hj : P.sliceMass P.J v ≤ x * (1+U)) :
      ‖v‖ ≤ R := by
    have hi' := (le_mul_of_one_le_left (mul_nonneg hx hQ₀) hW).trans pay
    have hj' := (le_mul_of_one_le_left (mul_nonneg hx hn) hW).trans pay'
    exact (P.workMass_compare _).1.trans
      ((add_le_add (hi.trans hi') (hj.trans hj')).trans (by linarith only [h.nested,h.early.pos]))
  have hi := slice_bound h₀ hε G P V (κ := K) hf hQ₀ he
  have hj := slice_bound h₀ hε G P V (κ := K) hf hn hl
  refine ⟨mass hi hj,mass (slice_primitive h₀ hε G P V hf hQ₀ he)
    (slice_primitive h₀ hε G P V hf hn hl),
    (mul_le_mul_of_nonneg_left hi hW₀).trans pay,
    (mul_le_mul_of_nonneg_left hj hW₀).trans pay',?_⟩
  have hx' : W*x ≤ J :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hx (le_add_of_nonneg_right hU)) hW₀).trans
      (pay'.trans (by linarith only [h.late.pos]))
  rw [← reference_shell P G K h₀ hε s hz]
  refine (mul_le_mul_of_nonneg_left (hV.late_error h₀ hε G K hf) hW₀).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hx' hδ (Real.rpow_pos_of_pos P.Qpos _).le h.late.pos.le

theorem lowered_inputs (G : Grid) (K : ℝ) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (h : Margins P R J e δ θ) (hW : 1 ≤ W) (hf : P.f ≤ Ω)
    (hc : MainCaps m W Ω U P.Q J)
    (hQ : 1 ≤ P.Q) (hR : P.Q^(i+1) ≤ R) (hδ : P.Q^(-(1/4):ℝ) ≤ δ)
    (s : Solution α ε ω μ φ f p Z)
    {u : Jet (domain ε) (m+1)} {V : C(P.Time,Jet (domain ε) (m+1))}
    (hV : InTime P i u V) (hu : ‖u‖ ≤ U) (hz : value 0 u = Z 1 1) :
    let v := down (show 0+m ≤ m+1 by omega) V
    PrincipalSizes P W R J δ (ell G (ENNReal.ofReal K) P.W h₀ hε v)
      (primitive G (ENNReal.ofReal K) P.W h₀ hε v)
      (Lift.Allowance.shellPath P G K m s.regular 1) := by
  have h' : 0+m ≤ m+1 := by omega
  exact principal_inputs G K h₀ hε h hW hf hc hQ hR hδ s
    (hV.lower h') ((norm_shiftLinear_le _ _ h' u).trans hu) ((down_value h' u).trans hz)

end GsqgSingular.LateStart
