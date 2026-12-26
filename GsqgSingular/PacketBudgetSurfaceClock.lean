/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSurfaceBox
public import GsqgSingular.PacketBudgetMoving

@[expose] public section

/-!
# A common amplitude interval for all prescribed clocks

Only a strictly positive lower endpoint is needed at a fixed scale.
No estimate of the reciprocal of this endpoint enters the work bound.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet StripTimes Set
open LateIteration (Tracked clamp)
open LateGraph (Moving)
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000

variable {F : Type*} [TopologicalSpace F] {P : F → Moving} {I : Set ℝ} [CompactSpace I]
    {G : Grid} {m : ℕ} {l ε K ρ R E L c : ℝ}
    {err : ℝ → ℝ → ℝ → ℝ → ℂ}

def floorAmplitude (R l : ℝ) := start l * Real.exp (-(R * q l^2))

theorem floor_pos (hL : 1 ≤ nextScale l) (hR : 0 < R) :
    0 < floorAmplitude R l ∧ floorAmplitude R l ≤ start l ∧ start l ≤ 1 := by
  have hs : 0 < start l := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  refine ⟨mul_pos hs (Real.exp_pos _),mul_le_of_le_one_right hs.le ?_,?_⟩
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hR.le (sq_nonneg _)))
  · exact Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num : (-78:ℝ) ≤ 0)

theorem clock_surface (D : Moving) {lam B : ℝ → ℝ}
    (h : TimeChange.Evolution D.a (q l) D.S D.f E lam B)
    (hf : D.f ≤ R) (hr : D.r₀ = start l) (hh : D.h ≤ R)
    (hg : c * nextScale l ≤ D.h * D.S) (t : D.Time) :
    (lam t,D.r t) ∈ surfaceBox (floorAmplitude R l) (edge c l) (start l)
      (q l ^ (⌈E⌉₊:ℝ)) (R+1) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (clock_bounds D h hf hr.le hg).2.2 t
  refine ⟨⟨⟨h₁,h₂⟩,⟨?_,h₃⟩⟩,h₄⟩
  change floorAmplitude R l ≤ D.r t
  rw [floorAmplitude,Moving.r,Propagator.amplitude,←hr]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) D.rpos.le
  have ht : -(q l ^ 2) ≤ t.val := by linarith only [(neg_le_abs D.a).trans h.length,t.property.1]
  linarith only [mul_le_mul_of_nonneg_left ht D.growth,
    mul_le_mul_of_nonneg_right hh (sq_nonneg (q l))]

omit [CompactSpace I] in
theorem clamped_amplitude (ha : Continuous fun x => (P x).a)
    (hh : Continuous fun x => (P x).h) (hr : ∀ x, (P x).r₀ = start l) :
    Continuous fun z : F × I => (P z.1).r (clamp I (P z.1) z.2) := by
  have ht : Continuous fun z : F × I => (clamp I (P z.1) z.2 : ℝ) := by
    simp only [clamp,ContinuousMap.coe_mk,coe_projIcc]
    exact (ha.comp continuous_fst).max (continuous_const.min
      (continuous_subtypeVal.comp continuous_snd))
  simp only [Moving.r,Propagator.amplitude,hr]
  exact continuous_const.mul (((hh.comp continuous_fst).mul ht).rexp)

theorem tracked_clock (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hL : 1 ≤ nextScale l) (hR : 0 < R) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (lam B : F → ℝ → ℝ)
    (h : ∀ x, TimeChange.Evolution (P x).a (q l) (P x).S (P x).f E (lam x) (B x))
    (hf : ∀ x, (P x).f ≤ R) (hr : ∀ x, (P x).r₀ = start l)
    (hh : ∀ x, (P x).h ≤ R) (hg : ∀ x, c * nextScale l ≤ (P x).h * (P x).S)
    (ha : Continuous fun x => (P x).a) (hhc : Continuous fun x => (P x).h)
    (hsc : Continuous fun z : F × I => lam z.1 (clamp I (P z.1) z.2))
    (he : ∀ (T : Type) [Nonempty T] (u v : T → ℝ), (∀ t, 0 ≤ u t) → (∀ t, 0 < v t) →
      ((∀ t, v t ≤ edge c l ∧ u t ≤ q l ^ (⌈E⌉₊:ℝ)) ∨
        (∀ t, v t ≤ start l ∧ u t ≤ R+1)) →
      UniformError G m m K ρ ε u v err L)
    (U : ∀ a, (P a).Paths G K (domain ε) m)
    (hu : ∀ (a : F) (t : (P a).Time) x y,
      workValue (U a) x t y = err (lam a t) ((P a).r t) x y) :
    Tracked I U := by
  obtain ⟨hδ,hδ₀,hy⟩ := floor_pos hL hR
  have hX : 0 < edge c l := mul_pos (hδ.trans_le hδ₀) (Real.exp_pos _)
  exact tracked_two_clocks h₀ hε hδ hδ₀ hy hX
    (Real.rpow_pos_of_pos (q_pos l) _).le (le_add_of_nonneg_left hR.le)
    hK hρ hsc (clamped_amplitude ha hhc hr)
    (fun z => clock_surface _ (h z.1) (hf z.1) (hr z.1) (hh z.1) (hg z.1) _)
    he U (fun x t => hu x (clamp I (P x) t))

end GsqgSingular.PacketBudget
