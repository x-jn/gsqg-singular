/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowApplication
public import GsqgSingular.OldFlowForcing
public import GsqgSingular.OldFlowCost

@[expose] public section

/-!
# Confinement for the exterior velocity and the physical flow map
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame TorusFlow

variable {T S a b l Q q C f K r w d m t E : ℝ} {M D : ℝ → Mat}
  {F : Frame T M} {G : Frame T D} {s ν k u : ℝ → ℝ}
  {x y : Point} {U V : Velocity}

def Inside (F : Frame T M) (w l a t : ℝ) (y : Point) : Prop :=
  (t ≤ a → |(F.B w t y).1| + |(F.B w t y).2| ≤ target l) ∧
  (a ≤ t → |(F.B w t y).1| < l^6 ∧ |(F.B w t y).2| < (l⁻¹)^37)

def Supports (F : Frame T M) (w l a b : ℝ) (U : Velocity) (k : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ ⦃t x y m⦄, Reach U k 0 x t y m → t ≤ b → normE x / k 0 + m ≤ C → Inside F w l a t y

theorem supports
    (hF : FrameBounds F G a l Q C f K s ν) (hs : Range K l Q q T)
    (hm : Margins K C l Q) (hc : C ≤ K) (hk : 8 ≤ K) (hb : b ∈ Icc 0 T)
    (hw : 0 < w) (hd : 0 < d) (hsep : 2*d/w ≤ separation l)
    (hu : ∀ r ∈ Ioo 0 (min a b), U r 0 = 0)
    (hU : ∀ r ∈ Ioo 0 (min a b), ContinuousOn (fderiv ℝ (U r)) (centre F w r))
    (he : ∀ r ∈ Ioo 0 (min a b), ∀ z ∈ centre F w r, EarlyDerivative F U w r K Q z)
    (hv : LateVelocity F U w a b l K f s ν u) :
    Supports F w l a b U (G.δ d) (allowance l) :=
  fun _ _ _ _ h ht hbudget =>
    physical_confinement hF hs hm hc hk hb hw hd hsep hu hU he hv h ht hbudget

theorem Supports.exterior (h : Supports F w l a b U k (allowance l))
    (hc : 0 ≤ E) (hf : ∀ r ∈ Icc 0 b, ∀ z, PV.radius (V r z-U r z) ≤ k r*E)
    (hb : b*E ≤ allowance l/2) :
    Supports F w l a b V k (allowance l/2) := by
  intro t x y m hp ht hm
  have hs := hp.change_velocity (U := U) hc
    (fun _ hr z => hf _ (Icc_subset_Icc_right ht hr) z)
  exact h hs ht (by linarith only [hm,hb,mul_le_mul_of_nonneg_right ht hc])

theorem Supports.actual (h : Supports F w l a b U k (allowance l))
    (hV : Regular S V) (t : Icc 0 S) (ht : t.val ≤ b)
    (hc : 0 ≤ E) (hf : ∀ r ∈ Icc 0 b, ∀ z, PV.radius (V r z-U r z) ≤ k r*E)
    (hb : b*E ≤ allowance l/2) (hx : normE x / k 0 ≤ allowance l/2) :
    Inside F w l a t (TorusFlow.flow hV ⟨0,left_mem_Icc.mpr hV.positive.le⟩ t x) := by
  have hp := Reach.flow hV t hc (U := U) (k := k)
    (fun _ hr z => hf _ (Icc_subset_Icc_right ht hr) z) x
  exact h hp ht (by linarith only [hx,hb,mul_le_mul_of_nonneg_right ht hc])

/-- The full prefix lies in the late rectangle, with a strict margin
even at an early endpoint. -/
theorem Inside.rectangle (h : Inside F w l a t y) (hm : Margins K C l Q) (hl : 1 < l) :
    |(F.B w t y).1| < l^6 ∧ |(F.B w t y).2| < (l⁻¹)^37 := by
  rcases le_total t a with hta|hat
  · have hi := inv_le_one_of_one_le₀ hl.le
    have hp := inv_pos.mpr (zero_lt_one.trans hl)
    have hs : target l < (l⁻¹)^38 := by
      linarith only [hm.late,show 0 < target l from exp_pos _]
    have hh := hs.trans_le ((pow_le_one₀ hp.le hi).trans (one_le_pow₀ hl.le (n := 6)))
    have hv := hs.trans_le (pow_le_pow_of_le_one hp.le hi (by decide : 37 ≤ 38))
    exact ⟨lt_of_le_of_lt ((le_add_of_nonneg_right (abs_nonneg _)).trans (h.1 hta)) hh,
      lt_of_le_of_lt ((le_add_of_nonneg_left (abs_nonneg _)).trans (h.1 hta)) hv⟩
  · exact h.2 hat

/-- A short displacement at the terminal time is billed as one jump.
This permits estimates on a neighbourhood of an actual transported set. -/
theorem Supports.terminal (h : Supports F w l a b U k (allowance l))
    (hV : Regular S V) (t : Icc 0 S) (ht : t.val ≤ b)
    (hc : 0 ≤ E) (hf : ∀ r ∈ Icc 0 b, ∀ z, PV.radius (V r z-U r z) ≤ k r*E)
    (hb : b*E ≤ allowance l/2) (hk : 0 < k t)
    (hx : normE x / k 0 + normE (y - TorusFlow.flow hV
      ⟨0,left_mem_Icc.mpr hV.positive.le⟩ t x) / k t ≤ allowance l/2) :
    Inside F w l a t y := by
  have hp := Reach.flow hV t hc (U := U) (k := k)
    (fun _ hr z => hf _ (Icc_subset_Icc_right ht hr) z) x
  exact h (hp.trans (Reach.jump_exact hk)) ht
    (by linarith only [hx,hb,mul_le_mul_of_nonneg_right ht hc])

/-- A bound for the true unforced transport, for any solution whose
remainder is bounded relative to the next width. -/
theorem Supports.solves {α : ℝ} {g : Field} {θ : Path}
    (h : Supports F w l a b U k (allowance l))
    (hV : Solves α g S θ V) (t : Icc 0 S) (ht : t.val ≤ b)
    (hc : 0 ≤ E) (hf : ∀ r ∈ Icc 0 b, ∀ z, PV.radius (V r z-U r z) ≤ k r*E)
    (hb : b*E ≤ allowance l/2) (hx : PV.radius x / k 0 ≤ allowance l/2) :
    Inside F w l a t (TorusFlow.flow (of_solves hV)
      ⟨0,left_mem_Icc.mpr (of_solves hV).positive.le⟩ t x) :=
  h.actual (of_solves hV) t ht hc hf hb hx

end GsqgSingular.OldFlow
end
