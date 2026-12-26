module

public import GsqgSingular.PropagatorFrozen
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-! # The autonomous group and the exact split exponential formula

The generator in ev:frozen is constant in time. Characterizing its
fundamental solution by differentiation also identifies the backward
part of the integral without a separate time reversal argument.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b s t : ℝ} {F : ℝ → E} (B : E →L[ℝ] E)

/-- The operator exponential with both time arguments unrestricted. -/
theorem fundamental_exp (a b : ℝ) :
    Fundamental (fun _ => B) a b (fun t s => exp ((t - s) • B)) := by
  refine ⟨continuousOn_const,fun u _ => ?_,?_⟩
  · rw [sub_self,zero_smul,exp_zero]
    rfl
  intro u _ t _
  have h := (hasDerivAt_exp_smul_const' B (t - u)).scomp t ((hasDerivAt_id' t).sub_const u)
  rw [one_smul] at h
  exact h.hasDerivWithinAt

theorem flow_const (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    flow (continuousOn_const (s := Icc a b) (c := B)) s t = exp ((t - s) • B) :=
  (fundamental_exp B a b).unique (fundamental continuousOn_const) hs ht

/-- Both signs and endpoint limits of ev:frozen, stated directly with
the exponential group. -/
theorem frozen_exp (P : E →L[ℝ] E) (hF : IntervalIntegrable F volume a b)
    (ht : t ∈ Icc a b) :
    frozen (continuousOn_const (s := Icc a b) (c := B)) P hF t =
      (∫ r in a..t, exp ((t - r) • B) (F r - P (F r))) -
      ∫ r in t..b, exp ((t - r) • B) (P (F r)) := by
  have hab := ht.1.trans ht.2
  rw [frozen_eq _ P hF ht]
  congr 1
  · apply intervalIntegral.integral_congr
    intro r hr
    exact DFunLike.congr_fun (flow_const B (uIcc_subset_Icc (left_mem_Icc.mpr hab) ht hr) ht) _
  · apply intervalIntegral.integral_congr
    intro r hr
    exact DFunLike.congr_fun (flow_const B (uIcc_subset_Icc ht (right_mem_Icc.mpr hab) hr) ht) _

end GsqgSingular.Propagator
