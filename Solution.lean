/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Main
public import GsqgSingular.Quantitative

/-! Proof module for the independent comparison. The challenge is never imported. -/

public section
open GsqgSingular

example : LocalTheory (3/2) := localTheory (by norm_num) (by norm_num)

example {f : Field} (h : Datum f) :
    (∃ T, BlowupAt (3/2) T f) ↔ lifetime (3/2) f ≠ ⊤ :=
  finite_iff (by norm_num) (by norm_num) h

example {α T : ℝ} {f : Field} (h : BlowupAt α T f) :
    BlowupAt α 1 (T • f) := by
  simpa using h.rescale zero_lt_one


example : ∀ α : ℝ, 1 < α → α < 2 →
    ∃ (f : Field) (T : ℝ), BlowupAt α T f :=
  GsqgSingular.main

example : ∀ α : ℝ, 1 < α → α < 2 →
    ∀ T : ℝ, 0 < T → ∃ f : Field, BlowupAt α T f :=
  GsqgSingular.prescribed

example : SpatialBreakdownAt (3/2) 1 :=
  spatial_breakdown _ (by norm_num) (by norm_num) _ zero_lt_one

example : WitnessAt (3/2) 1 := witnesses _ (by norm_num) (by norm_num) _ zero_lt_one

example : RegularBreakdownAt (3/2) 1 :=
  regular_breakdown _ (by norm_num) (by norm_num) _ zero_lt_one

example : QuantitativeBreakdownAt (3/2) 1 :=
  quantitative_breakdown _ (by norm_num) (by norm_num) _ zero_lt_one
