/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSlice
public import GsqgSingular.PropagatorSmooth

@[expose] public section

/-!
# Reality, inversion and smoothness of a strip slice

The horizontal inverse recovers the zero coefficient as well. The
smoothness assertion uses lifts at a single fixed scale, without a
limit of changing frequency supports.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Horizontal.VerticalJet
open Horizontal (value)
open Horizontal.Capped (Grid phase phase_norm phase_period phase_product
  integral_phase_zero integral_phase_ne_zero)
open scoped ContDiff ComplexConjugate

variable {ε K x y α : ℝ} {φ : ℝ → ℝ} {M a b : ℕ} {G : Grid}
    {A : ℤ → Jet (domain ε) M}

theorem slice_period (G : Grid) (A : ℤ → Jet (domain ε) M) (x y : ℝ) :
    slice G A (x+G.period) y = slice G A x y :=
  tsum_congr fun j => by rw [phase_period]

theorem slice_real (G : Grid) (h : ∀ j, A (-j) = barJet (A j)) (x y : ℝ) :
    ((slice G A x y).re:ℂ) = slice G A x y := by
  apply Complex.conj_eq_iff_re.mp
  rw [slice,Complex.conj_tsum]
  refine (tsum_congr fun j => ?_).trans ((Equiv.neg ℤ).tsum_eq
    (fun j => phase G j x * value 0 (A j) y))
  simp only [Equiv.neg_apply,h,value_bar,map_mul,phase,Grid.freq_neg,neg_mul,
    Complex.ofReal_neg,← Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I,mul_neg]

theorem slice_odd (G : Grid) (h : ∀ j, value 0 (A (-j)) (-y) = -value 0 (A j) y) (x : ℝ) :
    slice G A (-x) (-y) = -slice G A x y := by
  rw [slice,slice,← (Equiv.neg ℤ).tsum_eq,← tsum_neg]
  exact tsum_congr fun j => by simp [phase,h]

theorem CutAt.invert (h : CutAt G K A) (j : ℤ) (y : ℝ) :
    (∫ x in G.cell, phase G (-j) x * slice G A x y) =
      (G.period:ℂ) * value 0 (A j) y := by
  let F := fun (n : ℤ) x => phase G (n-j) x * value 0 (A n) y
  have hi (n : ℤ) : IntegrableOn (F n) G.cell := by
    have hc : Continuous (F n) := by unfold F phase; fun_prop
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have he (x : ℝ) : phase G (-j) x * slice G A x y = ∑ n ∈ bandLabels G K, F n x := by
    rw [h.sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [←mul_assoc,phase_product]
  simp_rw [he]
  rw [integral_finsetSum _ (fun n _ => hi n), Finset.sum_eq_single j]
  · simp only [F,sub_self,integral_mul_const,integral_phase_zero]
  · intro n _ hnj
    unfold F
    rw [integral_mul_const,integral_phase_ne_zero G (sub_ne_zero.mpr hnj),zero_mul]
  · intro hj
    simp [F,h.outside j hj,value,rep_zero]

theorem CutAt.mean_zero (h : CutAt G K A) (h₀ : A 0 = 0) (y : ℝ) :
    (∫ x in G.cell, slice G A x y) = 0 := by
  simpa [phase,h₀,value,rep_zero] using h.invert 0 y

theorem CutAt.real_horizontal (h : CutAt G K A) (a : ℕ) (y : ℝ) :
    iteratedDeriv a (fun t => (slice G A t y).re) =
      fun x => (mixedSlice G A a 0 x y).re := by
  induction a with
  | zero => simp [mixedSlice_zero]
  | succ a ih =>
    funext x
    rw [iteratedDeriv_succ,ih]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (h.horizontal a 0 x y)).deriv

theorem CutAt.real_iterated (h : CutAt G K A) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (a : ℕ) (hb : b ≤ M) (x : ℝ) (hy : y ∈ domain ε) :
    iteratedDerivWithin b (fun y => iteratedDeriv a (fun t => (slice G A t y).re) x)
      (domain ε) y = (mixedSlice G A a b x y).re := by
  simp_rw [h.real_horizontal]
  induction b generalizing y with
  | zero => simp
  | succ b ih =>
    rw [iteratedDerivWithin_succ]
    have hd := (domain_geometry hε hε').2
    have hh : HasDerivWithinAt (fun t => (mixedSlice G A a b x t).re)
        (mixedSlice G A a (b+1) x y).re (domain ε) y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ (h.vertical hε hε' a hb x hy)
    exact (hh.congr_of_mem (fun _ ht => ih (by omega) ht) hy).derivWithin (hd _ hy)

theorem CutAt.smooth (h : CutAt G K A) (w : StripProfile α ε φ)
    (hs : ∀ j, w.SmoothGraph (w.embed M (A j))) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => slice G A z.1 z.2) (univ ×ˢ domain ε) := by
  simp_rw [h.sum]
  refine ContDiffOn.sum fun j _ => ContDiffOn.mul ?_ ?_
  · have hh : ContDiff ℝ ∞ (phase G j) := by
      have hc : ContDiff ℝ ∞ (fun x : ℝ => G.freq j * x) := contDiff_const.mul contDiff_id
      exact ((Complex.ofRealCLM.contDiff.comp hc).mul contDiff_const).cexp
    exact (hh.comp contDiff_fst).contDiffOn
  · exact (w.smooth_value (u := A j) rfl (hs j)).comp contDiffOn_snd (fun _ hu => hu.2)

theorem CutAt.real_smooth (h : CutAt G K A) (w : StripProfile α ε φ)
    (hs : ∀ j, w.SmoothGraph (w.embed M (A j))) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (slice G A z.1 z.2).re) (univ ×ˢ domain ε) :=
  Complex.reCLM.contDiff.comp_contDiffOn (h.smooth w hs)

end GsqgSingular.WeightedStep

