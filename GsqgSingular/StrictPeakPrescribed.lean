/- The rescaling of the velocity adapts Jianuo Xu, StripLimitMain.lean.
   CC BY 4.0. The scaled solution keeps the strict maximum and its flatness. -/
module

public import GsqgSingular.StrictPeakLimit

@[expose] public section

/-! # Strict and flat maxima for any prescribed positive lifetime -/

noncomputable section
open Set
namespace GsqgSingular.StrictPeak

open StripLimit

variable {α S T : ℝ} {f : Field} {χ : Path} {v : Velocity}
  {z : Field} {M : ℝ} {A B : ℝ → ℝ}

/-- All assertions are for one maximal solution. The speed estimate includes
the chosen terminal velocity. The strict maximum is preterminal. -/
structure Prescribed (α T : ℝ) (f : Field) (χ : Path) (v : Velocity) (M : ℝ) : Prop where
  blowup : BlowupAt α T f
  even : Function.Even f
  peak : Peak f
  maximal : Maximal α f χ v
  diverges : Diverges α χ T
  strict : During T χ
  flat : FlatMaximum T χ
  value : ∀ t ∈ Ico 0 T, χ t 0 = f 0
  velocity : ∀ t ∈ Icc 0 T, Function.Odd (v t) ∧ (∀ x, ‖v t x‖ ≤ M) ∧
    speedSqMean (v t) ≤ 2 * M ^ 2

theorem Prescribed.eq_iff (h : Prescribed α T f χ v M) (t : ℝ)
    (ht : t ∈ Ico 0 T) (x : Point) : χ t x = χ t 0 ↔ x ∈ range lattice := by
  refine h.strict.eq_iff (α := α) (f := f) (v := v) (fun s hs => ?_) ht x
  exact h.maximal.solves _ hs.1 (((ENNReal.ofReal_lt_ofReal_iff h.blowup.2.1).mpr hs.2).trans_eq
    h.blowup.2.2.1.symm)

theorem Outcome.prescribed (o : Outcome α S f χ v z M A B) (hp : 0 < T) :
    Prescribed α T ((S / T) • f) (fun t => (S / T) • χ (S / T * t))
      (fun t => (S / T) • v (S / T * t)) (S / T * M) := by
  have hS := o.blowup.2.1
  let a := S / T
  have ha : 0 < a := div_pos hS hp
  have he : a * T = S := div_mul_cancel₀ _ hp.ne'
  have hs (s : ℝ) (h : s ∈ Ioo 0 S) := o.maximal.solves s h.1
    (((ENNReal.ofReal_lt_ofReal_iff hS).mpr h.2).trans_eq o.blowup.2.2.1.symm)
  refine ⟨o.blowup.rescale hp,fun x => congrArg (a * ·) (o.even x),o.peak.smul ha,
    Rescale.maximal ha o.maximal,?_,o.strict.scale ha he,scale_flat o.flat ha he hs,
    fun t ht => congrArg (a * ·) (o.value _ (time_mem ha he ht)),?_⟩
  · have hdiv := (DatumScale.diverges_iff ha α χ S).mpr o.diverges
    rwa [show S / a = T from div_div_cancel₀ hS.ne'] at hdiv
  intro t ht
  have ht' : a * t ∈ Icc 0 S :=
    ⟨mul_nonneg ha.le ht.1,(mul_le_mul_of_nonneg_left ht.2 ha.le).trans_eq he⟩
  have hb : ∀ x, ‖(a • v (a*t)) x‖ ≤ a*M := by
    intro x
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (o.velocity.2.2.2.2.1 _ ht' x) ha.le
  have hc : Continuous (v (a*t)) :=
    o.velocity.1.comp_continuous (f := fun x => (a*t,x)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht',trivial⟩)
  refine ⟨?_,hb,SmoothTrace.speed_le (hc.const_smul a) hb⟩
  intro x
  change a • v (a*t) (-x) = -(a • v (a*t) x)
  rw [(o.symmetry _ ht').2 x,smul_neg]

theorem Singularity.prescribed (h : Singularity α S) (hp : 0 < T) :
    ∃ f χ v M, Prescribed α T f χ v M := by
  obtain ⟨_,_,_,_,_,_,_,o⟩ := h
  exact ⟨_,_,_,_,o.prescribed hp⟩

end GsqgSingular.StrictPeak
