/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Schur.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   The true periodic correction uses the smooth horizontal tail. -/
module

public import GsqgSingular.GraphLevelMode
public import GsqgSingular.GraphKernelSchur

@[expose] public section

/-!
# Weighted L² estimate for the periodic correction
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Real

namespace GsqgSingular.GraphLevel.ErrorMode
open GraphKernel (delta strip tailMass Profile tau)

variable {ι : Type*} [Fintype ι] {α L δ ω Q : ℝ} {q : ℝ → ℂ}
  {E : Set ℝ} {k A : ι → ℝ} {a : ι → ℝ → ℂ}

theorem mode_measurable (H : Period α L δ) (ω : ℝ) (k : ι → ℝ)
    (hq : Continuous q) (ha : ∀ i, Measurable (a i)) :
    Measurable (mode α L δ q ω k a) := by
  unfold mode
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  have hm (n : ℕ) : Measurable (fun p : ℝ × Point => coefficient n α L δ q p.1 p.2) :=
    ((hq.measurable.comp (f := fun p : ℝ × Point => p.1-p.2.2) (by fun_prop)).mul
      (Complex.measurable_ofReal.comp ((jet_measurable H n).comp measurable_snd))).neg.div_const _
  apply (hm _).mul
  apply Finset.measurable_prod
  intro j _
  have h₁ : Measurable (fun p : ℝ × Point => a j (p.1-p.2.2)) :=
    (ha j).comp (f := fun p : ℝ × Point => p.1-p.2.2) (by fun_prop)
  exact ((ha j).comp measurable_fst).sub (Measurable.mul (by fun_prop) h₁)

variable [DecidableEq ι]

def cost (α L : ℝ) (A : ι → ℝ) (i : ι) :=
  errorSize α * errorRatio L ^ (Fintype.card ι - 1) *
    (2 ^ (Fintype.card ι - 1) * ∏ j ∈ Finset.univ.erase i, A j)

theorem single (H : Period α L δ) (q : ℝ → ℂ) (ω : ℝ) (k : ι → ℝ)
    (B : Bounded a A) (i : ι) (y : ℝ) (z : Point) :
    ‖density α L δ q ω k a y z‖ ≤
      cost α L A i * (‖q (y-z.2)‖ * (‖a i y‖ + ‖a i (y-z.2)‖) * GraphKernel.tail α (L/2) z.1) := by
  let s := Finset.univ.erase i
  have hs : s.card = Fintype.card ι - 1 := by simp [s]
  have hp : (∏ j ∈ s, ‖delta ω (k j) y (a j) z‖) ≤
      2 ^ (Fintype.card ι - 1) * ∏ j ∈ s, A j := by
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun j _ => B.delta_le ω k y z j)).trans_eq ?_
    rw [Finset.prod_mul_distrib,Finset.prod_const,hs]
  have hc := errorSize_nonneg H.ha H.hb
  have hd := errorRatio_pos H.pos
  have ht := tail_nonneg α L z
  have hA : 0 ≤ ∏ j ∈ s, A j := Finset.prod_nonneg fun j _ => B.nonneg j
  rw [density,norm_mul,norm_prod,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine (mul_le_mul (coefficient_bound H _ q y z)
    (mul_le_mul hp (GraphKernel.delta_le ..) (norm_nonneg _) (by positivity))
    (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
    (by positivity)).trans_eq ?_
  unfold cost s
  ring

/-- The free difference carries the true weighted L² norm of the input,
without a supremum factor in that slot. -/
theorem mode_tau (H : Period α L δ) (hE : IsCompact E)
    (hq : Profile E q Q) (ω : ℝ) (k : ι → ℝ) (B : Bounded a A) (i : ι) :
    let M := mode α L δ q ω k a
    Integrable (fun y => (√‖q y‖ * ‖M y‖)^2) ∧
      tau q M ≤ 2 * cost α L A i * Q * (6 * tailMass α (L/2)) * tau q (a i) := by
  intro M
  have hw : Integrable (fun z : Point => GraphKernel.tail α (L/2) z.1) strip :=
    (GraphKernel.tail_mass H.ha (half_pos H.pos)).1.comp_fst _
  have hm : Measurable (fun z : Point => GraphKernel.tail α (L/2) z.1) := by unfold GraphKernel.tail; fun_prop
  have hc := errorSize_nonneg H.ha H.hb
  have hd := errorRatio_pos H.pos
  have hA : 0 ≤ ∏ j ∈ Finset.univ.erase i, A j := Finset.prod_nonneg fun j _ => B.nonneg j
  rw [← GraphKernel.integral_tail H.ha (half_pos H.pos)]
  exact GraphKernel.tau_estimate hw hm (tail_nonneg _ _) hE hq (B.measurable i)
    (fun y _ => B.bound i y) (mode_measurable H ω k hq.continuous B.measurable)
    (fun y _ => density_integrable H hq ω k B y) (fun _ _ => rfl)
    (by unfold cost; positivity)
    (fun y _ => Eventually.of_forall (single H q ω k B i y))

end GsqgSingular.GraphLevel.ErrorMode
