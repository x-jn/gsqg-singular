/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyFinitePiece

@[expose] public section

/-!
# Transport growth and consequences of small H⁶ error

This includes the actual unforced scalar equation as the special case
with no exterior velocity. All estimates use the unnormalized cell
integrals and one term per mixed derivative.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy
open UniformDecay FourierDeriv LocalComparison

variable {δ α a H S t s : ℝ} {q : Path} {X : Velocity} {f : Field} {d : ℝ → ℝ}

theorem jet_zero (δ : ℝ) (w : Word) : jet δ w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [jet, ih]
    funext x
    simp [step]

theorem size_zero (δ : ℝ) : size δ 0 = 0 := by
  simp [size, energy, jet_zero, mass]

theorem physical_mass (hf : FinReg 6 f) (δ : ℝ) :
    energy δ f = ∑ w ∈ indices 6, (δ ^ w.length) ^ 2 / δ ^ 2 * mass (jet 1 w f) := by
  rw [energy_eq]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [piece, hf.scale δ (indices_length hw), mass_smul]
  ring

theorem embedding_finite_reg (hf : FinReg 6 f) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    SupBound δ 4 f (16 * size δ f) := by
  have h := Mollifier.approx hf
  intro w hw x
  exact le_of_tendsto_of_tendsto
    (((h.scaled δ (w := w) (by omega)).2.tendsto_at x).abs)
    ((h.size_limit δ).const_mul 16)
    (Eventually.of_forall fun l => embedding (h.uniform.1 l) hδ h₁ w hw x)

theorem derivative_bound (hf : FinReg 6 f) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    {w : Word} (hw : w.length ≤ 4) (x : Point) :
    |jet 1 w f x| ≤ 16 * size δ f / δ ^ w.length := by
  have h := embedding_finite_reg hf hδ h₁ w hw x
  rw [hf.scale (w := w) δ (by omega), Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (pow_pos hδ _)] at h
  exact (le_div_iff₀' (pow_pos hδ _)).mpr h

theorem exterior_derivative (hc : ContDiff ℝ ∞ (X t)) (hp : Periodic (X t))
    (δ : ℝ) (i : Bool) (w : Word) (x : Point) :
    jet δ w (exterior δ (X t) i) x =
      δ ^ w.length / δ * jet 1 w (fun y => proj i (X t y)) x := by
  let F : Field := fun y => proj i (X t y)
  have hf : SmoothPeriodic F :=
    ⟨(proj i).contDiff.comp hc, fun y k => congrArg (proj i) (hp y k)⟩
  change jet δ w (δ⁻¹ • F) x = δ ^ w.length / δ * jet 1 w F x
  rw [jet_smul hf, jet_scale hf]
  simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

theorem transport_growth (hα : 1 < α) (hu : α < 2) (ha : 0 ≤ a)
    (hH : 0 ≤ H) (hq : Regular S q) (ht : t ∈ Ioo 0 S)
    (hd : HasDerivAt d s t) (hδ : 0 < d t) (h₁ : d t ≤ 1)
    (hv : ContDiff ℝ ∞ (X t) ∧ Periodic (X t) ∧ divergence (X t) = 0)
    (hm : ∀ i, Margin (d t) (exterior (d t) (X t) i) (q t) H)
    (htr : ∀ x, time S q t x + fderiv ℝ (q t) x (active α a (X t) (q t) x) = 0) :
    ∃ v, HasDerivAt (fun u => energy (d u) (q u)) v t ∧
      v ≤ 2 * (growth (factor α a (d t)) (Cut.constant α 0) H
        (16 * size (d t) (q t)) 0 + 5 * |s / d t|) * energy (d t) (q t) := by
  have h0 : Regular S 0 :=
    ⟨hq.positive, contDiffOn_const, fun _ _ _ _ => rfl⟩
  have htime : time S 0 = 0 := by
    funext u x
    simp [time]
  have hg := FiniteTime.ClassicalPath.of_regular h0
  rw [htime] at hg
  have hχ : Cut.Valid 0 0 := by
    refine ⟨contDiff_const, fun _ => by simp, fun _ => by simp, fun _ => ?_⟩
    simp
  have hm' (i : Bool) : Margin (d t) (exterior (d t) (X t) i) (q t - (0 : Path) t) H :=
    by simpa only [Pi.zero_apply, sub_zero] using hm i
  have hb : SupBound (d t) 7 0 0 := fun w _ x => by simp [jet_zero]
  have hr : FinReg 6 0 := FinReg.of_smooth ⟨contDiff_const, fun _ _ => rfl⟩ _
  have hs := finite_slope (X := X) (r := 0) (χ := 0) hα hu ha hH le_rfl hq hg ht hd hδ h₁
    hr hχ hv hm' hb htr (fun x => by simp)
  simpa only [Pi.zero_apply, sub_zero, size_zero, mul_zero, zero_mul, add_zero] using hs


/-- The unforced Fourier equation, with no exterior velocity.
This gives a cubic bound for the derivative of the physical H⁶
energy. The estimate holds without a smallness hypothesis. -/
theorem solves_growth {u : Velocity} (hα : 1 < α) (hu : α < 2)
    (h : Solves α f S q u) (ht : t ∈ Ioo 0 S) :
    ∃ v, HasDerivAt (fun r => energy 1 (q r)) v t ∧
      v ≤ (indices 6).card * 4096 * Cut.constant α 0 * size 1 (q t) ^ 3 := by
  have hr : Regular S q := ⟨h.positive,h.smooth,h.periodic⟩
  have ht' := Ioo_subset_Icc_self ht
  have hq := hr.slice ht'
  have he : active α 1 0 (q t) = u t := by
    rw [active, one_smul, zero_add]
    exact FourierUnique.velocity_unique (Synthesis.velocity_smooth hu.le hq).continuous
      (EnergyUnique.velocity_slice h ht').continuous (Synthesis.velocity_periodic _ _)
      (h.velocityPeriodic _ ht') (Synthesis.velocity_law hu.le hq) (h.law _ ht')
  have hv : ContDiff ℝ ∞ (0 : VectorField) ∧ Periodic (0 : VectorField) ∧
      divergence (0 : VectorField) = 0 := by
    refine ⟨contDiff_const, fun _ _ => rfl, ?_⟩
    funext x
    simp [divergence]
  have hm (i : Bool) : Margin 1 (exterior 1 0 i) (q t) 0 := by
    have h₀ : exterior 1 0 i = 0 := by funext x; simp [exterior]
    intro w _ _ x _
    rw [h₀, jet_zero]
    simp
  have htr (x : Point) :
      time S q t x + fderiv ℝ (q t) x (active α 1 0 (q t) x) = 0 := by
    rw [he, time, (h.transport t ht' x).derivWithin (uniqueDiffOn_Icc h.positive t ht')]
    exact neg_add_cancel _
  obtain ⟨v,hv',hv''⟩ := transport_growth (X := 0) (d := fun _ => 1)
    hα hu zero_le_one le_rfl hr ht (hasDerivAt_const t 1) one_pos le_rfl hv hm htr
  refine ⟨v,hv',hv''.trans_eq ?_⟩
  simp only [growth, factor, Real.one_rpow, zero_div, abs_zero, ← size_sq]
  ring

end GsqgSingular.GlobalEnergy
