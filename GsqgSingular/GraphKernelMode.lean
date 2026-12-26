/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Multilinear.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   One free input and total-order weights. -/
module

public import GsqgSingular.GraphKernelStrip
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# A free input in every Taylor coefficient

One input may carry a horizontal weight W. For a fixed frequency tuple
the integral is absolutely convergent even in degree one, where the
product over the other inputs is empty.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace GsqgSingular.GraphKernel
variable {ι : Type*} [Fintype ι] {α c ω y Q W : ℝ} {χ : ℝ → ℝ} {q : ℝ → ℂ}
    {E : Set ℝ} {k A : ι → ℝ} {a : ι → ℝ → ℂ}

/-- Single-frequency displacement, common horizontal phase removed. -/
def delta (ω k y : ℝ) (a : ℝ → ℂ) (z : Point) : ℂ :=
  a y - Complex.exp (Complex.I * (↑(-(ω * k * z.1)) : ℂ)) * a (y-z.2)

/-- Unintegrated density of order card ι in (nl:multi). -/
def modeDensity (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ)
    (ω : ℝ) (k : ι → ℝ) (a : ι → ℝ → ℂ) (y : ℝ) (z : Point) : ℂ :=
  coefficient (Fintype.card ι - 1) α c χ q y z * ∏ i, delta ω (k i) y (a i) z

def mode (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ)
    (ω : ℝ) (k : ι → ℝ) (a : ι → ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ z, modeDensity α c χ q ω k a y z ∂strip

theorem delta_le (ω k y : ℝ) (a : ℝ → ℂ) (z : Point) :
    ‖delta ω k y a z‖ ≤ ‖a y‖ + ‖a (y-z.2)‖ := by
  unfold delta
  refine (norm_sub_le ..).trans_eq ?_
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

theorem modeDensity_measurable (α c ω y : ℝ) (k : ι → ℝ)
    (hχ : Measurable χ) (hq : Continuous q) (ha : ∀ i, Measurable (a i)) :
    Measurable (modeDensity α c χ q ω k a y) := by
  apply (coefficient_measurable _ _ _ _ hχ hq).mul
  apply Finset.measurable_prod
  intro i _
  unfold delta
  fun_prop

/-- The signed profile q may be replaced by any of its derivatives. -/
structure Profile (E : Set ℝ) (q : ℝ → ℂ) (Q : ℝ) : Prop where
  continuous : Continuous q
  bound : ∀ t, ‖q t‖ ≤ Q
  support : ∀ t ∉ E, q t = 0

theorem Profile.nonneg (hq : Profile E q Q) : 0 ≤ Q := (norm_nonneg _).trans (hq.bound 0)

structure Inputs (E : Set ℝ) (ω : ℝ) (k : ι → ℝ) (a : ι → ℝ → ℂ)
    (i : ι) (W : ℝ) (A : ι → ℝ) : Prop where
  measurable : ∀ j, Measurable (a j)
  positive : 1 ≤ W
  nonneg : ∀ j, 0 ≤ A j
  free : ∀ y ∈ E, ∀ z : Point, y-z.2 ∈ E → W * ‖delta ω (k i) y (a i) z‖ ≤ 2 * A i
  rest : ∀ j ≠ i, ∀ y ∈ E, ∀ z : Point, y-z.2 ∈ E →
    ‖delta ω (k j) y (a j) z‖ ≤ 2 * A j * PV.radius z

variable {i : ι}

theorem Inputs.prod_nonneg (h : Inputs E ω k a i W A) : 0 ≤ ∏ j, A j :=
  Finset.prod_nonneg fun j _ => h.nonneg j

/-- Leave the norm of the chosen difference and the local value of the
profile untouched. This also gives a kernel usable in the weighted L² bound. -/
theorem single_input_bound [DecidableEq ι] (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : ∀ r, |χ r| ≤ 1) (q : ℝ → ℂ) (i : ι) (z : Point) (hA : ∀ j, 0 ≤ A j)
    (hrest : ∀ j ≠ i, ‖delta ω (k j) y (a j) z‖ ≤ 2 * A j * PV.radius z) :
    ‖modeDensity α c χ q ω k a y z‖ ≤
      (4*c*8^(Fintype.card ι - 1)*(∏ j ∈ Finset.univ.erase i, A j)) *
        (‖q (y-z.2)‖ * ‖delta ω (k i) y (a i) z‖ * majorant α z) := by
  let s := Finset.univ.erase i
  have hs : s.card = Fintype.card ι - 1 := by simp [s]
  let D j := ‖delta ω (k j) y (a j) z‖
  have hp : (∏ j ∈ s, D j) ≤ (∏ j ∈ s, 2 * A j) * PV.radius z ^ (Fintype.card ι - 1) := by
    refine (Finset.prod_le_prod₀ (fun j _ => show 0 ≤ D j from norm_nonneg _)
      (fun j hj => hrest j (Finset.mem_erase.mp hj).1)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, hs]
  have hrest' : 0 ≤ ∏ j ∈ s, 2 * A j :=
    Finset.prod_nonneg fun j _ => mul_nonneg (by norm_num) (hA j)
  rw [modeDensity, norm_mul, norm_prod,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i : i ∈ (Finset.univ : Finset ι))]
  let K := coefficient (Fintype.card ι - 1) α c χ q y z
  calc
    _ ≤ ‖K‖ * (((∏ j ∈ s, 2 * A j) * PV.radius z ^ (Fintype.card ι - 1)) * D i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (norm_nonneg _)
    _ = (‖K‖ * PV.radius z ^ (Fintype.card ι - 1)) * ((∏ j ∈ s, 2*A j) * D i) := by ring
    _ ≤ (‖q (y-z.2)‖ * (4 * c * 4^(Fintype.card ι - 1) * majorant α z)) *
        ((∏ j ∈ s, 2*A j) * D i) :=
      mul_le_mul_of_nonneg_right (coefficient_bound _ q ha hb hc hχ y z)
        (mul_nonneg hrest' (norm_nonneg _))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hs,
        show (8:ℝ)^(Fintype.card ι - 1) = 4^(Fintype.card ι - 1) * 2^(Fintype.card ι - 1)
          by rw [← mul_pow]; norm_num]
      unfold D s
      ring

theorem Profile.coefficient_zero (h : Profile E q Q) (m : ℕ) (α c : ℝ) (χ : ℝ → ℝ)
    {z : Point} (hz : y-z.2 ∉ E) : coefficient m α c χ q y z = 0 := by
  simp [coefficient, h.support _ hz]

/-- Pointwise (nl:free), retaining all horizontal weights at one input. -/
theorem modeDensity_bound (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : ∀ r, |χ r| ≤ 1) (hq : Profile E q Q) (h : Inputs E ω k a i W A)
    (hy : y ∈ E) (z : Point) :
    W * ‖modeDensity α c χ q ω k a y z‖ ≤
      c * Q * 8 ^ Fintype.card ι * (∏ j, A j) * majorant α z := by
  classical
  have hQ := hq.nonneg
  have hW : 0 ≤ W := zero_le_one.trans h.positive
  have hm := majorant_nonneg α z
  by_cases hz : y-z.2 ∈ E
  · let C := 4*c*8^(Fintype.card ι - 1)*(∏ j ∈ Finset.univ.erase i, A j)
    have hC : 0 ≤ C := mul_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => h.nonneg j)
    have H := single_input_bound ha hb hc hχ q i z h.nonneg
      (fun j hj => h.rest j hj y hy z hz)
    have hn : Fintype.card ι - 1 + 1 = Fintype.card ι :=
      Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)
    calc
      _ ≤ W * (C * (‖q (y-z.2)‖ * ‖delta ω (k i) y (a i) z‖ * majorant α z)) :=
        mul_le_mul_of_nonneg_left H hW
      _ = C * (‖q (y-z.2)‖ * (W * ‖delta ω (k i) y (a i) z‖) * majorant α z) := by ring
      _ ≤ C * (Q * (2 * A i) * majorant α z) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul (hq.bound _) (h.free y hy z hz)
            (by positivity) hQ) hm) hC
      _ = _ := by
        have he : (8:ℝ)^Fintype.card ι = 8^(Fintype.card ι - 1) * 8 :=
          (congrArg ((8:ℝ) ^ ·) hn.symm).trans (pow_succ _ _)
        unfold C
        rw [he, ← Finset.prod_erase_mul _ A (Finset.mem_univ i)]
        ring
  · have hp := h.prod_nonneg
    rw [modeDensity, hq.coefficient_zero _ _ _ _ hz, zero_mul, norm_zero, mul_zero]
    positivity

theorem modeDensity_integrable (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Profile E q Q) (h : Inputs E ω k a i W A) (hy : y ∈ E) :
    Integrable (modeDensity α c χ q ω k a y) strip := by
  refine ((majorant_integrable ha hb 3).const_mul (c * Q * 8 ^ Fintype.card ι * (∏ j, A j))).mono'
    (modeDensity_measurable α c ω y k hχ hq.continuous h.measurable).aestronglyMeasurable ?_
  exact Eventually.of_forall fun z => (le_mul_of_one_le_left (norm_nonneg _) h.positive).trans
    (modeDensity_bound ha hb hc hχb hq h hy z)

theorem mode_bound (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχm : Measurable χ) (hχ : ∀ r, |χ r| ≤ 1) (hq : Profile E q Q) (h : Inputs E ω k a i W A)
    (hy : y ∈ E) :
    W * ‖mode α c χ q ω k a y‖ ≤
      c * Q * 8 ^ Fintype.card ι * (∏ j, A j) * ∫ z, majorant α z ∂strip := by
  have hw : 0 < W := zero_lt_one.trans_le h.positive
  have hi := modeDensity_integrable ha hb hc hχm hχ hq h hy
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hw.le).trans ?_
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono (hi.norm.const_mul _) ((majorant_integrable ha hb 3).const_mul _)
    (modeDensity_bound ha hb hc hχ hq h hy)

/-- The difference of the two modes is a mode with the difference
of multipliers. The two integrals on the left are both convergent. -/
theorem mode_sub (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    {ψ : ℝ → ℝ} (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hψ : Measurable ψ) (hψb : ∀ r, |ψ r| ≤ 1)
    (hq : Profile E q Q) (h : Inputs E ω k a i W A) {y : ℝ} (hy : y ∈ E) :
    mode α c χ q ω k a y - mode α c ψ q ω k a y =
      mode α c (fun r => χ r - ψ r) q ω k a y := by
  rw [mode, mode, mode, ← integral_sub (modeDensity_integrable ha hb hc hχ hχb hq h hy)
    (modeDensity_integrable ha hb hc hψ hψb hq h hy)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z = 0
  · simp [modeDensity, coefficient, hz]
  simp only [modeDensity, coefficient, ite_eq_right hz]
  push_cast
  ring

/-- Abstract cutoff comparison with a profile-independent horizontal tail.
For a finite cutoff take R=d/2 and ψ r = ρ(r/d). -/
theorem mode_cutoff_error (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (hψb : ∀ r, ψ r ∈ Icc (0:ℝ) 1)
    {R : ℝ} (hR : 0 < R) (hsame : ∀ r, |r| ≤ R → ψ r = 1)
    (hq : Profile E q Q) (h : Inputs E ω k a i W A) (hy : y ∈ E) :
    W * ‖mode α c ψ q ω k a y - mode α c (fun _ => 1) q ω k a y‖ ≤
      c * Q * 8 ^ Fintype.card ι * (∏ j, A j) * (6 * tailMass α R) := by
  let η : ℝ → ℝ := fun r => ψ r - 1
  have hψ' : ∀ r, |ψ r| ≤ 1 := fun r => by rw [abs_of_nonneg (hψb r).1]; exact (hψb r).2
  have hη : ∀ r, |η r| ≤ 1 := fun r => abs_le.mpr
    ⟨by unfold η; linarith [(hψb r).1], by unfold η; linarith [(hψb r).2]⟩
  have hw : 0 < W := zero_lt_one.trans_le h.positive
  have hQ := hq.nonneg
  have hp := h.prod_nonneg
  have ht : Integrable (fun z : Point => tail α R z.1) strip := (tail_mass ha hR).1.comp_fst _
  rw [mode_sub ha hb hc hψ hψ' measurable_const (by simp) hq h hy, mode,
    ← Real.norm_of_nonneg hw.le, ← norm_smul, ← integral_smul,
    ← integral_tail ha hR, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (ht.const_mul _) (Eventually.of_forall fun z => ?_)
  rw [norm_smul, Real.norm_of_nonneg hw.le]
  change W * ‖modeDensity α c η q ω k a y z‖ ≤ _
  by_cases hz : |z.1| ≤ R
  · have ht' : 0 ≤ tail α R z.1 := Real.rpow_nonneg (le_max_of_le_left hR.le) _
    simp only [modeDensity, coefficient, η, hsame _ hz, sub_self, zero_mul,
      Complex.ofReal_zero, mul_zero, neg_zero, zero_div, ite_self, norm_zero]
    positivity
  · exact (modeDensity_bound ha hb hc hη hq h hy z).trans
      (mul_le_mul_of_nonneg_left
        (majorant_le_tail ha hR ((not_le.mp hz).le.trans (abs_first_le_radius ..))) (by positivity))

/-- A per-z bound with no height dependence, used only at zeros of the
profile, where the second input arguments can cross a support endpoint. -/
theorem Inputs.prod_bound (h : Inputs E ω k a i W A) (hy : y ∈ E) (z : Point)
    (hz : y-z.2 ∈ E) :
    ‖∏ j, delta ω (k j) y (a j) z‖ ≤ ∏ j, 2 * A j * max 1 (PV.radius z) := by
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  have h₀ := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (h.nonneg j)
  by_cases he : j = i
  · subst j
    exact ((le_mul_of_one_le_left (norm_nonneg _) h.positive).trans (h.free y hy z hz)).trans
      (le_mul_of_one_le_right h₀ (le_max_left _ _))
  exact (h.rest j he y hy z hz).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) h₀)

theorem modeDensity_continuousOn (α c : ℝ) (χ : ℝ → ℝ)
    (hq : Profile E q Q) (h : Inputs E ω k a i W A)
    (hcont : ∀ j, ContinuousOn (a j) E) (z : Point) :
    ContinuousOn (fun y => modeDensity α c χ q ω k a y z) E := by
  intro y hy
  let K u := coefficient (Fintype.card ι - 1) α c χ q u z
  have ht : Tendsto K (𝓝[E] y) (𝓝 (K y)) :=
    (coefficient_continuous _ α c χ hq.continuous z).continuousWithinAt
  change Tendsto (fun u => modeDensity α c χ q ω k a u z) (𝓝[E] y)
    (𝓝 (modeDensity α c χ q ω k a y z))
  have hs (u : ℝ) (hne : K u ≠ 0) : u-z.2 ∈ E := by
    by_contra hu
    exact hne (hq.coefficient_zero _ _ _ _ hu)
  by_cases hz : K y = 0
  · have he : modeDensity α c χ q ω k a y z = 0 := by
      change K y * _ = _
      rw [hz, zero_mul]
    rw [he]
    let d := ∏ j, 2 * A j * max 1 (PV.radius z)
    refine squeeze_zero_norm' (a := fun u => ‖K u‖ * d) ?_ ?_
    · refine eventually_nhdsWithin_of_forall fun u hu => ?_
      rw [modeDensity, norm_mul]
      by_cases hn : K u = 0
      · change ‖K u‖ * _ ≤ ‖K u‖ * d
        simp [hn]
      exact mul_le_mul_of_nonneg_left (h.prod_bound hu z (hs u hn)) (norm_nonneg _)
    · simpa only [hz, norm_zero, zero_mul] using ht.norm.mul_const d
  have hshift : Tendsto (fun u => u - z.2) (𝓝[E] y) (𝓝[E] (y - z.2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_sub_right _).continuousWithinAt, ?_⟩
    filter_upwards [ht.eventually_ne hz] with u hu using hs u hu
  refine ht.mul (tendsto_finsetProd _ (fun j _ => ?_))
  have h₁ := (hcont j y hy).tendsto
  have h₂ := (hcont j _ (hs y hz)).tendsto.comp hshift
  exact h₁.sub (tendsto_const_nhds.mul h₂)

/-- The coefficient is continuous on each closed component, with no
restriction on the off-band extension of its inputs. -/
theorem mode_continuousOn (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Profile E q Q) (h : Inputs E ω k a i W A)
    (hcont : ∀ j, ContinuousOn (a j) E) :
    ContinuousOn (mode α c χ q ω k a) E := by
  exact continuousOn_of_dominated (F := modeDensity α c χ q ω k a)
    (fun _ hy => (modeDensity_integrable ha hb hc hχ hχb hq h hy).aestronglyMeasurable)
    (fun _ hy => Eventually.of_forall fun z =>
      (le_mul_of_one_le_left (norm_nonneg _) h.positive).trans (modeDensity_bound ha hb hc hχb hq h hy z))
    ((majorant_integrable ha hb 3).const_mul _)
    (Eventually.of_forall (modeDensity_continuousOn α c χ hq h hcont))

end GsqgSingular.GraphKernel
