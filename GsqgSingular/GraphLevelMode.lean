/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Multilinear.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   The true periodic correction uses global suprema of the inputs
   and a horizontal tail, with no singularity at zero displacement. -/
module

public import GsqgSingular.GraphLevelLoss
public import GsqgSingular.GraphKernelMode

@[expose] public section

/-!
# Periodic correction for each frequency tuple

The vertical jet is only needed on the strip of height three. Truncating
it outside the larger strip of height four makes joint measurability
independent of differentiability away from the observed graph.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology

namespace GsqgSingular.GraphLevel.ErrorMode
open GraphKernel (delta delta_le strip tailMass Profile)

variable {α L δ : ℝ}

structure Period (α L δ : ℝ) : Prop where
  ha : 1 < α
  hb : α < 2
  hd : 0 < δ
  hl : 64 < L
  hs : δ * L = 2 * π

theorem Period.pos (H : Period α L δ) : 0 < L := by linarith [H.hl]

def region := {z : Point | |z.2| < 4}

theorem measurable_region : MeasurableSet region :=
  measurableSet_lt (continuous_abs.measurable.comp measurable_snd) measurable_const

def jet (n : ℕ) (α L δ : ℝ) : Point → ℝ :=
  region.indicator (fun z => iteratedDeriv n (periodError α L δ z.1) z.2)

theorem jet_apply (n : ℕ) (α L δ : ℝ) {z : Point} (hz : |z.2| < 4) :
    jet n α L δ z = iteratedDeriv n (periodError α L δ z.1) z.2 :=
  indicator_of_mem (show z ∈ region from hz) _

theorem jet_measurable (H : Period α L δ) (n : ℕ) : Measurable (jet n α L δ) := by
  induction n with
  | zero =>
    simp only [jet,iteratedDeriv_zero]
    exact (periodError_strip H.ha H.hb H.hd L).measurable.indicator measurable_region
  | succ n ih =>
    let F (h : ℝ) : Point → ℝ := region.indicator
      (fun z => h⁻¹ • (jet n α L δ (z.1,z.2+h) - jet n α L δ z))
    refine measurable_of_tendsto_metrizable' (f := F) (𝓝[≠] (0:ℝ)) ?_ ?_
    · intro h
      have ht := ih.comp (f := fun z : Point => (z.1,z.2+h)) (by fun_prop)
      exact ((measurable_const (a := h⁻¹)).smul (ht.sub ih)).indicator measurable_region
    apply tendsto_pi_nhds.mpr
    intro z
    by_cases hz : z ∈ region
    · have hv : |z.2| < 4 := hz
      have he : ∀ᶠ h : ℝ in 𝓝[≠] 0, |z.2+h| < 4 := by
        have ht : Continuous (fun h : ℝ => |z.2+h|) := by fun_prop
        exact (ht.continuousAt (x := 0)).continuousWithinAt.eventually
          (gt_mem_nhds (by simpa using hv))
      rw [jet_apply _ _ _ _ hv]
      refine (periodError_hasDerivAt H.ha H.hb H.hd H.hl H.hs z.1 hv.le n).tendsto_slope_zero.congr' ?_
      filter_upwards [he] with h hh
      simp only [F, indicator_of_mem hz]
      rw [jet_apply _ _ _ _ (z := (z.1,z.2+h)) hh,
        jet_apply _ _ _ _ hv]
    · simpa only [F,jet,indicator_of_notMem hz] using
        (tendsto_const_nhds (x := (0:ℝ)) (f := 𝓝[≠] (0:ℝ)))

theorem tail_nonneg (α L : ℝ) (z : Point) : 0 ≤ GraphKernel.tail α (L/2) z.1 :=
  Real.rpow_nonneg ((norm_nonneg _).trans (le_max_right _ _)) _

theorem jet_bound (H : Period α L δ) (n : ℕ) (z : Point) :
    |jet n α L δ z| ≤ errorSize α * errorRatio L ^ n * n.factorial * GraphKernel.tail α (L/2) z.1 := by
  by_cases hz : z ∈ region
  · rw [jet_apply n α L δ hz]
    exact periodError_bound H.ha H.hb H.hd H.hl H.hs z.1 (le_of_lt hz) n
  · rw [jet,indicator_of_notMem hz,abs_zero]
    have hc := errorSize_nonneg H.ha H.hb
    have hd := errorRatio_pos H.pos
    have ht := tail_nonneg α L z
    positivity

variable {ι : Type*} [Fintype ι] {ω y W Q : ℝ} {E : Set ℝ}
  {k A : ι → ℝ} {q : ℝ → ℂ} {a : ι → ℝ → ℂ}

/-- The coefficient of the primitive, so its denominator is (n+1)!. -/
def coefficient (n : ℕ) (α L δ : ℝ) (q : ℝ → ℂ) (y : ℝ) (z : Point) : ℂ :=
  -(q (y-z.2) * ((jet n α L δ z) : ℂ)) / ((n+1).factorial : ℂ)

def density (α L δ : ℝ) (q : ℝ → ℂ) (ω : ℝ) (k : ι → ℝ) (a : ι → ℝ → ℂ)
    (y : ℝ) (z : Point) : ℂ :=
  coefficient (Fintype.card ι - 1) α L δ q y z * ∏ i, delta ω (k i) y (a i) z

def mode (α L δ : ℝ) (q : ℝ → ℂ) (ω : ℝ) (k : ι → ℝ) (a : ι → ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ z, density α L δ q ω k a y z ∂strip

/-- No derivative bound on the inputs is needed for the error. -/
structure Bounded (a : ι → ℝ → ℂ) (A : ι → ℝ) : Prop where
  measurable : ∀ i, Measurable (a i)
  bound : ∀ i t, ‖a i t‖ ≤ A i

omit [Fintype ι] in
theorem Bounded.nonneg (B : Bounded a A) (i : ι) : 0 ≤ A i :=
  (norm_nonneg _).trans (B.bound i 0)

omit [Fintype ι] in
theorem Bounded.delta_le (B : Bounded a A) (ω : ℝ) (k : ι → ℝ) (y : ℝ) (z : Point) (i : ι) :
    ‖delta ω (k i) y (a i) z‖ ≤ 2 * A i := by
  rw [two_mul]
  exact (GraphKernel.delta_le ..).trans (add_le_add (B.bound i _) (B.bound i _))

theorem Bounded.prod_bound (B : Bounded a A) (ω : ℝ) (k : ι → ℝ) (y : ℝ) (z : Point) :
    ‖∏ i, delta ω (k i) y (a i) z‖ ≤ 2^Fintype.card ι * ∏ i, A i := by
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => B.delta_le ω k y z i)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem Bounded.prod_weight (B : Bounded a A) (i : ι) (z : Point)
    (hW : W * ‖delta ω (k i) y (a i) z‖ ≤ 2 * A i) :
    W * ‖∏ j, delta ω (k j) y (a j) z‖ ≤ 2^Fintype.card ι * ∏ j, A j := by
  classical
  by_cases hw : 0 ≤ W
  · have he : (2:ℝ)^Fintype.card ι * ∏ j, A j = ∏ j, 2 * A j := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
    rw [norm_prod, he, ← Finset.prod_erase_mul _ _ hi, ← Finset.prod_erase_mul _ (fun j => 2 * A j) hi,
      mul_left_comm]
    exact mul_le_mul
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => B.delta_le ω k y z j))
      hW (mul_nonneg hw (norm_nonneg _))
      (Finset.prod_nonneg fun j _ => mul_nonneg (by norm_num) (B.nonneg j))
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hw) (norm_nonneg _)).trans
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => B.nonneg i))

theorem coefficient_bound (H : Period α L δ) (n : ℕ) (q : ℝ → ℂ) (y : ℝ) (z : Point) :
    ‖coefficient n α L δ q y z‖ ≤
      ‖q (y-z.2)‖ * (errorSize α * errorRatio L ^ n * GraphKernel.tail α (L/2) z.1) := by
  rw [coefficient,norm_div,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  have hp : (n.factorial:ℝ) ≤ ((n+1).factorial:ℝ) :=
    by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have hn : 0 < (n.factorial:ℝ) := by positivity
  have hK := jet_bound H n z
  have hK0 := (abs_nonneg _).trans hK
  calc
    _ ≤ ‖q (y-z.2)‖ * (errorSize α * errorRatio L ^ n * n.factorial * GraphKernel.tail α (L/2) z.1) /
        (n.factorial:ℝ) := by gcongr
    _ = _ := by field_simp

theorem density_measurable (H : Period α L δ) (hq : Continuous q) (ω : ℝ)
    (k : ι → ℝ) (B : Bounded a A) (y : ℝ) : Measurable (density α L δ q ω k a y) := by
  unfold density
  apply Measurable.mul
  · exact ((hq.measurable.comp (f := fun z : Point => y-z.2) (by fun_prop)).mul
      (Complex.measurable_ofReal.comp (jet_measurable H _))).neg.div_const _
  · apply Finset.measurable_prod
    intro i _
    have ha := B.measurable i
    unfold delta
    fun_prop

def size (α L Q : ℝ) (A : ι → ℝ) : ℝ :=
  Q * errorSize α * errorRatio L ^ (Fintype.card ι - 1) * 2^Fintype.card ι * ∏ i, A i

theorem density_of_prod (H : Period α L δ) (hq : Profile E q Q) (hW : 0 ≤ W)
    (z : Point) (hp : W * ‖∏ i, delta ω (k i) y (a i) z‖ ≤
      2^Fintype.card ι * ∏ i, A i) :
    W * ‖density α L δ q ω k a y z‖ ≤ size α L Q A * GraphKernel.tail α (L/2) z.1 := by
  have hc := errorSize_nonneg H.ha H.hb
  have hd := errorRatio_pos H.pos
  have ht := tail_nonneg α L z
  have hQ := hq.nonneg
  rw [density,norm_mul,mul_left_comm]
  refine (mul_le_mul ((coefficient_bound H _ q y z).trans
    (mul_le_mul_of_nonneg_right (hq.bound _) (by positivity))) hp
    (by positivity) (by positivity)).trans_eq ?_
  unfold size
  ring

theorem density_bound (H : Period α L δ) (hq : Profile E q Q)
    (ω : ℝ) (k : ι → ℝ) (B : Bounded a A) (y : ℝ) (z : Point) :
    ‖density α L δ q ω k a y z‖ ≤ size α L Q A * GraphKernel.tail α (L/2) z.1 := by
  simpa only [one_mul] using density_of_prod H hq (W := 1) (by norm_num) z
    (ω := ω) (k := k) (a := a) (y := y) (A := A) (by simpa only [one_mul] using B.prod_bound ω k y z)

theorem density_integrable (H : Period α L δ) (hq : Profile E q Q)
    (ω : ℝ) (k : ι → ℝ) (B : Bounded a A) (y : ℝ) :
    Integrable (density α L δ q ω k a y) strip := by
  have ht : Integrable (fun z : Point => GraphKernel.tail α (L/2) z.1) strip :=
    (GraphKernel.tail_mass H.ha (half_pos H.pos)).1.comp_fst _
  exact (ht.const_mul _).mono' (density_measurable H hq.continuous ω k B y).aestronglyMeasurable
    (Eventually.of_forall (density_bound H hq ω k B y))

/-- One free input can carry the entire horizontal weight. -/
theorem mode_bound (H : Period α L δ) (hq : Profile E q Q) (B : Bounded a A)
    (i : ι) (hW : 0 ≤ W) (hw : ∀ z, W * ‖delta ω (k i) y (a i) z‖ ≤ 2 * A i) :
    W * ‖mode α L δ q ω k a y‖ ≤ size α L Q A * (6 * tailMass α (L/2)) := by
  have ht : Integrable (fun z : Point => GraphKernel.tail α (L/2) z.1) strip :=
    (GraphKernel.tail_mass H.ha (half_pos H.pos)).1.comp_fst _
  have hi := density_integrable H hq ω k B y
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hW).trans ?_
  rw [← GraphKernel.integral_tail H.ha (half_pos H.pos), ← integral_const_mul, ← integral_const_mul]
  exact integral_mono (hi.norm.const_mul _) (ht.const_mul _)
    (fun z => density_of_prod H hq hW z (B.prod_weight i z (hw z)))

/-- Explicit power of the period occurring at order n+1. -/
theorem cost_formula (H : Period α L δ) (n : ℕ) :
    errorRatio L ^ n * (6 * tailMass α (L/2)) =
      (6 * 2 * (1 + 1/(α-1)) / (2:ℝ)^(1-α)) * (2*(32*π + 4))^n * L^(1-α-(n:ℝ)) := by
  unfold errorRatio tailMass
  rw [Real.rpow_sub H.pos, Real.rpow_natCast,
    Real.div_rpow H.pos.le (by norm_num : (0:ℝ) ≤ 2)]
  simp only [div_pow,mul_pow]
  have hp := H.pos
  field_simp

end GsqgSingular.GraphLevel.ErrorMode
