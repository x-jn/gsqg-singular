/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/EnergyUnique.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Lifetime
public import GsqgSingular.FourierDeriv
public import GsqgSingular.Parseval
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The difference energy on the angular torus

The L² argument of `ou:local` (i) and (ii). The divergence cancellation is
an exact identity of integrals over the cell. The time derivative is obtained
under the integral on the interior, with continuity on both time faces.
-/

noncomputable section

open GsqgSingular.FourierDeriv MeasureTheory Set Filter
open scoped ContDiff Real Topology

namespace GsqgSingular.EnergyUnique

variable {α S t : ℝ} {f g : Field} {θ ψ : Path} {u v : Velocity}

/-- Every periodic C¹ vector field has zero integrated divergence. -/
theorem integral_divergence {w : Point → Point} (hw : ContDiff ℝ 1 w) (hp : Periodic w) :
    (∫ x in cell, divergence w x) = 0 := by
  have h₁ : Periodic (fun x => (w x).1) := fun x k => congrArg Prod.fst (hp x k)
  have h₂ : Periodic (fun x => (w x).2) := fun x k => congrArg Prod.snd (hp x k)
  have hz : fourier (divergence w) 0 = 0 := by
    unfold divergence
    rw [fourier_add (derivative_continuous hw.fst _) (derivative_continuous hw.snd _),
      fourier_fst hw.fst h₁, fourier_snd hw.snd h₂]
    simp
  rw [FourierUnique.fourier_zero, Complex.ofReal_eq_zero, mean] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

theorem gradient_components (F : Point →L[ℝ] ℝ) (z : Point) :
    F z = z.1 * F (1,0) + z.2 * F (0,1) := by
  have h : z.1 • ((1,0) : Point) + z.2 • ((0,1) : Point) = z := by
    ext <;> simp
  nth_rw 1 [← h]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem product_diff {a b : Field} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (x e : Point) :
    fderiv ℝ (fun z => a z ^ 2 * b z) x e =
      a x ^ 2 * fderiv ℝ b x e + b x * (2 * a x * fderiv ℝ a x e) := by
  have h := (((ha.differentiable (by simp) x).hasFDerivAt.pow 2).mul
    (hb.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ ((fun z => a z ^ 2) * b) x e = _
  rw [h]
  change a x ^ 2 * fderiv ℝ b x e +
    b x * (((2 : ℕ) • a x ^ (2 - 1)) * fderiv ℝ a x e) = _
  simp [two_mul]

/-- Skew symmetry of transport at order zero. -/
theorem transport_cancellation {w : Point → Point} (hf : ContDiff ℝ 1 f) (hpf : Periodic f)
    (hw : ContDiff ℝ 1 w) (hp : Periodic w) (hd : divergence w = 0) :
    (∫ x in cell, 2 * f x * fderiv ℝ f x (w x)) = 0 := by
  let W := fun x => (f x ^ 2 * (w x).1, f x ^ 2 * (w x).2)
  have hc : ContDiff ℝ 1 W :=
    ((hf.pow 2).mul hw.fst).prodMk ((hf.pow 2).mul hw.snd)
  have hw' : Periodic W := by intro x k; simp only [W, hpf x k, hp x k]
  rw [← integral_divergence hc hw']
  apply integral_congr_ae
  filter_upwards with x
  have hz := congrFun hd x
  change fderiv ℝ (fun z => (w z).1) x (1,0) +
    fderiv ℝ (fun z => (w z).2) x (0,1) = 0 at hz
  unfold divergence W
  rw [product_diff hf hw.fst, product_diff hf hw.snd, gradient_components _ (w x)]
  linarith only [congrArg (fun y => f x ^ 2 * y) hz]

/-- An integral on the fixed cell whose integrand is jointly continuous on
the closed cylinder is continuous up to the time faces. -/
theorem continuous_integral {F : Path}
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 S ×ˢ cell)) :
    ContinuousOn (fun t => ∫ x in cell, F t x) (Icc 0 S) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod Gradient.cell_compact).exists_bound_of_continuousOn hc
  refine continuousOn_of_dominated (bound := fun _ => B) ?_ ?_
    (integrableOn_const Gradient.cell_compact.measure_lt_top.ne) ?_
  · intro t ht
    exact (ContinuousOn.uncurry_left t ht hc).aestronglyMeasurable Gradient.cell_compact.measurableSet
  · intro t ht
    filter_upwards [ae_restrict_mem Gradient.cell_compact.measurableSet] with x hx
    exact hB (t,x) ⟨ht,hx⟩
  · filter_upwards [ae_restrict_mem Gradient.cell_compact.measurableSet] with x hx
    exact hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,hx⟩)

/-- A direct differentiation-under-the-integral lemma for the same cylinder. -/
theorem deriv_integral {F D : Path}
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 S ×ˢ cell))
    (hd : ContinuousOn (Function.uncurry D) (Icc 0 S ×ˢ cell))
    (h : ∀ s ∈ Ioo 0 S, ∀ x ∈ cell, HasDerivAt (fun r => F r x) (D s x) s)
    (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun r => ∫ x in cell, F r x) (∫ x in cell, D t x) t := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod Gradient.cell_compact).exists_bound_of_continuousOn hd
  have hmem := Ioo_subset_Icc_self ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => B) (Ioo_mem_nhds ht.1 ht.2) ?_
    ((ContinuousOn.uncurry_left t hmem hc).integrableOn_compact Gradient.cell_compact)
    ((ContinuousOn.uncurry_left t hmem hd).aestronglyMeasurable Gradient.cell_compact.measurableSet)
    ?_ (integrableOn_const Gradient.cell_compact.measure_lt_top.ne) ?_).2
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (ContinuousOn.uncurry_left s hs hc).aestronglyMeasurable Gradient.cell_compact.measurableSet
  · filter_upwards [ae_restrict_mem Gradient.cell_compact.measurableSet] with x hx
    exact fun s hs => hB (s,x) ⟨Ioo_subset_Icc_self hs,hx⟩
  · filter_upwards [ae_restrict_mem Gradient.cell_compact.measurableSet] with x hx
    exact fun s hs => h s hs x hx

/-- Physical L² difference without a normalization, as used on both sides
of the energy estimate. -/
def energy (a b : Field) : ℝ := ∫ x in cell, (a x - b x)^2

def density (θ ψ : Path) (u v : Velocity) (t : ℝ) (x : Point) : ℝ :=
  2 * (θ t x - ψ t x) * (-(fderiv ℝ (θ t) x (u t x)) + fderiv ℝ (ψ t) x (v t x))

theorem energy_continuous (h : Solves α f S θ u) (k : Solves α g S ψ v) :
    ContinuousOn (fun t => energy (θ t) (ψ t)) (Icc 0 S) := by
  refine continuous_integral (F := fun t x => (θ t x - ψ t x)^2) ?_
  exact ((h.smooth.continuousOn.sub k.smooth.continuousOn).pow 2).mono
    (prod_mono_right (subset_univ _))

theorem density_continuous (h : Solves α f S θ u) (k : Solves α g S ψ v) :
    ContinuousOn (Function.uncurry (density θ ψ u v)) (Icc 0 S ×ˢ cell) := by
  have h₁ := (Gradient.continuousOn_spatial _ h.smooth).clm_apply h.velocitySmooth.continuousOn
  have h₂ := (Gradient.continuousOn_spatial _ k.smooth).clm_apply k.velocitySmooth.continuousOn
  exact (((continuousOn_const (c := (2 : ℝ))).mul
    (h.smooth.continuousOn.sub k.smooth.continuousOn)).mul
      (h₁.neg.add h₂)).mono (prod_mono_right (subset_univ _))

theorem energy_derivative (h : Solves α f S θ u) (k : Solves α g S ψ v)
    (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun r => energy (θ r) (ψ r)) (∫ x in cell, density θ ψ u v t x) t := by
  refine deriv_integral (F := fun t x => (θ t x - ψ t x)^2)
    (((h.smooth.continuousOn.sub k.smooth.continuousOn).pow 2).mono
      (prod_mono_right (subset_univ _))) (density_continuous h k) ?_ ht
  intro s hs x _
  have h1 := (h.transport s (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have h2 := (k.transport s (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  exact ((h1.sub h2).pow 2).congr_deriv (by simp [density, sub_eq_add_neg])

theorem velocity_slice (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) :
    ContDiff ℝ 1 (u t) :=
  (h.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)).of_le (by simp)

/-- Once transport has been integrated out, only the velocity difference
acting on the reference gradient remains. -/
theorem difference_identity (h : Solves α f S θ u) (k : Solves α g S ψ v)
    (ht : t ∈ Icc 0 S) :
    (∫ x in cell, density θ ψ u v t x) =
      ∫ x in cell, 2 * (θ t x - ψ t x) * fderiv ℝ (θ t) x (v t x - u t x) := by
  let d := θ t - ψ t
  have hθ := Lifetime.slice h ht
  have hψ := Lifetime.slice k ht
  have hd : ContDiff ℝ 1 d := (hθ.1.sub hψ.1).of_le (by simp)
  have hp : Periodic d := by
    intro x p
    simp only [d, Pi.sub_apply, hθ.2 x p, hψ.2 x p]
  have hv := velocity_slice k ht
  have hz := transport_cancellation hd hp hv (k.velocityPeriodic t ht) (solution_divergence_free k ht)
  have hi : IntegrableOn (fun x => 2 * d x * fderiv ℝ d x (v t x)) cell :=
    ((continuous_const.mul hd.continuous).mul
      ((hd.continuous_fderiv (by simp)).clm_apply hv.continuous)).continuousOn.integrableOn_compact
        Gradient.cell_compact
  have hi' : IntegrableOn (density θ ψ u v t) cell :=
    (ContinuousOn.uncurry_left t ht (density_continuous h k)).integrableOn_compact
      Gradient.cell_compact
  rw [← add_zero (∫ x in cell, density θ ψ u v t x), ← hz, ← integral_add hi' hi]
  apply integral_congr_ae
  filter_upwards with x
  unfold d density
  rw [fderiv_sub (hθ.1.differentiable (by simp) x) (hψ.1.differentiable (by simp) x), map_sub]
  change 2 * (θ t x - ψ t x) * (-(fderiv ℝ (θ t) x (u t x)) + fderiv ℝ (ψ t) x (v t x)) +
    2 * (θ t x - ψ t x) * (fderiv ℝ (θ t) x (v t x) - fderiv ℝ (ψ t) x (v t x)) = _
  ring

theorem energy_nonneg (f g : Field) : 0 ≤ energy f g := integral_nonneg fun _ => sq_nonneg _

theorem eq_of_energy_zero (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) (h : energy f g = 0) :
    f = g := by
  have hc : Continuous (fun x => (f x - g x)^2) := (hf.1.continuous.sub hg.1.continuous).pow 2
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (hc.continuousOn.integrableOn_compact Gradient.cell_compact)).mp h
  have heq := Measure.eqOn_of_ae_eq hae hc.continuousOn continuousOn_const
    Gradient.cell_closure_interior.symm.subset
  funext x
  obtain ⟨y, hy, k, rfl⟩ := Quotient.exists_cell x
  rw [hf.2 y k, hg.2 y k]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (heq hy))

end GsqgSingular.EnergyUnique
