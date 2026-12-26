/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyConvolution

@[expose] public section

/-!
# From the physical equations to the scaled error estimate

Only the sum X of the older and younger velocities is used. The
exterior derivative condition in these coordinates is imposed on
δ⁻¹ X, with each derivative carrying one power of δ. The velocity
in the true transport equation uses the original Fourier multiplier.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.GlobalEnergy
open UniformDecay FourierDeriv

abbrev VectorField := Point → Point

def factor (α a δ : ℝ) : ℝ := a * δ ^ (-α)

def exterior (δ : ℝ) (X : VectorField) : Components :=
  fun i x => δ⁻¹ * proj i (X x)

def active (α a : ℝ) (X : VectorField) (q : Field) : VectorField :=
  X + a • Synthesis.velocity α q

def applied (K : Family) (e : Field) : Components := fun i => K i e

/-- Model velocity for K in scaled coordinates. The equation is
written in physical coordinates, so the factor δ appears here. -/
def model (α a δ : ℝ) (X : VectorField) (K : Family) (q G : Field) : VectorField :=
  active α a X q - factor α a δ • physical δ (applied K (q-G))

variable {α a δ : ℝ} {q G p r s : Field} {X : VectorField} {K : Family}

theorem sub_velocity (hu : α ≤ 2) (hq : SmoothPeriodic q) (hG : SmoothPeriodic G) :
    Synthesis.velocity α (q-G) = Synthesis.velocity α q - Synthesis.velocity α G := by
  have h₁ := (Synthesis.velocity_smooth hu hq).continuous
  have h₂ := (Synthesis.velocity_smooth hu hG).continuous
  have h₃ := sub_reg hq hG
  exact FourierUnique.velocity_unique (Synthesis.velocity_smooth hu h₃).continuous (h₁.sub h₂)
    (Synthesis.velocity_periodic _ _)
    (fun x k => congrArg₂ (· - ·) (Synthesis.velocity_periodic α q x k)
      (Synthesis.velocity_periodic α G x k))
    (Synthesis.velocity_law hu h₃)
    (Parseval.velocityLaw_sub hq.1.continuous hG.1.continuous h₁ h₂
      (Synthesis.velocity_law hu hq) (Synthesis.velocity_law hu hG))

theorem scaling_identity (hδ : 0 < δ) (α a : ℝ) :
    δ * factor α a δ * δ ^ (α-1) = a := by
  rw [factor, mul_assoc δ, mul_assoc a, ← Real.rpow_add hδ,
    show -α + (α-1) = -1 by ring, Real.rpow_neg_one]
  field_simp

theorem physical_velocity (hδ : 0 < δ) (hu : α ≤ 2)
    (hq : SmoothPeriodic q) (hG : SmoothPeriodic G) (X : VectorField) (a : ℝ) :
    physical δ (velocity (factor α a δ) (scaled α δ) (exterior δ X) (q-G) G) =
      active α a X q := by
  have h (i : Bool) (x : Point) :
      δ * velocity (factor α a δ) (scaled α δ) (exterior δ X) (q-G) G i x =
        proj i (active α a X q x) := by
    simp only [velocity, exterior, scaled, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sub_velocity hu hq hG, Pi.sub_apply, map_sub, active, map_add, map_smul]
    have h₁ := congrArg (· * proj i (X x)) (mul_inv_cancel₀ hδ.ne')
    have h₂ := congrArg (· * proj i (Synthesis.velocity α q x)) (scaling_identity hδ α a)
    linarith only [h₁,h₂]
  exact funext fun x => Prod.ext (h false x) (h true x)

theorem exterior_reg (hc : ContDiff ℝ ∞ X) (hp : Periodic X) (δ : ℝ) (i : Bool) :
    SmoothPeriodic (exterior δ X i) :=
  ⟨contDiff_const.mul ((proj i).contDiff.comp hc),
    fun x k => by simp only [exterior, hp x k]⟩

theorem active_divergence (hu : α ≤ 2) (hq : SmoothPeriodic q)
    (hc : ContDiff ℝ ∞ X) (hd : divergence X = 0) (a : ℝ) :
    divergence (active α a X q) = 0 := by
  let Y := Synthesis.velocity α q
  have hy : ContDiff ℝ 1 Y := (Synthesis.velocity_smooth hu hq).of_le (by simp)
  have hh := divergence_free hy (Synthesis.velocity_periodic α q) (Synthesis.velocity_law hu hq)
  funext x
  have hx := congrFun hd x
  have hz := congrFun hh x
  change fderiv ℝ (fun y => (X y).1) x (1,0) + fderiv ℝ (fun y => (X y).2) x (0,1) = 0 at hx
  change fderiv ℝ (fun y => (Y y).1) x (1,0) + fderiv ℝ (fun y => (Y y).2) x (0,1) = 0 at hz
  let X₁ := fun y => (X y).1
  let X₂ := fun y => (X y).2
  let Y₁ := fun y => (Y y).1
  let Y₂ := fun y => (Y y).2
  have h₁ : DifferentiableAt ℝ Y₁ x := hy.fst.differentiable (by simp) x
  have h₂ : DifferentiableAt ℝ Y₂ x := hy.snd.differentiable (by simp) x
  change fderiv ℝ (X₁ + a • Y₁) x (1,0) + fderiv ℝ (X₂ + a • Y₂) x (0,1) = 0
  rw [fderiv_add (f := X₁) (hc.fst.differentiable (by simp) x) (h₁.const_smul a),
    fderiv_add (f := X₂) (hc.snd.differentiable (by simp) x) (h₂.const_smul a),
    fderiv_const_smul h₁, fderiv_const_smul h₂]
  change (fderiv ℝ X₁ x (1,0) + a * fderiv ℝ Y₁ x (1,0)) +
    (fderiv ℝ X₂ x (0,1) + a * fderiv ℝ Y₂ x (0,1)) = 0
  unfold X₁ X₂ Y₁ Y₂
  linarith only [hx, congrArg (a * ·) hz]


theorem error_equation (hδ : 0 < δ) (hu : α ≤ 2) (hq : SmoothPeriodic q)
    (hG : SmoothPeriodic G)
    (htr : ∀ x, p x + fderiv ℝ q x (active α a X q x) = 0)
    (hres : ∀ x, s x + fderiv ℝ G x (model α a δ X K q G x) = r x) :
    ErrorEquation δ (factor α a δ) K
      (velocity (factor α a δ) (scaled α δ) (exterior δ X) (q-G) G)
      (q-G) G (p-s) r := by
  let V := velocity (factor α a δ) (scaled α δ) (exterior δ X) (q-G) G
  have heq : physical δ V = active α a X q := physical_velocity hδ hu hq hG X a
  funext x
  have h₁ := htr x
  have h₂ := hres x
  have h₃ := physical_action δ V (q-G) x
  rw [heq, fderiv_sub (hq.1.differentiable (by simp) x)
    (hG.1.differentiable (by simp) x)] at h₃
  change fderiv ℝ q x (active α a X q x) - fderiv ℝ G x (active α a X q x) =
    (V false * step δ false (q-G) + V true * step δ true (q-G)) x at h₃
  have h₄ := physical_action δ (applied K (q-G)) G x
  rw [model, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, smul_eq_mul] at h₂
  simp only [term, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    V, applied] at h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,congrArg (factor α a δ * ·) h₄]

theorem path_sub {S : ℝ} {q G : Path} (hq : Regular S q) (hG : Regular S G) :
    Regular S (q - G) :=
  ⟨hq.positive, hq.smooth.sub hG.smooth, fun _ ht => (sub_reg (hq.slice ht) (hG.slice ht)).2⟩

theorem time_sub {S t : ℝ} {q G : Path} (hq : Regular S q) (hG : Regular S G)
    (ht : t ∈ Ioo 0 S) :
    time S (q-G) t = time S q t - time S G t := by
  have ht' := Ioo_subset_Icc_self ht
  have hi := Icc_mem_nhds ht.1 ht.2
  funext x
  exact (((path_sub hq hG).time_deriv ht' x).hasDerivAt hi).unique
    (((hq.time_deriv ht' x).hasDerivAt hi).sub ((hG.time_deriv ht' x).hasDerivAt hi))


/-- Smooth physical equations on one common interval. The coefficient
ν is aδ⁻ᵅ. The supplied family K is scaled by δ^(α−1). -/
theorem physical_comparison {S t κ C H B : ℝ} {d : ℝ → ℝ} {q G r : Path}
    {X : Velocity} {K : ℝ → Family}
    (hα : 1 < α) (hu : α < 2) (ha : 0 ≤ a) (hC : opConstant α ≤ C)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hq : Regular S q) (hG : Regular S G)
    (hd : ContinuousOn d (Icc 0 S)) (hδ : ∀ t ∈ Icc 0 S, 0 < d t)
    (h₁ : ∀ t ∈ Ioo 0 S, d t ≤ 1)
    (hrc : ContinuousOn (fun t => size (d t) (r t)) (Icc 0 S))
    (hr : ∀ t ∈ Ioo 0 S, SmoothPeriodic (r t))
    (hK : ∀ t ∈ Ioo 0 S, ∀ i, Operator (d t) C (K t i))
    (hv : ∀ t ∈ Ioo 0 S, ContDiff ℝ ∞ (X t) ∧ Periodic (X t) ∧ divergence (X t) = 0)
    (hm : ∀ t ∈ Ioo 0 S, ∀ i, Margin (d t) (exterior (d t) (X t) i) (q t - G t) H)
    (hb : ∀ t ∈ Ioo 0 S, SupBound (d t) 7 (G t) B)
    (htr : ∀ t ∈ Ioo 0 S, ∀ x,
      time S q t x + fderiv ℝ (q t) x (active α a (X t) (q t) x) = 0)
    (hres : ∀ t ∈ Ioo 0 S, ∀ x,
      time S G t x + fderiv ℝ (G t) x (model α a (d t) (X t) (K t) (q t) (G t) x) = r t x)
    (hg : ∀ t ∈ Ioo 0 S, ∃ s, HasDerivAt d s t ∧
      growth (factor α a (d t)) C H 16 B + 5 * |s / d t| ≤ κ)
    (hsmall : (size (d 0) (q 0 - G 0) + ∫ t in (0 : ℝ)..S, size (d t) (r t)) *
      Real.exp (κ * S) < 1) (ht : t ∈ Icc 0 S) :
    size (d t) (q t - G t) ≤ (size (d 0) (q 0 - G 0) +
      ∫ t in (0 : ℝ)..S, size (d t) (r t)) * Real.exp (κ * S) := by
  have hC' := zero_le_two.trans ((opConstant_ge hα).trans hC)
  refine comparison (e := q-G) (G := G) (r := r) (U := fun t => scaled α (d t))
    (K := K) (v := fun t => exterior (d t) (X t)) (ν := fun t => factor α a (d t))
    hC' hH hB hκ (path_sub hq hG) hd hδ h₁ ?_ hrc
    (fun _ h => hG.slice (Ioo_subset_Icc_self h)) hr ?_ hK ?_ hm hb ?_ ?_ hg hsmall ht
  · exact fun s hs => mul_nonneg ha (Real.rpow_nonneg (hδ s (Ioo_subset_Icc_self hs)).le _)
  · exact fun s hs i => (scaled_operator hα hu (hδ s (Ioo_subset_Icc_self hs)) i).mono hC
  · exact fun s hs i => exterior_reg (hv s hs).1 (hv s hs).2.1 _ i
  · intro s hs
    have hs' := Ioo_subset_Icc_self hs
    rw [Pi.sub_apply, physical_velocity (hδ s hs') hu.le (hq.slice hs') (hG.slice hs')]
    exact active_divergence hu.le (hq.slice hs') (hv s hs).1 (hv s hs).2.2 a
  · intro s hs
    have hs' := Ioo_subset_Icc_self hs
    rw [time_sub hq hG hs]
    exact error_equation (hδ s hs') hu.le (hq.slice hs') (hG.slice hs') (htr s hs) (hres s hs)

end GsqgSingular.GlobalEnergy
