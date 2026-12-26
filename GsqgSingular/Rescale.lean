/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Rescale.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Spec
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Change of time and amplitude for gSQG

This proves the symmetry following `in:main` and the lifetime identity
in `co:scaling`. It works directly with the two Fourier coefficients of
the velocity. The argument includes the equations at the closed endpoints.
No local existence theorem or finiteness of the original lifetime is used.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace GsqgSingular.Rescale

variable {α a S : ℝ} {f : Field} {θ : Path} {u : Velocity}

theorem fourier_smul (a : ℝ) (f : Field) (k : Mode) :
    fourier (a • f) k = (a : ℂ) * fourier f k := by
  simp only [fourier, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    mul_assoc, integral_const_mul, Complex.real_smul]
  ring

theorem velocity_smul {v : Point → Point} (a : ℝ) (hv : VelocityLaw α f v) :
    VelocityLaw α (a • f) (a • v) := by
  intro k
  change fourier (a • fun x => (v x).1) k = _ ∧ fourier (a • fun x => (v x).2) k = _
  rw [fourier_smul, fourier_smul, fourier_smul, (hv k).1, (hv k).2]
  constructor <;> ring

theorem maps_interval (ha : 0 < a) (S : ℝ) :
    MapsTo (fun t => a * t) (Icc 0 (S / a)) (Icc 0 S) := by
  intro t ht
  exact ⟨mul_nonneg ha.le ht.1, by simpa only [mul_comm] using (le_div_iff₀ ha).mp ht.2⟩

/-- Both transport terms acquire two factors of `a`. The chain rule is
taken within the transformed interval, with no extension past an endpoint. -/
theorem solves (ha : 0 < a) (h : Solves α f S θ u) :
    Solves α (a • f) (S / a) (fun t => a • θ (a * t)) (fun t => a • u (a * t)) := by
  have hm := maps_interval ha S
  let g : ℝ × Point → ℝ × Point := fun p => (a * p.1, p.2)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  have hmap : MapsTo g (Icc 0 (S / a) ×ˢ univ) (Icc 0 S ×ˢ univ) :=
    fun _ hp => ⟨hm hp.1, mem_univ _⟩
  refine ⟨div_pos h.positive ha, by simp only [mul_zero, h.initial],
    (h.smooth.comp hg.contDiffOn hmap).const_smul a,
    (h.velocitySmooth.comp hg.contDiffOn hmap).const_smul a, ?_, ?_,
    fun _ ht => velocity_smul a (h.law _ (hm ht)), ?_⟩
  · intro t ht x k
    simp only [Pi.smul_apply, h.periodic _ (hm ht) x k]
  · intro t ht x k
    simp only [Pi.smul_apply, h.velocityPeriodic _ (hm ht) x k]
  · intro t ht x
    have ht' : HasDerivWithinAt (fun r : ℝ => a * r) a (Icc 0 (S / a)) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt
    have hd := ((h.transport _ (hm ht) x).comp t ht' hm).const_mul a
    have he (v : Point) :
        fderiv ℝ (a • θ (a * t)) x v = a * fderiv ℝ (θ (a * t)) x v := by
      rw [fderiv_const_smul_field]
      rfl
    rw [he, Pi.smul_apply, map_smul, smul_eq_mul]
    rw [show -(a * (a * fderiv ℝ (θ (a * t)) x (u (a * t) x))) =
        a * (-(fderiv ℝ (θ (a * t)) x (u (a * t) x)) * a) by ring]
    exact hd

theorem solves_inverse (ha : 0 < a) (h : Solves α (a • f) S θ u) :
    Solves α f (S * a) (fun t => a⁻¹ • θ (a⁻¹ * t)) (fun t => a⁻¹ • u (a⁻¹ * t)) := by
  simpa only [inv_smul_smul₀ ha.ne', div_inv_eq_mul] using solves (inv_pos.mpr ha) h

/-- The changed scalar and velocity solve the equation exactly when the original pair does. -/
theorem solves_iff (ha : 0 < a) :
    Solves α (a • f) (S / a) (fun t => a • θ (a * t)) (fun t => a • u (a * t)) ↔
      Solves α f S θ u := by
  refine ⟨fun h => ?_, solves ha⟩
  simpa only [div_mul_cancel₀ _ ha.ne', mul_inv_cancel_left₀ ha.ne',
    inv_smul_smul₀ ha.ne'] using solves_inverse ha h

theorem existsThrough_iff (ha : 0 < a) :
    ExistsThrough α (a • f) S ↔ ExistsThrough α f (S * a) := by
  constructor
  · rintro ⟨ψ, v, h⟩
    exact ⟨_, _, solves_inverse ha h⟩
  · rintro ⟨ψ, v, h⟩
    exact ⟨_, _, by simpa only [mul_div_cancel_right₀ _ ha.ne'] using solves ha h⟩

/-- The supremum change also preserves infinite lifetimes. -/
theorem lifetime_smul (ha : 0 < a) (α : ℝ) (f : Field) :
    lifetime α (a • f) = lifetime α f / ENNReal.ofReal a := by
  have h0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have ht : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
  apply le_antisymm
  · refine (ENNReal.le_div_iff_mul_le (.inl h0) (.inl ht)).mpr ?_
    simp only [lifetime, ENNReal.iSup_mul]
    refine iSup_le fun S => iSup_le fun h => ?_
    have h' := (existsThrough_iff ha).mp h
    rw [mul_comm, ← ENNReal.ofReal_mul ha.le, mul_comm a]
    exact le_iSup₂_of_le (S * a) h' le_rfl
  · simp only [lifetime, ENNReal.iSup_div]
    refine iSup_le fun S => iSup_le fun h => ?_
    rw [← ENNReal.ofReal_div_of_pos ha]
    obtain ⟨ψ, v, h⟩ := h
    exact le_iSup₂_of_le (S / a) ⟨_, _, solves ha h⟩ le_rfl

/-- Taking scale `T / P` realizes any specified positive lifetime `P`. -/
theorem lifetime_prescribed {T P : ℝ} (hT : 0 < T) (hP : 0 < P)
    (h : lifetime α f = ENNReal.ofReal T) :
    lifetime α ((T / P) • f) = ENNReal.ofReal P := by
  have ha := div_pos hT hP
  rw [lifetime_smul ha, h, ← ENNReal.ofReal_div_of_pos ha,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ hT.ne']

/-- Exact comparison of positive cutoffs before and after scaling. -/
theorem before_iff (ha : 0 < a) :
    ENNReal.ofReal S < lifetime α (a • f) ↔ ENNReal.ofReal (S * a) < lifetime α f := by
  rw [lifetime_smul ha, ENNReal.lt_div_iff_mul_lt
    (.inl (ENNReal.ofReal_pos.mpr ha).ne') (.inl ENNReal.ofReal_ne_top),
    mul_comm S, ENNReal.ofReal_mul ha.le, mul_comm]

/-- The maximal path and its velocity transform together. The uniqueness
argument compares only the parts of the functions on the closed interval. -/
theorem maximal (ha : 0 < a) (h : Maximal α f θ u) :
    Maximal α (a • f) (fun t => a • θ (a * t)) (fun t => a • u (a * t)) := by
  constructor
  · rw [lifetime_smul ha]
    exact ENNReal.div_pos h.positive.ne' ENNReal.ofReal_ne_top
  · intro S hS hlt
    have hsol := h.solves _ (mul_pos hS ha) ((before_iff ha).mp hlt)
    simpa only [mul_div_cancel_right₀ _ ha.ne'] using solves ha hsol
  · intro S hex
    exact (before_iff ha).mpr (h.extendible _ ((existsThrough_iff ha).mp hex))
  · intro S ψ v hψ
    obtain ⟨hθ, hu⟩ := h.unique _ _ _ (solves_inverse ha hψ)
    have hmap : MapsTo (fun t => a * t) (Icc 0 S) (Icc 0 (S * a)) := by
      simpa only [mul_div_cancel_right₀ _ ha.ne'] using maps_interval ha (S * a)
    constructor
    · intro t ht
      simpa only [inv_mul_cancel_left₀ ha.ne', smul_inv_smul₀ ha.ne'] using
        congrArg (a • ·) (hθ (hmap ht))
    · intro t ht
      simpa only [inv_mul_cancel_left₀ ha.ne', smul_inv_smul₀ ha.ne'] using
        congrArg (a • ·) (hu (hmap ht))

/-- A bijection on the spaces of closed solutions, retaining both components.
Although the representatives are total functions, the transport laws here
impose no conditions outside their respective time intervals. -/
def closedEquiv (ha : 0 < a) (α S : ℝ) (f : Field) :
    {p : Path × Velocity // Solves α f S p.1 p.2} ≃
      {p : Path × Velocity // Solves α (a • f) (S / a) p.1 p.2} where
  toFun p := ⟨(fun t => a • p.val.1 (a * t), fun t => a • p.val.2 (a * t)), solves ha p.property⟩
  invFun p :=
    ⟨(fun t => a⁻¹ • p.val.1 (a⁻¹ * t), fun t => a⁻¹ • p.val.2 (a⁻¹ * t)), by
      simpa only [div_mul_cancel₀ _ ha.ne'] using solves_inverse ha p.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> funext t <;> simp only [mul_inv_cancel_left₀ ha.ne',
      inv_smul_smul₀ ha.ne']
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> funext t <;> simp only [inv_mul_cancel_left₀ ha.ne',
      smul_inv_smul₀ ha.ne']

theorem maximal_iff (ha : 0 < a) :
    Maximal α (a • f) (fun t => a • θ (a * t)) (fun t => a • u (a * t)) ↔
      Maximal α f θ u := by
  refine ⟨fun h => ?_, maximal ha⟩
  simpa only [mul_inv_cancel_left₀ ha.ne', inv_smul_smul₀ ha.ne'] using
    maximal (inv_pos.mpr ha) h

end GsqgSingular.Rescale
