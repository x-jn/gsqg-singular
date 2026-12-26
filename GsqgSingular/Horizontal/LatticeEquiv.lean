/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeInput
public import GsqgSingular.Horizontal.LatticeMeasure
public import GsqgSingular.Horizontal.Evaluation

@[expose] public section

/-!
# Comparison with the path space on the first strip measure

The uncapped lattice is isometrically isomorphic to the previously
defined Banach space on the real atomic measure. Removing only the
exponential weight gives a contraction for every cap. Both maps commute
with evaluation and synthesis, with the chosen value at every atom.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W V : Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ}

theorem ae_iff {p : ℝ → Prop} :
    (∀ᵐ k ∂G.measure, p k) ↔ ∀ j, p (G.freq j) := Mixed.ae_atoms_iff

theorem atoms_eq {X : Type*} {f g : ℝ → X} :
    (f =ᵐ[G.measure] g) ↔ ∀ j, f (G.freq j) = g (G.freq j) := ae_iff

theorem weight_top (W : Weights T) (k : ℝ) (v : C(T, Jet E m)) :
    weight W ∞ k v = W.envelope k v := by
  rw [weight_eq, height_top, Weights.envelope_eq]

def removeRadius (W : Weights T) : Weights T :=
  { W with ρ := 0, ρ_nonneg := fun _ => le_rfl }

theorem removeRadius_le (W : Weights T) (K : ℝ≥0∞) (k : ℝ) (v : C(T, Jet E m)) :
    (removeRadius W).envelope k v ≤ weight W K k v := by
  refine (removeRadius W).envelope_le _ _ (weight_nonneg _ _ _ _) fun t => ?_
  refine le_trans ?_ ((atFreq W K k).le_envelope k v t)
  rw [factor_eq]
  apply mul_le_mul_of_nonneg_right _ (A_nonneg (W.ω_pos t).le _ _)
  change Real.exp (0 * |k|) / W.w t ≤ _
  rw [zero_mul]
  exact div_le_div_of_nonneg_right (Real.exp_monotone
    (mul_nonneg (W.ρ_nonneg _) (height_nonneg _ _))) (W.w_pos _).le

def extension (u : Space G K W E m) : ℝ → C(T, Jet E m) :=
  Function.extend G.freq (coeff u) (fun _ => 0)

@[simp] theorem extension_freq (u : Space G K W E m) (j : ℤ) :
    extension u (G.freq j) = coeff u j := G.freq_injective.extend_apply _ _ j

variable (hc : ∀ k (v : C(T, Jet E m)), V.envelope k v ≤ weight W K k v)

include hc in
theorem extension_finite (u : Space G K W E m) : V.Finite G.measure (extension u) := by
  have hs : StronglyMeasurable (extension u) :=
    G.embedding.stronglyMeasurable_extend StronglyMeasurable.of_discrete stronglyMeasurable_const
  refine (Weights.finite_iff hs.aestronglyMeasurable).mpr
    ((Mixed.integrable_atoms_iff _).mpr ?_)
  change Summable (fun j => ‖V.envelope (G.freq j) (extension u (G.freq j))‖)
  simp only [extension_freq, Real.norm_of_nonneg (V.envelope_nonneg _ _)]
  exact Summable.of_nonneg_of_le (fun _ => V.envelope_nonneg _ _) (fun _ => hc _ _)
    (hasSum_weight u).summable

theorem first_norm (u : W.Space G.measure E m) :
    ‖u‖ = ∑' j, W.envelope (G.freq j) (Weights.coeff u (G.freq j)) := by
  have h := (Weights.finite_coeff u).mass_eq
  rw [Weights.mass_coeff, ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _)
    (integral_nonneg fun k => W.envelope_nonneg k _)] at h
  exact h.trans (Mixed.integral_atoms (Weights.finite_coeff u).envelope)

include hc in
theorem extension_coeff (u : Space G K W E m) (j : ℤ) :
    Weights.coeff (extension_finite hc u).toSpace (G.freq j) = coeff u j :=
  ((atoms_eq.mp (Weights.coeff_toSpace (extension_finite hc u))) j).trans (extension_freq u j)

include hc in
theorem extension_norm (u : Space G K W E m) : ‖(extension_finite hc u).toSpace‖ ≤ ‖u‖ := by
  rw [first_norm]
  simp only [extension_coeff hc]
  exact hasSum_le (fun _ => hc _ _) (Summable.hasSum
    (Summable.of_nonneg_of_le (fun _ => V.envelope_nonneg _ _) (fun _ => hc _ _)
      (hasSum_weight u).summable)) (hasSum_weight u)

def toFirst (G : Grid) (hc : ∀ k (v : C(T, Jet E m)), V.envelope k v ≤ weight W K k v) :
    Space G K W E m →L[ℂ] V.Space G.measure E m :=
  LinearMap.mkContinuous
    { toFun := fun u => (extension_finite hc u).toSpace
      map_add' := by
        intro u v
        apply Weights.eq_of_coeff_ae
        refine Filter.EventuallyEq.trans ?_ (Weights.coeff_add _ _).symm
        apply atoms_eq.mpr
        intro j
        rw [Pi.add_apply, extension_coeff hc, extension_coeff hc, extension_coeff hc, coeff_add]
      map_smul' := by
        intro c u
        apply Weights.eq_of_coeff_ae
        rw [RingHom.id_apply]
        refine Filter.EventuallyEq.trans ?_ (Weights.coeff_smul _ _).symm
        apply atoms_eq.mpr
        intro j
        rw [Pi.smul_apply, extension_coeff hc, extension_coeff hc, coeff_smul] }
    1 (fun u => (extension_norm hc u).trans_eq (one_mul _).symm)

include hc in
theorem synth_first (u : Space G K W E m) (x : ℝ) (t : T) :
    StarProduct.synth G.measure (Weights.coeff (toFirst G hc u)) x t =
      synth G K W E m x t u := by
  have hi := Push.integrable_phase (S := fun k => k)
    (Weights.finite_coeff (toFirst G hc u)).integrable measurable_id x
  rw [StarProduct.synth, ContinuousMap.integral_apply hi]
  have hi' := (ContinuousMap.evalCLM ℂ t).integrable_comp hi
  refine (Mixed.integral_atoms hi').trans ?_
  change (∑' j, phase G j x • Weights.coeff (extension_finite hc u).toSpace (G.freq j) t) = _
  simp only [extension_coeff hc]
  exact (synth_hasSum u x t).tsum_eq

theorem fromFirst_finite (u : W.Space G.measure E m) :
    Finite G ∞ W (fun j => Weights.coeff u (G.freq j)) := by
  have h := (Mixed.integrable_atoms_iff _).mp (Weights.finite_coeff u).envelope
  change Summable (fun j => ‖W.envelope (G.freq j) (Weights.coeff u (G.freq j))‖) at h
  simp only [Finite, weight_top]
  simpa only [Real.norm_of_nonneg (W.envelope_nonneg _ _)] using h

theorem first_bound (W : Weights T) (k : ℝ) (v : C(T, Jet E m)) :
    W.envelope k v ≤ weight W ∞ k v := (weight_top W k v).ge

def firstIsometry (G : Grid) (W : Weights T) (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    Space G ∞ W E m →ₗᵢ[ℂ] W.Space G.measure E m where
  toLinearMap := (toFirst G (E := E) (m := m) (first_bound W)).toLinearMap
  norm_map' u := by
    change ‖(extension_finite (first_bound W) u).toSpace‖ = ‖u‖
    rw [first_norm, ← (hasSum_weight u).tsum_eq]
    exact tsum_congr fun j => (congrArg (W.envelope (G.freq j))
      (extension_coeff (first_bound W) u j)).trans (weight_top W _ _).symm

theorem firstIsometry_coeff (u : Space G ∞ W E m) (j : ℤ) :
    Weights.coeff (firstIsometry G W E m u) (G.freq j) = coeff u j :=
  extension_coeff (first_bound W) u j

theorem first_surjective (G : Grid) (W : Weights T) (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    Function.Surjective (firstIsometry G W E m) := by
  intro u
  refine ⟨(fromFirst_finite u).toSpace, Weights.eq_of_coeff_ae (atoms_eq.mpr fun j => ?_)⟩
  exact (firstIsometry_coeff (fromFirst_finite u).toSpace j).trans (congrFun (fromFirst_finite u).coefficient j)

def firstIso (G : Grid) (W : Weights T) (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    Space G ∞ W E m ≃ₗᵢ[ℂ] W.Space G.measure E m :=
  LinearIsometryEquiv.ofSurjective (firstIsometry G W E m) (first_surjective G W E m)

@[simp] theorem firstIso_coeff (u : Space G ∞ W E m) (j : ℤ) :
    Weights.coeff (firstIso G W E m u) (G.freq j) = coeff u j :=
  firstIsometry_coeff u j

@[simp] theorem firstIso_symm_coeff (u : W.Space G.measure E m) (j : ℤ) :
    coeff ((firstIso G W E m).symm u) j = Weights.coeff u (G.freq j) := by
  have h := firstIso_coeff ((firstIso G W E m).symm u) j
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

theorem synth_firstIso (u : Space G ∞ W E m) (x : ℝ) (t : T) :
    StarProduct.synth G.measure (Weights.coeff (firstIso G W E m u)) x t =
      synth G ∞ W E m x t u :=
  synth_first (first_bound W) u x t

end GsqgSingular.Horizontal.Capped
