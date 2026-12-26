/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileUpgrade
public import GsqgSingular.EarlyProfileReach

@[expose] public section

/-!
# The displacement estimate after a small C¹ bound

All constants are independent of the smoothing and horizontal
cutoff radii. The support argument uses the actual solution of the
regularized equation.
-/

noncomputable section
open Set
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile
open EarlyKernel (kc Kd εc εc_pos Kd_pointwise conv_pointwise cost)
open GlobalEnergy (step)

variable {α d M R S t η A B Q l Rout : ℝ} {χ b ν w : ℝ → ℝ}
  {O Y : Velocity} {W Wb : Path} {n : ℕ} {K : ℝ≥0} {v : Velocity}

def speedCost (α ν A B o y : ℝ) :=
  ‖ν‖ * (cost α * (2*A)) + o + y + ‖ν‖ * (cost α * (2*B))

theorem departure (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (χ b ν : ℝ → ℝ) (O Y : Velocity)
    (M R : ℝ) (x : Point)
    (hw : ContDiff ℝ 1 (Wb t)) (hu : ContDiff ℝ 1 ((W-Wb) t))
    (hw₀ : ∀ y, ‖x-y‖ ≤ d → |Wb t y| ≤ A)
    (hw₁ : ∀ i y, ‖x-y‖ ≤ d → |step 1 i (Wb t) y| ≤ A)
    (hu₀ : ∀ y, ‖x-y‖ ≤ d → |(W-Wb) t y| ≤ B)
    (hu₁ : ∀ i y, ‖x-y‖ ≤ d → |step 1 i ((W-Wb) t) y| ≤ B) :
    ‖driftEarly α d M R χ b ν Wb O Y W t x - affine χ b t x‖ ≤
      speedCost α (ν t) A B ‖O t x‖ ‖Y t x‖ := by
  have hk : ‖ν t • Kd α d (Wb t) x‖ ≤ ‖ν t‖ * (cost α * (2*A)) := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (Kd_pointwise ha hb hd hw hA hw₀ hw₁) (norm_nonneg _)
  have hc : ‖(ν t * cutoff R x.1) • conv (kc α d (εc α M)) ((W-Wb) t) x‖ ≤
      ‖ν t‖ * (cost α * (2*B)) := by
    rw [norm_smul,norm_mul]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (cutoff_le _ _))
      (conv_pointwise ha hb hd (εc_pos α M) hu hB hu₀ hu₁) (norm_nonneg _) (norm_nonneg _)
  have ho := (norm_add_le _ (O t x)).trans (add_le_add hk le_rfl)
  have hy := (norm_add_le _ (Y t x)).trans (add_le_add ho le_rfl)
  simp only [driftEarly,regularized,velocity,Pi.add_apply]
  rw [add_assoc (affine χ b t x), add_sub_cancel_left]
  exact (norm_add_le _ _).trans (add_le_add hy hc)

theorem vertical_velocity {x : Point} (h : ‖v t x - affine χ b t x‖ ≤ η) :
    |(v t x).2| ≤ η := by
  rw [Prod.norm_def] at h
  have he := (max_le_iff.mp h).2
  simpa only [affine, Prod.snd_sub, sub_zero, Real.norm_eq_abs] using he

theorem horizontal_velocity {x : Point} (h : ‖v t x - affine χ b t x‖ ≤ η)
    (hy : |x.2| ≤ 115/100) (hb : η + |b t| * (115/100) ≤ Q^4) :
    |(v t x).1 - 2*χ t*x.1| ≤ Q^4 := by
  rw [Prod.norm_def] at h
  have he := (max_le_iff.mp h).1
  rw [Prod.fst_sub,Real.norm_eq_abs] at he
  rw [show (v t x).1 - 2*χ t*x.1 =
    (v t x).1 - (affine χ b t x).1 + b t*x.2 by simp only [affine]; ring]
  refine (abs_add_le _ _).trans ((add_le_add he ?_).trans hb)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

/-- Uniform conclusion throughout a terminal subinterval. -/
theorem Transport.slab_speed (h : Transport S v W) (hw : Spatial S (n+1) W)
    (hv : Drift S K v) (ht : t ∈ Icc 0 S) (hη : 0 ≤ η) (he : η*S ≤ 1/100)
    (hg1 : ∀ x, |x.2| ≤ 86/100 → W S x = 1)
    (hg0 : ∀ x, 114/100 ≤ |x.2| → W S x = 0)
    (hm : ∀ s ∈ Icc t S, Margins (Wb s))
    (hh : ∀ s ∈ Icc t S, ∀ x, ‖v s x - affine χ b s x‖ ≤ η)
    (hb : ∀ s ∈ Icc t S, η + |b s| * (115/100) ≤ Q^4) :
    ∀ s ∈ Icc t S, Margins (W s) ∧
      ∀ x ∈ tsupport ((W-Wb) s), |(v s x).1 - 2*χ s*x.1| ≤ Q^4 := by
  intro s hs
  have hs' : s ∈ Icc 0 S := (Icc_subset_Icc_left ht.1) hs
  have hm' := h.margins hw hv hs' hη he hg1 hg0
    (fun r hr x => vertical_velocity (hh r (Icc_subset_Icc_left hs.1 hr) x))
  exact ⟨hm', fun x hx => horizontal_velocity (hh s hs x)
    (vertical_support hm' (hm s hs) hx).2 (hb s hs)⟩

theorem early_support {k : Point → Point}
    (h : Transport S v W) (hw : Spatial S (n+1) W) (hv : Drift S K v)
    (hu : Spatial S (n+1) (W-Wb))
    (hf : Difference S v (forcing Y ν (cutoff R) k (W-Wb)) Wb (W-Wb))
    (ht : t ∈ Icc 0 S) (hR : 0 < R) (hη : 0 ≤ η) (he : η*S ≤ 1/100)
    (hg1 : ∀ x, |x.2| ≤ 86/100 → W S x = 1)
    (hg0 : ∀ x, 114/100 ≤ |x.2| → W S x = 0)
    (hm : ∀ s ∈ Icc t S, Margins (Wb s))
    (hh : ∀ s ∈ Icc t S, ∀ x, ‖v s x - affine χ b s x‖ ≤ η)
    (hb : ∀ s ∈ Icc t S, η + |b s| * (115/100) ≤ Q^4)
    (hw' : ∀ s ∈ Icc 0 S, 0 < w s)
    (hd : ∀ s ∈ Icc 0 S, HasDerivWithinAt w (-(2 * χ s) * w s) (Icc 0 S) s)
    (hratio : ∀ s ∈ Icc t S, w s ≤ w t * l^2)
    (hterm : ∀ x, 2*R < |x.1| → W S x = Wb S x)
    (hY : ∀ s ∈ Icc 0 S, ∀ x, 2*R < |x.1| → Y s x = 0)
    (hbudget : l^2 * (2*R + S*Q^4) ≤ Rout/2) :
    Margins (W t) ∧ tsupport ((W-Wb) t) ⊆
      {x : Point | |x.1| ≤ Rout/2 ∧ 85/100 ≤ |x.2| ∧ |x.2| ≤ 115/100} := by
  have hs := h.slab_speed hw hv ht hη he hg1 hg0 hm hh hb
  have ht' := left_mem_Icc.mpr ht.2
  exact ⟨(hs t ht').1,hf.uout hu hv ht hR (hs t ht').1 (hm _ ht') hw' hd hratio
    (fun s hmem => (hs s hmem).2) hterm hY hbudget⟩

end GsqgSingular.EarlyProfile
