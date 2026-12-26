/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileConstruct
public import GsqgSingular.EarlyKernelSpatial
public import GsqgSingular.EarlyKernelFrechet

@[expose] public section

/-!
# The true principal value on the known background

The old bounded drift consists of the true localized velocity of the
slow strip and its prescribed exterior field. Its first derivative uses
two spatial derivatives of the slow profile. Its Cᵐ regularity uses one
more derivative, uniformly with respect to the perturbation cutoff.
-/

noncomputable section
open Set
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile
open EarlyKernel (Kd Kd_spatial Kd_odd cost cost_pos pv_frechet)

variable {S α d : ℝ} {χ b ν : ℝ → ℝ} {B O Y v : Velocity} {W Wb : Path}
  {K N A H P J : ℝ≥0} {m : ℕ}

theorem Transport.admissible_initial (hw : Transport S v W) (hs : Spatial S (m+1) W)
    (hv : Drift S K v) (h₀ : ∀ x, W 0 x ∈ Icc 0 1) : Admissible S W := by
  refine ⟨(spatial_iff.mp hs).continuous,?_⟩
  intro t ht x
  obtain ⟨X,hX,he⟩ := hv.through ⟨t,ht⟩ x
  have h := hw.constant_path hs hX ht (left_mem_Icc.mpr (ht.1.trans ht.2))
  rw [show X t = x from he] at h
  rw [h]
  exact h₀ _

theorem Spatial.time_smul (hν : ContinuousOn ν (Icc 0 S)) (hB : Spatial S m B) :
    Spatial S m (fun t => ν t • B t) := by
  have hn : Continuous (fun t : Icc 0 S => ν t) :=
    hν.comp_continuous continuous_subtypeVal (fun t => t.property)
  exact spatial_iff.mpr (((CJets.param (E := Point) (n := m) hn).prod
    (spatial_iff.mp hB)).post_smooth
    (g := fun z : ℝ × Point => z.1 • z.2) (contDiff_fst.smul contDiff_snd))

/-- O is the old exterior field after the fixed vertical cutoff. -/
def background (α d : ℝ) (ν : ℝ → ℝ) (Wb : Path) (O : Velocity) : Velocity :=
  fun t => ν t • Kd α d (Wb t) + O t

theorem background_spatial (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hν : ContinuousOn ν (Icc 0 S)) (hw : Spatial S (m+1) Wb) (ho : Spatial S m O) :
    Spatial S m (background α d ν Wb O) :=
  (Spatial.time_smul hν (Kd_spatial ha hb hd hw)).add ho

theorem background_odd (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (ν : ℝ → ℝ)
    (hw : ∀ t ∈ Icc 0 S, ∀ x, Wb t (-x) = Wb t x)
    (ho : ∀ t ∈ Icc 0 S, ∀ x, O t (-x) = -O t x)
    (t : ℝ) (ht : t ∈ Icc 0 S) (x : Point) :
    background α d ν Wb O t (-x) = -background α d ν Wb O t x := by
  have hk : Kd α d (Wb t) (-x) = -Kd α d (Wb t) x :=
    Kd_odd ha hb hd (hw t ht) x
  simp only [background,Pi.add_apply,Pi.smul_apply,hk,ho t ht,smul_neg,neg_add]

theorem slopeBound.add (hB : slopeBound S B K) (hY : slopeBound S Y J)
    (hb : Spatial S (m+1) B) (hy : Spatial S (m+1) Y) :
    slopeBound S (B+Y) (K+J) := by
  intro t ht x
  rw [Pi.add_apply, NNReal.coe_add, fderiv_add ((hb.1 t ht).differentiable (by simp) x)
    ((hy.1 t ht).differentiable (by simp) x)]
  exact (norm_add_le _ _).trans (add_le_add (hB t ht x) (hY t ht x))

def responseConstant {α : ℝ} (ha : 1 < α) (A : ℝ≥0) : ℝ≥0 :=
  ⟨4 * cost α * A,mul_nonneg (mul_nonneg (by norm_num) (cost_pos ha).le) (NNReal.coe_nonneg A)⟩

theorem known_slope (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hw : Spatial S (m+1+1) Wb)
    (h₁ : ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (Wb t) x‖ ≤ (A : ℝ))
    (h₂ : ∀ t ∈ Icc 0 S, ∀ x, ‖iteratedFDeriv ℝ 2 (Wb t) x‖ ≤ (A : ℝ)) :
    slopeBound S (fun t => Kd α d (Wb t)) (responseConstant ha A) := by
  intro t ht x
  have hs : ContDiff ℝ (1+1 : ℕ) (Wb t) :=
    (hw.1 t ht).of_le (by exact_mod_cast (show 1+1 ≤ m+1+1 by omega))
  have hp := pv_frechet ha hb hd zero_lt_one (x := x) (n := 1) hs (NNReal.coe_nonneg A)
    (fun y _ => by rw [norm_iteratedFDeriv_one]; exact h₁ _ ht y) (fun y _ => h₂ _ ht y)
  rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at hp
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans hp

theorem background_slope (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hν : ContinuousOn ν (Icc 0 S)) (hN : ∀ t ∈ Icc 0 S, ‖ν t‖ ≤ (N : ℝ))
    (hw : Spatial S (m+1+1) Wb)
    (h₁ : ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (Wb t) x‖ ≤ (A : ℝ))
    (h₂ : ∀ t ∈ Icc 0 S, ∀ x, ‖iteratedFDeriv ℝ 2 (Wb t) x‖ ≤ (A : ℝ))
    (ho : Spatial S (m+1) O) (hK : slopeBound S O K) :
    slopeBound S (background α d ν Wb O) (N * responseConstant ha A + K) := by
  have hs := Kd_spatial ha hb hd hw
  have hc := known_slope ha hb hd hw h₁ h₂
  have hn : slopeBound S (fun t => ν t • Kd α d (Wb t)) (N * responseConstant ha A) := by
    intro t ht x
    rw [fderiv_const_smul ((hs.1 t ht).differentiable (by simp) x),
      norm_smul, NNReal.coe_mul]
    exact mul_le_mul (hN t ht) (hc t ht x) (norm_nonneg _) (NNReal.coe_nonneg N)
  exact hn.add hK (Spatial.time_smul hν hs) ho

end GsqgSingular.EarlyProfile

