/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileSupport
public import GsqgSingular.EarlyProfileScale
public import GsqgSingular.EarlyProfileCutoff
public import GsqgSingular.EarlyKernel

@[expose] public section

/-!
# The early fixed point with the actual regularized kernel

The affine drift is separated from the bounded velocity B. The velocity
and the time derivative of the scalar need only be continuous in time.
All spatial hypotheses are finite order.
-/

noncomputable section
open Set Real
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile
open EarlyKernel (kc kc_smooth kc_compact kc_odd)

def affine (χ b : ℝ → ℝ) : Velocity := fun t x => (2 * χ t * x.1 + b t * x.2,0)

def prepared (χ b ν : ℝ → ℝ) (B : Velocity) (Wb : Path) (g : Field) : Input :=
  ⟨affine χ b + B, ν, Wb, g⟩

variable {S α d ε R : ℝ} {χ b ν : ℝ → ℝ} {B : Velocity} {Wb : Path} {g : Field}
  {K N G H P : ℝ≥0} {m : ℕ}

theorem affine_regular (hχ : ContinuousOn χ (Icc 0 S)) (hb : ContinuousOn b (Icc 0 S))
    (m : ℕ) : Spatial S m (affine χ b) := by
  have hx : Continuous (fun t : Icc 0 S => χ t) :=
    hχ.comp_continuous continuous_subtypeVal (fun t => t.property)
  have hy : Continuous (fun t : Icc 0 S => b t) :=
    hb.comp_continuous continuous_subtypeVal (fun t => t.property)
  let F (z : Point × Point) : Point := (2 * z.1.1 * z.2.1 + z.1.2 * z.2.2,0)
  have hf : ContDiff ℝ ∞ F := by unfold F; fun_prop
  exact spatial_iff.mpr (((CJets.param (E := Point) (n := m) (hx.prodMk hy)).prod
    (CJets.constant (g := id) contDiff_id)).post_smooth hf)

theorem affine_lip {t : ℝ} (hχ : ‖χ t‖ ≤ (H : ℝ)) (hb : ‖b t‖ ≤ (P : ℝ)) :
    LipschitzWith (2*H+P) (affine χ b t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [affine, dist_eq_norm, Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,
    norm_zero,max_eq_left (norm_nonneg _),NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat]
  rw [show 2 * χ t * x.1 + b t * x.2 - (2 * χ t * y.1 + b t * y.2) =
    2 * χ t * (x.1-y.1) + b t * (x.2-y.2) by ring, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hχ zero_le_two)
      (le_max_left _ _) (norm_nonneg _) (by positivity)
  · rw [norm_mul]
    exact mul_le_mul hb (le_max_right _ _) (norm_nonneg _) (NNReal.coe_nonneg P)

def slopeBound (S : ℝ) (B : Velocity) (K : ℝ≥0) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (B t) x‖ ≤ (K : ℝ)

theorem slopeBound.affine_drift (h : slopeBound S B K) (hB : Spatial S (m+1) B)
    (hχ : ContinuousOn χ (Icc 0 S)) (hb : ContinuousOn b (Icc 0 S))
    (hH : ∀ t ∈ Icc 0 S, ‖χ t‖ ≤ (H : ℝ))
    (hP : ∀ t ∈ Icc 0 S, ‖b t‖ ≤ (P : ℝ)) :
    Drift S (2*H+P+K) (affine χ b+B) := by
  refine ⟨((affine_regular hχ hb (m+1)).add hB).continuousOn, ?_⟩
  intro t ht
  have hL : LipschitzWith K (B t) := lipschitzWith_of_nnNorm_fderiv_le
    ((hB.1 t ht).differentiable (by simp)) (h t ht)
  exact (affine_lip (χ := χ) (b := b) (t := t) (hH t ht) (hP t ht)).add hL

def cutoffConstant : ℝ≥0 := cutoff_lipschitz.choose

theorem prepared_bounds (hS : 0 ≤ S) (hR : 1 ≤ R) (hε : 0 < ε) (hd : 0 < d)
    (hχ : ContinuousOn χ (Icc 0 S)) (hb : ContinuousOn b (Icc 0 S))
    (hH : ∀ t ∈ Icc 0 S, ‖χ t‖ ≤ (H : ℝ))
    (hP : ∀ t ∈ Icc 0 S, ‖b t‖ ≤ (P : ℝ))
    (hB : Spatial S (m+1) B)
    (hK : ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (B t) x‖ ≤ (K : ℝ))
    (hν : ContinuousOn ν (Icc 0 S)) (hN : ∀ t ∈ Icc 0 S, ‖ν t‖ ≤ (N : ℝ))
    (hwb : Admissible S Wb)
    (hg : ContDiff ℝ (m+1 : ℕ) g)
    (hG : ∀ x, ‖fderiv ℝ g x‖ ≤ (G : ℝ)) (hr : ∀ x, g x ∈ Icc 0 1) :
    Bounds S (2*H+P+K) N cutoffConstant G (cutoff R) (kc α d ε) (prepared χ b ν B Wb g) := by
  have hv := slopeBound.affine_drift (K := K) hK hB hχ hb hH hP
  exact ⟨hS,hv,hν,hN,cutoff_lipschitz.choose_spec R hR,cutoff_le R,
    kc_smooth α d hε,kc_compact α ε hd,hwb,
    lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable (by simp)) hG,hr⟩

theorem prepared_even {J : ℝ≥0}
    (h : Bounds S K N J G (cutoff R) (kc α d ε) (prepared χ b ν B Wb g))
    (hε : 0 < ε) (hB : ∀ s ∈ Icc 0 S, ∀ x, B s (-x) = -B s x)
    (hb : ∀ s ∈ Icc 0 S, ∀ x, Wb s (-x) = Wb s x)
    (hg : ∀ x, g (-x) = g x) (s : ℝ) (hs : s ∈ Icc 0 S) (x : Point) :
    h.profile s (-x) = h.profile s x := by
  refine h.profile_even ?_ (cutoff_even R) (kc_odd α d hε) hb hg hs x
  intro r hr y
  simp [prepared,affine,hB r hr,add_comm]

end GsqgSingular.EarlyProfile

