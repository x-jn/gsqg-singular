/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueDrift
public import GsqgSingular.BareGlueBare
public import GsqgSingular.BareTangentCentral

@[expose] public section

/-!
# The physical difference equation in the moving frame
-/

noncomputable section
open Set Real
open scoped ContDiff
namespace GsqgSingular.BareGlue
open MovingFrame
open EarlyKernel (Kd cost)
open EarlyEnergy (Cb)
open BareTangent (moving bareEstimate prefixFrame)
open UniformDecay (time)
open GlobalEnergy (factor)

variable {T S t w α d a q ν D R : ℝ} {M : ℝ → Mat} {m n : ℕ}
variable {F : Frame S M} {f g : Field} {U : Velocity} {u : TorusFlow.Regular T U}
variable {P : Path} {Ω : Set Point}

/-- The principal-value self-interaction of the difference is part
of its transporting field. The other singular term is polarized by the
slow profile. -/
theorem material_difference (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (ν : ℝ) (V : Point → Point) (p r : Field) (x : Point) :
    (p-r) x + advect (carrying α d ν V f) (f-g) x +
        ν*advect (Kd α d (f-g)) g x =
      material α d ν V f p x - material α d ν V g r x := by
  have h₁ := hf.differentiable (by norm_num) x
  have h₂ := hg.differentiable (by norm_num) x
  simp only [material,carrying,advect,Kd_sub ha hb hd hf hg,fderiv_sub h₁ h₂,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,dual_sub,map_add,map_sub,map_smul,smul_eq_mul]
  ring

theorem source_room {x y L : ℝ} (hL : 8 ≤ L) (hq' : q ≤ exp L)
    (hx : |x| ≤ exp (-50000*L)) (hy : |y| ≤ exp (-49500*L)) :
    q * |x-y| ≤ exp (-49000*L) := by
  have h₁ : |x| ≤ exp (-49500*L) := hx.trans (exp_le_exp.mpr (by linarith))
  have h₂ := (abs_sub x y).trans (add_le_add h₁ hy)
  rw [← two_mul] at h₂
  have h₃ : (2 : ℝ) ≤ exp L := by linarith [add_one_le_exp L]
  refine (mul_le_mul hq' (h₂.trans
    (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le)) (abs_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add]
  exact exp_le_exp.mpr (by linarith)

def pullBare (F : Frame S M) (w : ℝ) (P : Path) : Path := fun t => P t ∘ F.A w t

def pullBareRate (F : Frame S M) (w T : ℝ) (P : Path) : Path :=
  fun t => pullRate (F.A w t) (F.dA w t) (P t) (time T P t)

theorem pullBare_track (hT : T ≤ S) (hM : ContinuousOn M (Icc 0 T))
    (h : bareEstimate (moving F α w d a) u a q m f Ω P) :
    Track T 0 (pullBare F w P) (pullBareRate F w T P) :=
  (bare_track h 0).pull (forward_chart (prefixFrame F hT) hM w)

theorem pullBare_reg (hw : 0 < w) (hT : T ≤ S)
    (h : bareEstimate (moving F α w d a) u a q m f Ω P) (ht : t ∈ Icc 0 T)
    (hq : (2:ℝ)^40 ≤ q) : Cb 40 (pullBare F w P t) (q^494) := by
  have hp : 0 ≤ q := (by norm_num : (0:ℝ) ≤ 2^40).trans hq
  have ht' := Icc_subset_Icc_right hT ht
  obtain ⟨hr,hb⟩ := bare_word h ht (F.δ_pos hw ht') (by decide : 40 ≤ 41)
  refine ⟨hr.1.comp (F.A w t).contDiff,pow_nonneg hp _,fun l hl x => ?_⟩
  have h₁ : 2^40*q^493 ≤ q^494 := by
    rw [show (494:ℕ) = 493+1 from rfl,pow_succ q 493,mul_comm (q^493)]
    exact mul_le_mul_of_nonneg_right hq (pow_nonneg hp _)
  exact ((frame_bound (F.unit t ht') hr hb (pow_nonneg hp _) ‖x‖) l hl x le_rfl).trans h₁

theorem pullBare_source (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hw : 0 < w)
    (hT : T ≤ S) (hu : TorusFlow.Family (fun s : Icc 0 T => U s))
    (h : bareEstimate (moving F α w d a) u a q m f Ω P) (ht : t ∈ Icc 0 T) (x : Point) :
    |material α d (factor α a (F.δ w t)) (wind F w U t)
      (pullBare F w P t) (pullBareRate F w T P t) x| ≤ exp (-50000*q^m) := by
  have hh := (bare_frame_residual ha hb hd hw hT hu h ht
    (show 0 ≤ 40 by decide) ‖x‖).2 [] le_rfl x le_rfl
  rw [pow_zero,one_mul] at hh
  exact hh

theorem difference_reg (hf : Cb 40 f (q^494)) (hg : Cb 40 g q)
    (hq : 2 ≤ q) (R : ℝ) :
    ContDiff ℝ (40:ℕ) (f-g) ∧ JetBound R 40 (f-g) (q^500) := by
  have hp : 1 ≤ q := by linarith
  have h₁ : JetBound R 40 f (q^494) := fun l hl x _ => hf.bound l hl x
  have h₂ : JetBound R 40 g q := fun l hl x _ => hg.bound l hl x
  refine ⟨hf.reg.sub hg.reg, (h₁.sub h₂ hf.reg hg.reg).mono ?_⟩
  have ha : q ≤ q^494 := le_self_pow₀ hp (by decide)
  calc
    _ ≤ q^494 + q^494 := add_le_add le_rfl ha
    _ = 2 * q^494 := (two_mul _).symm
    _ ≤ q * q^494 := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = q^495 := (pow_succ' q 494).symm
    _ ≤ q^500 := pow_le_pow_right₀ hp (by decide)

theorem carrying_bound (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hq : 2 ≤ q) (hc : cost α ≤ q) (hν : |ν| ≤ q^4)
    (hf : Cb 40 f (q^494)) {x : Point} (hv : ‖F.residual w U t x‖ ≤ 1) :
    ‖carrying α d ν (wind F w U t) f x - F.drift t x‖ ≤ q^510 := by
  have hp : 1 ≤ q := by linarith
  have hg := hf.reg.of_le (show (1:ℕ∞ω) ≤ (40:ℕ) by norm_num)
  have hk : ‖Kd α d f x‖ ≤ cost α * (2*q^494) :=
    EarlyKernel.Kd_pointwise ha hb hd hg hf.nonneg
      (fun y _ => hf.val y) (fun j y _ => hf.one (by decide) j y)

  have h₁ : ‖ν • Kd α d f x‖ ≤ q^500 := by
    rw [norm_smul,Real.norm_eq_abs]
    have h₂ := hk.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    refine (mul_le_mul hν h₂ (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ ≤ q^4 * (q * (q*q^494)) := by gcongr
      _ = q^500 := by
        rw [← pow_succ',← pow_succ',← pow_add]
  rw [carrying,wind,Pi.add_apply,Pi.add_apply,Pi.smul_apply,add_assoc,add_sub_cancel_left]
  refine (norm_add_le _ _).trans ((add_le_add hv h₁).trans ?_)
  calc
    _ ≤ q^500 + q^500 := add_le_add (one_le_pow₀ hp) le_rfl
    _ = 2 * q^500 := (two_mul _).symm
    _ ≤ q * q^500 := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = q^501 := (pow_succ' q 500).symm
    _ ≤ q^510 := pow_le_pow_right₀ hp (by decide)

end GsqgSingular.BareGlue

