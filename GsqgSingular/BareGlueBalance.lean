/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGluePV
public import GsqgSingular.BareGlueInteraction
public import GsqgSingular.EarlyEnergyParts
public import GsqgSingular.EarlyEnergyTerms

@[expose] public section

/-!
# The transport and singular terms in the localized square integral
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.BareGlue
open EarlyEnergy EarlyKernel
open GlobalEnergy (axis step jet)
open PV.Convolution (component)
open FourierDeriv (divergence)
attribute [local instance] EarlyEnergy.planeHaar

variable {α d ν A B H h χ : ℝ} {f g p φ ψ π₀ : Field} {U : Point → Point}

def coord (U : Point → Point) (i : Bool) : Field := fun x => component i (U x)

theorem coord_c1 (hu : ContDiff ℝ 1 U) (i : Bool) :
    ContDiff ℝ 1 (coord U i) := by
  cases i
  · exact hu.fst
  exact hu.snd

theorem step_cont (hf : ContDiff ℝ 1 f) (i : Bool) : Continuous (step 1 i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem coord_divergence (U : Point → Point) :
    divergence U = step 1 false (coord U false) + step 1 true (coord U true) := by
  funext x
  simp only [divergence,Pi.add_apply,step,axis,one_smul]
  rfl

theorem plane_parts (ht : Test f) (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 U)
    (i : Bool) :
    pair f (coord U i * step 1 i f) =
      -(1/2:ℝ) * pair f (step 1 i (coord U i) * f) := by
  have h := parts_coordinate (Ω := 1) (L := 0) ht hf (by exact contDiff_const)
    (coord_c1 hu i) i (by exact continuous_const) (fun _ => by simp [step])
  simpa only [wpair,one_mul,mul_zero,zero_add,smul_mul_assoc,pair_smul,neg_mul] using h


theorem plane_transport (ht : Test f) (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 U)
    (hdiv : ∀ x, divergence U x = 2*χ) :
    pair f (advect U f) = -χ * area f := by
  have h (i : Bool) : Continuous (coord U i * step 1 i f) :=
    (coord_c1 hu i).continuous.mul (step_cont hf i)
  have k (i : Bool) : Continuous (step 1 i (coord U i) * f) :=
    (step_cont (coord_c1 hu i) i).mul ht.cont
  have hv : divergence U * f = (2*χ) • f := by
    funext x
    rw [Pi.mul_apply,hdiv]
    rfl
  rw [advect_eq]
  change pair f (coord U false * step 1 false f + coord U true * step 1 true f) = _
  rw [pair_add ht (h false) (h true),plane_parts ht hf hu,plane_parts ht hf hu,
    ← mul_add, ← pair_add ht (k false) (k true),← add_mul,← coord_divergence,
    hv,pair_smul,pair_self]
  ring

theorem coefficient_window (hφ : Cb 1 φ 1) (hg : Cb 2 g A) (i : Bool) :
    Coefficient (φ*φ*step 1 i g) (4*A) := by
  have h₁ := hφ.product hφ
  have h₂ := h₁.product (hg.step i)
  have h := coefficient (h₂.diff le_rfl) h₂.val (h₂.one le_rfl)
  convert h using 1
  norm_num
  ring

theorem local_component (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ 1 f) (hφ : Cb 1 φ 1) (hg : Cb 2 g A)
    (hψ : ContDiff ℝ 1 ψ) (ht : HasCompactSupport ψ)
    (hn : ∀ x, φ x ≠ 0 → ∀ y, ‖x-y‖ ≤ d → ψ y = 1)
    (i : Bool) :
    |pair (φ*f) (φ * (coord (Kd α d f) i * step 1 i g))| ≤
      cost α * (4*A) * area (ψ*f) := by
  have hm : ∀ x, (φ*φ*step 1 i g) x ≠ 0 → ∀ y, ‖x-y‖ ≤ d → ψ y = 1 :=
    fun x hx => hn x fun he => hx (by simp [he])
  refine le_trans (le_of_eq (congrArg (|·|) ?_))
    (local_diagonal ha hb hd hf hψ ht (coefficient_window hφ hg i) hm i)
  unfold pair
  congr 1
  funext x
  simp only [coord,Pi.mul_apply]
  ring


theorem advect_continuous (hu : Continuous U) (hf : ContDiff ℝ 1 f) :
    Continuous (advect U f) := (hf.continuous_fderiv one_ne_zero).clm_apply hu

theorem velocity_continuous (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ 1 f) : Continuous (Kd α d f) :=
  (Kd_regular ha hb hd (n := 0) (by simpa using hf)).continuous

theorem local_commutator (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ 1 f) (hφ : Cb 1 φ 1) (htφ : HasCompactSupport φ)
    (hg : Cb 2 g A) (hψ : ContDiff ℝ 1 ψ) (ht : HasCompactSupport ψ)
    (hn : ∀ x, φ x ≠ 0 → ∀ y, ‖x-y‖ ≤ d → ψ y = 1) :
    |pair (φ*f) (φ * advect (Kd α d f) g)| ≤
      8 * cost α * A * area (ψ*f) := by
  have hv := velocity_continuous ha hb hd hf
  have hm : Test φ := ⟨hφ.reg.continuous,htφ⟩
  have hk (i : Bool) : Continuous (φ * (coord (Kd α d f) i * step 1 i g)) := by
    have h : Continuous (coord (Kd α d f) i) := by cases i; exact hv.fst; exact hv.snd
    exact hm.cont.mul (h.mul (step_cont (hg.reg.of_le (by norm_num)) i))
  rw [advect_eq,mul_add]
  change |pair (φ*f) (φ * (coord (Kd α d f) false * step 1 false g) +
    φ * (coord (Kd α d f) true * step 1 true g))| ≤ _
  rw [pair_add (hm.mul hf.continuous) (hk false) (hk true)]
  have hh := local_component ha hb hd hf hφ hg hψ ht hn
  exact ((abs_add_le _ _).trans (add_le_add (hh false) (hh true))).trans_eq (by ring)

theorem advect_mul (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (U : Point → Point) :
    advect U (f*g) = f*advect U g + g*advect U f := by
  funext x
  rw [advect,fderiv_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  rfl

end GsqgSingular.BareGlue
