/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileMixed
public import GsqgSingular.LateProfileLocal
public import GsqgSingular.PacketBudgetScale

@[expose] public section

/-!
# From the primitive to the physical error

Differentiation of the primitive costs exactly one order. The linear
coordinate change costs at most max(1,|λ|) per spatial derivative.
These losses are absorbed before applying the inverse label estimate.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.LateProfile
open GraphLevel GraphLevel.Estimates

variable {e l d L ν : ℝ} {m : ℕ} {F : Field}

def stretch (l : ℝ) : Point →L[ℝ] Point :=
  (l • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem stretch_apply (l : ℝ) (z : Point) : stretch l z = (l*z.1,z.2) := rfl

theorem stretch_norm (hL : 1 ≤ L) (hl : |l| ≤ L) : ‖stretch l‖ ≤ L := by
  have hp := zero_le_one.trans hL
  refine ContinuousLinearMap.opNorm_le_bound _ hp (fun z => ?_)
  rw [stretch_apply,Prod.norm_def,Real.norm_eq_abs,abs_mul]
  refine max_le ?_ ((norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg z) hL))
  exact mul_le_mul hl (norm_fst_le z) (abs_nonneg _) hp

theorem stretch_bound (he : 0 < e) (hL : 1 ≤ L) (hl : |l| ≤ L) (hd : 0 ≤ d)
    (hf : Bounded (domain e) m d F) :
    Bounded (domain e) m (d*L^m) (fun z => F (l*z.1,z.2)) := by
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  let g := stretch l
  have hg : g ⁻¹' domain e = domain e := rfl
  have hu' : UniqueDiffOn ℝ (g ⁻¹' domain e) := hg.symm ▸ hu
  change Bounded (g ⁻¹' domain e) m (d*L^m) (F ∘ g)
  refine ⟨hf.reg.comp_continuousLinearMap g,fun k hk z hz => ?_⟩
  rw [g.iteratedFDerivWithin_comp_right hf.reg hu hu' (x := z) hz
    (show (k : ℕ∞ω) ≤ m by exact_mod_cast hk)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul (hf.bound k hk (g z) hz)
    ((pow_le_pow_left₀ (norm_nonneg _) (stretch_norm hL hl) k).trans
      (pow_le_pow_right₀ hL hk)) (by positivity) hd

def differentiated (ν l : ℝ) (F : Field) : Field :=
  fun z => -ν*l * deriv (fun x => F (x,z.2)) z.1

theorem derivative_bound (he : 0 < e)
    (hf : Bounded (domain e) (m+1) d F) (ν l : ℝ) :
    Bounded (domain e) m (|ν*l| * d) (differentiated ν l F) := by
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  let f := Mixed.dir (bands e) (1,0) F
  have hg := hf.reg.fderivWithin hu (m := m) (by simp)
  have hh : Bounded (domain e) m (|ν*l| * d) ((-ν*l) • f) := by
    have hr : ContDiffOn ℝ m f (domain e) := hg.clm_apply contDiffOn_const
    refine ⟨contDiffOn_const.smul hr,fun k hk z hz => ?_⟩
    have hk' : (k : ℕ∞ω) ≤ m := by exact_mod_cast hk
    rw [iteratedFDerivWithin_const_smul_apply (hr.of_le hk' z hz) hu hz,
      norm_smul,Real.norm_eq_abs,neg_mul,abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h := norm_iteratedFDerivWithin_clm_apply_const
      (c := ((1,0) : Point)) (hg z hz) hu hz hk'
    rw [norm_iteratedFDerivWithin_fderivWithin hu hz,show ‖((1,0) : Point)‖ = 1 by
      simp [Prod.norm_def],one_mul] at h
    exact h.trans (hf.bound _ (Nat.succ_le_succ hk) _ hz)
  refine hh.congr ?_
  intro z hz
  have h := Mixed.along_x (E := bands e) (hf.reg.of_le (by simp)) z.1 z.2 hz.2
  exact congrArg (fun u => -ν*l*u) h.deriv

theorem scaled_error (he : 0 < e) (hL : 1 ≤ L) (hl : |l| ≤ L) (hd : 0 ≤ d)
    (hf : Bounded (domain e) (m+1) d F) (ν : ℝ) :
    Bounded (domain e) m (|ν*l| * d * L^m)
      (fun z => differentiated ν l F (l*z.1,z.2)) :=
  stretch_bound he hL hl (mul_nonneg (abs_nonneg _) hd) (derivative_bound he hf ν l)

open Real PacketBudget StripTimes

theorem scaled_budget {A C : ℝ} (he : 0 < e) (hA : 0 ≤ A) (hC : 0 < C)
    (m : ℕ) :
    ∀ᶠ s : ℝ in atTop, ∀ (ν l : ℝ) (F : Field),
      |ν| ≤ q s ^ A → |l| ≤ q s ^ A →
      Bounded (domain e) (m+1) (exp (-60000 * mass C s)) F →
      Bounded (domain e) m (exp (-55000 * mass C s))
        (fun z => differentiated ν l F (l*z.1,z.2)) := by
  filter_upwards [residual_conversion hC (by norm_num : (55000:ℝ) < 60000)
    ((A+A) + A*m)] with s hs
  intro ν l F hν hl hf
  have hq := q_pos s
  have hL := one_le_rpow (q_ge_one s) hA
  refine (scaled_error he hL hl (exp_pos _).le hf ν).enlarge ?_
  rw [Real.rpow_add hq,Real.rpow_add hq,Real.rpow_mul_natCast hq.le] at hs
  rw [abs_mul]
  calc
    _ ≤ q s ^ A * q s ^ A * exp (-60000 * mass C s) * (q s ^ A) ^ m := by gcongr
    _ = q s ^ A * q s ^ A * (q s ^ A) ^ m * exp (-60000 * mass C s) := by ring
    _ ≤ _ := hs

theorem loss_budget {C : ℝ} (hC : 0 < C) (a : ℝ) :
    ∀ᶠ s : ℝ in atTop, a * exp (-55000 * mass C s) ≤ exp (-2000 * mass C s) := by
  filter_upwards [tendsto_q.eventually_ge_atTop a,
    residual_conversion hC (by norm_num : (2000:ℝ) < 55000) 1] with s hs h
  rw [Real.rpow_one] at h
  exact (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans h

end GsqgSingular.LateProfile
