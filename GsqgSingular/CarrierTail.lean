/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierTraceCutoff
public import GsqgSingular.CarrierWave
public import GsqgSingular.GraphKernelJoint
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-!
# Joint smoothness of the infinite potential error

First sum the finite shells in a complete space of vertical jets. Each
coordinate then has all horizontal derivatives in the norm of continuous
functions on both closed intervals. This keeps the four boundary traces.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Finset Horizontal Horizontal.VerticalJet PacketBudget
open scoped ContDiff

variable {ε ρ B r : ℝ} {a j m p : ℕ} {F : Coeff}

def shellValue {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (u : ℕ → ℤ → E) (r : ℝ) (j : ℕ) (x : ℝ) :=
  ∑ k ∈ shell j, ((r:ℂ)^j * GraphKernel.phase (k*x)) • u j k

theorem spatial_power (hρ : 0 ≤ ρ) (a : ℕ) (k : ℤ) :
    |(k:ℝ)|^a ≤ spatial ρ a k := by
  unfold spatial P
  rw [one_mul]
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) a).trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity)))

theorem min_mass (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hB : 1 ≤ B)
    (hF : ∀ j k, 0 ≤ size ε m (F j k)) (a : ℕ) (j : ℕ) :
    r^j * (∑ k ∈ shell j, |(k:ℝ)|^a * size ε m (F j k)) ≤
      r^j * weighted B (formNorm ε ρ a m F) j := by
  have hs := sum_nonneg (s := shell j) (fun k _ =>
    mul_nonneg (spatial_nonneg ρ a k) (hF j k))
  refine mul_le_mul_of_nonneg_left (le_trans (b := formNorm ε ρ a m F j)
    (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (spatial_power hρ a k) (hF j k)) ?_)
    (pow_nonneg hr _)
  exact le_mul_of_one_le_left hs (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (Nat.cast_nonneg j)) (one_le_pow₀ hB))


theorem shell_summable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {u : ℕ → ℤ → E} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hB : 1 ≤ B)
    (hu : ∀ j k, ‖u j k‖ ≤ size ε m (F j k))
    (hs : Summable (remainderMass p ε ρ B r 0 m F)) (x : ℝ) :
    Summable (fun n => shellValue u r (n+(p+1)) x) := by
  have h₀ (j k) := (norm_nonneg _).trans (hu j k)
  refine Summable.of_norm_bounded hs fun n => ?_
  let j := n+(p+1)
  refine (norm_sum_le _ _).trans (le_trans ?_ (min_mass hρ hr hB h₀ 0 j))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [norm_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,
    GraphKernel.norm_phase,mul_one,pow_zero,one_mul]
  exact mul_le_mul_of_nonneg_left (hu j k) (pow_nonneg hr _)

theorem mode_phase_bound (r : ℝ) (hr : 0 ≤ r) (j : ℕ) (k : ℤ) (a : ℕ) (x : ℝ) :
    ‖iteratedDeriv a (fun t : ℝ => (r:ℂ)^j * GraphKernel.phase (k*t)) x‖ =
      r^j * |(k:ℝ)|^a := by
  rw [iteratedDeriv_const_mul_field,phase_iterated]
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,
    GraphKernel.norm_phase,Complex.norm_I,mul_one,Real.norm_eq_abs]


theorem shell_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {u : ℕ → ℤ → E} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hB : 1 ≤ B)
    (hu : ∀ j k, ‖u j k‖ ≤ size ε m (F j k))
    (hs : ∀ a, Summable (remainderMass p ε ρ B r a m F)) :
    ContDiff ℝ ∞ (fun x => ∑' n, shellValue u r (n+(p+1)) x) := by
  have h₀ (j k) := (norm_nonneg _).trans (hu j k)
  have h₁ (j : ℕ) (k : ℤ) :
      ContDiff ℝ ∞ (fun x : ℝ => (r:ℂ)^j * GraphKernel.phase (k*x)) := by
    exact contDiff_const.mul (phase_smooth k)
  have h₂ (j : ℕ) (k : ℤ) :
      ContDiff ℝ ∞ (fun x : ℝ => ((r:ℂ)^j * GraphKernel.phase (k*x)) • u j k) :=
    (h₁ j k).smul contDiff_const
  refine contDiff_tsum (N := ⊤) (𝕜 := ℝ)
    (f := fun i x => shellValue u r (i+(p+1)) x)
    (v := fun a => remainderMass p ε ρ B r a m F)
    (fun i => ContDiff.sum fun k _ => h₂ _ k) (fun a _ => hs a) ?_
  intro a i x _
  let j := i+(p+1)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  unfold shellValue
  have hd (k : ℤ) : ContDiff ℝ a
      (fun t : ℝ => ((r:ℂ)^j * GraphKernel.phase (k*t)) • u j k) :=
    (h₂ j k).of_le (by simp)
  rw [iteratedDeriv_fun_sum (fun k _ => (hd k).contDiffAt)]
  refine (norm_sum_le _ _).trans (le_trans ?_ (min_mass hρ hr hB h₀ a j))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h₃ : ContDiff ℝ a (fun x : ℝ => (r:ℂ)^j * GraphKernel.phase (k*x)) :=
    (h₁ j k).of_le (by simp)
  rw [iteratedDeriv_smul_const h₃.contDiffAt,norm_smul,mode_phase_bound _ hr,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu j k) (by positivity)


theorem vertical_tsum (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hB : 1 ≤ B)
    (hF : ∀ j k, Regular ε (F j k))
    (hs : ∀ a, Summable (remainderMass p ε ρ B r a m F)) :
    ContDiffOn ℝ m (fun z : Point =>
      ∑' n : ℕ, (r:ℂ)^(n+(p+1)) * synth F (n+(p+1)) z.1 z.2)
      (Set.univ ×ˢ domain ε) := by
  let E := domain ε
  choose U hU using fun j k => hF j k m
  have hn (j k) : ‖U j k‖ ≤ size ε m (F j k) := by
    rw [←hU,size_value h₀ hε]
  have ht := shell_summable hρ hr hB hn (hs 0)
  let V (x : ℝ) := ∑' n, shellValue U r (n+(p+1)) x
  let G (x : ℝ) := value 0 (V x)
  have he (x : ℝ) (y : E) :
      G x y = ∑' n : ℕ, (r:ℂ)^(n+(p+1)) * synth F (n+(p+1)) x y := by
    have he' (j k) : coordCLM E m 0 y (U j k) = F j k y := by
      rw [← hU,value,component_eq _ _ (Nat.zero_le _),Compactness.rep_of_mem _ y.property]
      rfl
    have hy : G x y = coordCLM E m 0 y (V x) := by
      unfold G
      rw [value,component_eq _ _ (Nat.zero_le _),Compactness.rep_of_mem _ y.property]
      rfl
    rw [hy]
    unfold V
    rw [ContinuousLinearMap.map_tsum _ (ht x)]
    apply tsum_congr
    intro n
    simp only [shellValue,map_sum,map_smul,he',smul_eq_mul,synth,mul_sum,mul_assoc]

  obtain ⟨hl,hd⟩ := domain_geometry h₀ hε
  have hg (x : ℝ) : ContDiffOn ℝ m (G x) E := by
    unfold G
    rw [value,component_eq _ _ (Nat.zero_le _)]
    exact contDiffOn_rep E m hl hd (V x)
  have hV (i : Fin (m+1)) :
      ContDiff ℝ ∞ (fun x => coord E m i (V x)) := by
    let u (j : ℕ) (k : ℤ) := coord E m i (U j k)
    have hc (j k) : ‖u j k‖ ≤ size ε m (F j k) :=
      (norm_coord_le E m i (U j k)).trans (hn j k)
    have hv (x : ℝ) : coord E m i (V x) = ∑' n, shellValue u r (n+(p+1)) x := by
      unfold V
      rw [ContinuousLinearMap.map_tsum _ (ht x)]
      simp only [u,shellValue,map_sum,map_smul]
    simp_rw [hv]
    exact shell_smooth hρ hr hB hc hs
  have hg' : ContDiffOn ℝ m (fun z : Point => G z.1 z.2) (Set.univ ×ˢ E) := by
    refine GraphKernel.joint_of_vertical hl hd hg ?_
    intro i
    refine ⟨_,(hV i).of_le (by simp),?_⟩
    intro x y
    unfold G
    rw [value,component_eq _ _ (Nat.zero_le _)]
    exact coord_eq_deriv E m hl hd (V x) i y
  exact hg'.congr (fun z hz => (he z.1 ⟨z.2,hz.2⟩).symm)

end GsqgSingular.Carrier
