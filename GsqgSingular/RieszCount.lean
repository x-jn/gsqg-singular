/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszInteriorPhysical
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

/-!
# Independent growing waves in a common periodic linearization

The test operator adds left and right translates. Distinct positive
frequencies in a finite interval give distinct eigenvalues, even if
their temporal growth rates happen to agree.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open GraphKernel (phase)
open Band (Scales Bump density kc)

variable {α δ L b ε R : ℝ} {φ : ℝ → ℝ}

def translatePair (r : ℝ) : Module.End ℝ Field where
  toFun f z := f (z.1+r,z.2) + f (z.1-r,z.2)
  map_add' f g := by ext z; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext z; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring

theorem phase_pair (x r : ℝ) :
    phase (x+r) + phase (x-r) = (2*Real.cos r:ℝ) * phase x := by
  unfold phase
  rw [sub_eq_add_neg, Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul,
    Complex.exp_add,Complex.exp_add,Complex.exp_mul_I (r:ℂ),Complex.ofReal_neg,
    Complex.exp_mul_I (-(r:ℂ)),Complex.sin_neg,Complex.cos_neg]
  push_cast
  ring

theorem translatePair_perturbation (hδ : 0 < δ)
    (n : ℤ) (F : ℝ → ℂ) (α h t r : ℝ) :
    translatePair r (perturbation α δ h n F t) =
      (2*Real.cos (n*r)) • perturbation α δ h n F t := by
  funext z
  have he := congrArg Complex.re (congrArg (· * F (z.2/δ)) (phase_pair (n*z.1) (n*r)))
  rw [add_mul, mul_assoc ((2*Real.cos (n*r):ℝ):ℂ), Complex.add_re,Complex.re_ofReal_mul] at he
  simp only [translatePair, LinearMap.coe_mk, AddHom.coe_mk, perturbation,
    Pi.smul_apply, smul_eq_mul, angular_eq hδ, mul_add, mul_sub]
  rw [← mul_add,← mul_add,he]
  ring

theorem perturbation_independent {ι : Type*} (hδ : 0 < δ) (hb : 0 < b)
    (n : ι → ℤ) (hi : Function.Injective n) (hn : ∀ i, δ*n i ∈ Ioc 0 b)
    (F : ι → ℝ → ℂ) (h : ι → ℝ) (t : ℝ)
    (hw : ∀ i, perturbation α δ (h i) (n i) (F i) t ≠ 0) :
    LinearIndependent ℝ (fun i => perturbation α δ (h i) (n i) (F i) t) := by
  let r := δ*π/b
  have hr : 0 < r := by unfold r; positivity
  have hr' (i : ι) : (n i:ℝ)*r ∈ Icc 0 π := by
    have he : (n i:ℝ)*r = δ*n i*π/b := by unfold r; ring
    rw [he]
    exact ⟨(div_pos (mul_pos (hn i).1 pi_pos) hb).le,
      (div_le_iff₀ hb).mpr (by rw [mul_comm π]; gcongr; exact (hn i).2)⟩
  have hm : Function.Injective (fun i => 2*Real.cos ((n i:ℝ)*r)) := by
    intro i j h
    have he := Real.injOn_cos (hr' i) (hr' j)
      (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h)
    exact hi (Int.cast_injective (mul_right_cancel₀ hr.ne' he))
  apply (translatePair r).eigenvectors_linearIndependent' _ hm
  intro i
  exact ⟨Module.End.mem_eigenspace_iff.mpr
    (translatePair_perturbation hδ _ _ _ _ _ _),hw i⟩

theorem PhysicalMode.path {n : ℤ} {a : ℝ}
    (H : PhysicalMode φ α L δ ε n a) :
    ∃ F v, let w := perturbation α δ (δ*n*a) n F
           Linearized α (steadyScalar φ α L δ) (steadyVelocity φ α L δ) w v ∧
           (∀ t, w t ≠ 0) ∧
           ∃ z, Tendsto (fun t => |w t z|) atTop atTop := by
  obtain ⟨e,_,_,_,h,z,_,A,hA,he,ht⟩ := H
  refine ⟨_,_,h,?_,_,ht⟩
  intro t hn
  have hv := he t
  rw [hn, Pi.zero_apply] at hv
  exact (mul_ne_zero (exp_pos _).ne' hA) hv.symm

theorem common_modes {ι : Type*} (hδ : 0 < δ) (hb : 0 < b)
    (n : ι → ℤ) (hi : Function.Injective n) (hn : ∀ i, δ*n i ∈ Ioc 0 b)
    (a : ι → ℝ) (hm : ∀ i, PhysicalMode φ α L δ ε (n i) (a i)) :
    ∃ w : ι → Path, ∃ v : ι → Velocity,
      (∀ i, Linearized α (steadyScalar φ α L δ) (steadyVelocity φ α L δ) (w i) (v i)) ∧
      (∀ i t, w i t = exp (δ*n i*a i*t) • w i 0) ∧
      (∀ i, ∃ z, Tendsto (fun t => |w i t z|) atTop atTop) ∧
      (∀ t, LinearIndependent ℝ (fun i => w i t)) := by
  choose F v h using fun i => (hm i).path
  refine ⟨fun i => perturbation α δ (δ*n i*a i) (n i) (F i),v,
    fun i => (h i).1,?_,fun i => (h i).2.2,?_⟩
  · intro i t
    simp only [perturbation,growth,mul_zero,exp_zero,mul_one,smul_smul]
    rw [mul_comm]
  · exact fun t => perturbation_independent hδ hb n hi hn F _
      t (fun i => (h i).2.1 t)

/-- For any prescribed number of distinct modes there is a common smooth
nonlinear steady state on the square torus. Their scalar perturbations
are linearly independent at every time, including the initial time. -/
theorem arbitrarily_many_modes (ha : 1 < α) (hu : α < 2) (N : ℕ) :
    ∃ f u, mean f = 0 ∧ Function.Even f ∧
      (∀ T : ℝ, 0 < T → Solves α f T (fun _ => f) (fun _ => u)) ∧
      0 < (fderiv ℝ u 0 (0,1)).1 ∧
      ∃ (w : Fin N → Path) (v : Fin N → Velocity) (h : Fin N → ℝ),
        (∀ i, Linearized α f u (w i) (v i)) ∧ (∀ i, 0 < h i) ∧
        (∀ i t, w i t = exp (h i*t) • w i 0) ∧
        (∀ i, ∃ z, Tendsto (fun t => |w i t z|) atTop atTop) ∧
        (∀ t, LinearIndependent ℝ (fun i => w i t)) := by
  obtain ⟨φ,ε,R,_,_,hk,h⟩ := interior_instability ha hu
  let b := kc (density φ) (α-1) 0 / 2
  have hb : 0 < b := half_pos hk
  obtain ⟨c,hc,C,hC,hr⟩ := h b ⟨hb,half_lt_self hk⟩
  obtain ⟨L,hL,H⟩ := ((eventually_gt_atTop (2*π*N/b)).and hr).exists
  let δ := 2*π/L
  obtain ⟨hδ,hper,hmean,heven,hsol,hder,hm⟩ := H
  have hp : 0 < L := lt_of_le_of_lt (by positivity) hL
  let n (i : Fin N) : ℤ := i.val+1
  have hi : Function.Injective n := by
    intro i j he
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val:ℤ)+1 = (j.val:ℤ)+1 from he)
  have hn (i : Fin N) : δ*n i ∈ Ioc 0 b := by
    have hp' : (0:ℝ) < n i := by unfold n; positivity
    have ht : (n i:ℝ) ≤ N := by unfold n; exact_mod_cast i.isLt
    refine ⟨mul_pos hδ hp',(mul_le_mul_of_nonneg_left ht hδ.le).trans ?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm b]
    exact ((div_lt_iff₀ hb).mp hL).le
  choose a ha' using fun i => hm (n i) (hn i)
  obtain ⟨w,v,hw,ht,hz,hli⟩ := common_modes hδ hb n hi hn a (fun i => (ha' i).2.2)
  exact ⟨_,_,hmean,heven,hsol,hder,w,v,fun i => δ*n i*a i,hw,
    fun i => mul_pos (hn i).1 (ha' i).1,ht,hz,hli⟩

end GsqgSingular.Riesz
