/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszLinearSign
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-!
# The physical matrix of a real linear perturbation

For any smooth signed profile, independently of the spectral identity,
the off-diagonal entry at the origin has the stated sign. The bounds
are quantitative in the norms of the line product and in the wave
number. The matrix is that of the sum of two velocities at time zero.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace GsqgSingular.Riesz
open Stretch (entries Entries)
open GraphLevel (signedDensity)
open Synthesis (velocity)

variable {α δ L k c ε R h r : ℝ} {φ : ℝ → ℝ} {e F : ℝ → ℂ} {n : ℤ}

def linearMatrix (φ : ℝ → ℝ) (α L δ h : ℝ) (n : ℤ) (F : ℝ → ℂ) (r : ℝ) : Entries :=
  entries (fderiv ℝ (steadyVelocity φ α L δ + r • perturbationVelocity α δ h n F 0) 0)

theorem linearMatrix_eq (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : n ≠ 0) (s : Band.Scales (α-1) R ε) (p : Band.Bump ε φ)
    (hp : Function.Periodic F L) (hc : ContDiff ℝ ∞ F) (h r : ℝ) :
    let k := δ*n
    linearMatrix φ α L δ h n F r =
      ⟨-2*r*k * deriv (modeIm α L k F) 0,
       steadySlope φ α L + 2*r * deriv (deriv (modeRe α L k F)) 0,
       2*r*k^2 * modeRe α L k F 0,
       2*r*k * deriv (modeIm α L k F) 0⟩ := by
  intro k
  have h₀ : 10 < L := by linarith [two_le_pi]
  have hs : ContDiff ℝ ∞ (steadyVelocity φ α L δ) := by
    rw [steady_eq ha hu h₀ hδ hper s.thin p]
    exact Synthesis.velocity_smooth hu.le (steady_smooth h₀ hδ hper s.thin p)
  have hv := Synthesis.velocity_smooth hu.le (angular_smooth hδ hper hp hc α n)
  have hm := angular_matrix ha hu (show 0 < L by linarith) hδ hper hn hp hc
  have ha' := congrArg Entries.a hm
  have hb' := congrArg Entries.b hm
  have hc' := congrArg Entries.c hm
  have hd' := congrArg Entries.d hm
  simp only [entries] at ha' hb' hc' hd'
  rw [linearMatrix,perturbationVelocity,growth,mul_zero,exp_zero,mul_one,
    fderiv_add (hs.differentiable (by simp) 0) (((hv.differentiable
      (by simp) 0).const_smul (-2:ℝ)).const_smul r),fderiv_const_smul_field,
    fderiv_const_smul_field]
  have e₁ (A B : Point →L[ℝ] Point) (z : Point) : (A+B) z = A z + B z := rfl
  have e₂ (c : ℝ) (A : Point →L[ℝ] Point) (z : Point) : (c • A) z = c • A z := rfl
  simp only [entries,e₁,Pi.smul_apply,e₂,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,steady_matrix ha hu hL hδ hper s p,ha',hb',hc',hd',k]
  congr 1 <;> ring

theorem graphDensity_near (hL : 10 < L) (he : ε ≤ 1/10) (p : Band.Bump ε φ)
    (e : ℝ → ℂ) (y : ℝ) :
    ∃ t : ℝ, graphDensity φ L e =ᶠ[𝓝 y] fun u => graphProduct φ e (u-t) := by
  obtain ⟨i,hi,hu⟩ := fold_local hL y
  have hr := fold_eq_near hL (f:=fun x => (graphProduct φ e x).re)
    (fun x hx => by rw [graphProduct_zero he p e x hx]; rfl) hi (hu _)
  have hm := fold_eq_near hL (f:=fun x => (graphProduct φ e x).im)
    (fun x hx => by rw [graphProduct_zero he p e x hx]; rfl) hi (hu _)
  refine ⟨(i:ℝ)*L,?_⟩
  filter_upwards [hr,hm] with x hx hy
  rw [graphDensity,hx,hy,Complex.re_add_im]

theorem graph_action_bounds (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hk : 0 < k)
    (he : ε ≤ 1/10) (p : Band.Bump ε φ) (hc : ContDiff ℝ ∞ (graphProduct φ e))
    {A B D : ℝ} (hb : ∀ y, |(graphProduct φ e y).re| ≤ B)
    (hd : ∀ y, |deriv (fun t => (graphProduct φ e t).im) y| ≤ A)
    (hh : ∀ y, |deriv (deriv (fun t => (graphProduct φ e t).re)) y| ≤ D) (Y : ℝ) :
    let F := graphDensity φ L e
    |modeRe α L k F Y| ≤ k^(α-2)*B ∧
    |deriv (modeIm α L k F) Y| ≤ k^(α-2)*A ∧
    |deriv (deriv (modeRe α L k F)) Y| ≤ k^(α-2)*D := by
  refine harmonic_action_bounds ha hu (by linarith) hk (graphDensity_periodic _ _ _)
    (graphDensity_smooth hL he p hc) ?_ ?_ ?_ Y
  · intro y
    obtain ⟨t,ht⟩ := graphDensity_near hL he p e y
    rw [ht.eq_of_nhds]
    exact hb _
  · intro y
    obtain ⟨t,ht⟩ := graphDensity_near hL he p e y
    have ht' : (fun x => (graphDensity φ L e x).im) =ᶠ[𝓝 y]
        (fun x => (graphProduct φ e (x-t)).im) := ht.fun_comp Complex.im
    rw [ht'.deriv_eq,deriv_comp_sub_const (fun x => (graphProduct φ e x).im)]
    exact hd _
  · intro y
    obtain ⟨t,ht⟩ := graphDensity_near hL he p e y
    have ht' : (fun x => (graphDensity φ L e x).re) =ᶠ[𝓝 y]
        (fun x => (graphProduct φ e (x-t)).re) := ht.fun_comp Complex.re
    let g := fun x => (graphProduct φ e x).re
    rw [ht'.deriv.deriv_eq,show deriv (fun x => g (x-t)) = fun x => deriv g (x-t) from
      funext (deriv_comp_sub_const g t),deriv_comp_sub_const (deriv g)]
    exact hh _

/-- Scalar version of the physical shear and harmonic matrix bounds.
The derivatives here are taken before periodization. -/
theorem graph_matrix (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hk : 0 < δ*n) (hR : δ*n ≤ R)
    (s : Band.Scales (α-1) R ε) (p : Band.Bump ε φ)
    (hc : ContDiff ℝ ∞ (graphProduct φ e))
    (hr : ∀ y, signedDensity φ y ≠ 0 → e (-y) = -conj (e y))
    (hpos : 0 < c) (hmin : ∀ y ∈ Band.I ε, c ≤ (e y).re)
    {A B D : ℝ} (hb : ∀ y, |(graphProduct φ e y).re| ≤ B)
    (hd : ∀ y, |deriv (fun t => (graphProduct φ e t).im) y| ≤ A)
    (hh : ∀ y, |deriv (deriv (fun t => (graphProduct φ e t).re)) y| ≤ D)
    (h r : ℝ) :
    let k := δ*n
    let F := graphDensity φ L e
    let M := linearMatrix φ α L δ h n F r
    let P := modeRe α L k F 0
    modeIm α L k F 0 = 0 ∧
      0 < 2*Band.G (α-1) R 2*c ∧ 2*Band.G (α-1) R 2*c ≤ P ∧ P ≤ k^(α-2)*B ∧
      M.d = -M.a ∧ |M.a| ≤ 2*|r| * k*(k^(α-2)*A) ∧
      |M.b - Band.beta (Band.density φ) (α-1)| ≤
        20*Cboth α 2*δ^(α+1) + 2*|r| * (k^(α-2)*D) ∧
      M.c = 2*r*k^2*P ∧ (0 < r → 0 < M.c) := by
  intro k F M P
  have h₀ : 10 < L := by linarith [two_le_pi]
  have h₁ : 0 < L := by linarith
  have hn : n ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨hp,hp'⟩ := graph_center_lower ha hu h₀ s p hk hR hc hr hpos hmin
  obtain ⟨hb',hd',hh'⟩ := graph_action_bounds ha hu h₀ hk s.thin p hc hb hd hh 0
  have hP : 0 < P := hp.trans_le hp'
  have hβ : |steadySlope φ α L - Band.beta (Band.density φ) (α-1)| ≤
      20*Cboth α 2*δ^(α+1) := by
    refine (steady_slope ha hu hL s p).2.trans_eq ?_
    rw [(eq_div_iff h₁.ne').mpr hper,div_rpow two_pi_pos.le h₁.le,rpow_neg h₁.le,
      div_eq_mul_inv,mul_assoc]
  refine ⟨profileMode_real (graphDensity_symmetry h₀ s.thin p hr) α L k,hp,hp',
    (le_abs_self _).trans hb',?_⟩
  unfold M
  rw [linearMatrix_eq ha hu hL hδ hper hn s p (graphDensity_periodic _ _ _)
    (graphDensity_smooth h₀ s.thin p hc) h r]
  refine ⟨by dsimp only; ring,?_,?_,rfl,?_⟩
  · dsimp only
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left hd' (by positivity)
  · dsimp only
    rw [add_sub_right_comm]
    refine (abs_add_le _ _).trans (add_le_add hβ ?_)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left hh' (by positivity)
  · intro hx
    exact mul_pos (mul_pos (mul_pos (by norm_num) hx) (sq_pos_of_pos hk)) hP

end GsqgSingular.Riesz
