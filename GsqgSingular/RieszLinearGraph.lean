/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszLinearized

@[expose] public section

/-!
# Periodic graph eigenfunctions and nonzero physical modes

Only the product of the eigenfunction and the signed density is required
to be smooth on the line. The eigenfunction equation is imposed only at
nonzero density. The pointwise scalar equation follows on the full line.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace GsqgSingular.Riesz
open GraphLevel (signedDensity)

variable {α δ L h ε : ℝ} {φ : ℝ → ℝ} {e : ℝ → ℂ} {n : ℤ}

def graphProduct (φ : ℝ → ℝ) (e : ℝ → ℂ) (y : ℝ) := (signedDensity φ y:ℂ) * e y

def graphDensity (φ : ℝ → ℝ) (L : ℝ) (e : ℝ → ℂ) (y : ℝ) : ℂ :=
  (periodFold L (fun t => (graphProduct φ e t).re) y:ℂ) +
    (periodFold L (fun t => (graphProduct φ e t).im) y:ℂ) * Complex.I

def graphPotential (φ : ℝ → ℝ) (α L k : ℝ) (e : ℝ → ℂ) (Y : ℝ) :=
  ∫ y in segment L, (periodicBlock (α-1) L k (Y-y):ℂ) * graphProduct φ e y

def graphIdentity (φ : ℝ → ℝ) (α L k h : ℝ) (e : ℝ → ℂ) : Prop :=
  ∀ Y : ℝ, signedDensity φ Y ≠ 0 → (h:ℂ)*e Y = Complex.I*k *
    (-(shear φ α L Y:ℂ)*e Y + graphPotential φ α L k e Y)

theorem derivative_eq_signed (p : Band.Bump ε φ) :
    (fun z => -deriv (Band.b φ) z) = signedDensity φ := by
  funext z
  rw [(p.b_deriv z).deriv,neg_sub,signedDensity]

theorem graphProduct_zero (he : ε ≤ 1/10) (p : Band.Bump ε φ)
    (e : ℝ → ℂ) (y : ℝ) (hy : 5/4 ≤ |y|) : graphProduct φ e y = 0 := by
  simp only [graphProduct,← derivative_eq_signed p,b'_supported he p y hy,Complex.ofReal_zero,zero_mul]

theorem graphDensity_smooth (hL : 10 < L) (he : ε ≤ 1/10) (p : Band.Bump ε φ)
    (hc : ContDiff ℝ ∞ (graphProduct φ e)) : ContDiff ℝ ∞ (graphDensity φ L e) := by
  have hs := graphProduct_zero he p e
  have hr := fold_smooth hL (f:=fun t => (graphProduct φ e t).re) (fun y hy => by rw [hs y hy]; rfl) (Complex.reCLM.contDiff.comp hc)
  have hi := fold_smooth hL (f:=fun t => (graphProduct φ e t).im) (fun y hy => by rw [hs y hy]; rfl) (Complex.imCLM.contDiff.comp hc)
  exact (Complex.ofRealCLM.contDiff.comp hr).add
    ((Complex.ofRealCLM.contDiff.comp hi).mul contDiff_const)

theorem graphDensity_periodic (φ : ℝ → ℝ) (L : ℝ) (e : ℝ → ℂ) :
    Function.Periodic (graphDensity φ L e) L := by
  intro y
  simp only [graphDensity,periodFold_periodic L _ y]

theorem graphDensity_cell (hL : 10 < L) (he : ε ≤ 1/10) (p : Band.Bump ε φ)
    (e : ℝ → ℂ) {y : ℝ} (hy : |y| ≤ L/2) : graphDensity φ L e y = graphProduct φ e y := by
  have ht : |y| < L/2+1 := by linarith
  rw [graphDensity,central_fold hL (fun x hx => by rw [graphProduct_zero he p e x hx]; rfl) ht,
    central_fold hL (fun x hx => by rw [graphProduct_zero he p e x hx]; rfl) ht,
    Complex.re_add_im]

theorem graphDensity_symmetry (hL : 10 < L) (he : ε ≤ 1/10) (p : Band.Bump ε φ)
    (hr : ∀ y, signedDensity φ y ≠ 0 → e (-y) = -conj (e y)) (y : ℝ) :
    graphDensity φ L e (-y) = conj (graphDensity φ L e y) := by
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ioc (show 0 < L by linarith) y (-(L/2))
  have ht : |y-i • L| ≤ L/2 := abs_le.mpr ⟨hi.1.le,hi.2.trans_eq (by ring)⟩
  have hp := graphDensity_periodic φ L e
  rw [← hp.sub_zsmul_eq (x:=-y) (-i),← hp.sub_zsmul_eq (x:=y) i,
    show -y - (-i) • L = -(y-i • L) by rw [neg_smul]; abel,
    graphDensity_cell hL he p e (by rwa [abs_neg]),graphDensity_cell hL he p e ht]
  by_cases h : signedDensity φ (y-i • L) = 0
  · rw [graphProduct,graphProduct,GraphLevel.signedDensity_odd,h]
    simp
  rw [graphProduct,graphProduct,GraphLevel.signedDensity_odd,hr _ h]
  simp

theorem graphPotential_eq (hL : 10 < L) (he : ε ≤ 1/10) (p : Band.Bump ε φ)
    (α k : ℝ) (e : ℝ → ℂ) (Y : ℝ) :
    graphPotential φ α L k e Y = profileMode α L k (graphDensity φ L e) Y := by
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  rw [graphDensity_cell hL he p e (abs_le.mpr hy)]

theorem profileMode_periodic (α L k : ℝ) (F : ℝ → ℂ) :
    Function.Periodic (profileMode α L k F) L := by
  intro Y
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  rw [add_sub_right_comm,show periodicBlock (α-1) L k (Y-y+L) =
    periodicBlock (α-1) L k (Y-y) from periodFold_periodic L _ _]

theorem graphIdentity.spectral {k : ℝ} (hs : graphIdentity φ α L k h e)
    (hL : 10 < L) (he : ε ≤ 1/10) (p : Band.Bump ε φ) :
    spectralIdentity φ α L k h (graphDensity φ L e) := by
  intro Y
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ioc (show 0 < L by linarith) Y (-(L/2))
  let y := Y-i • L
  have ht : |y| ≤ L/2 := abs_le.mpr ⟨hi.1.le,hi.2.trans_eq (by ring)⟩
  have h₁ : Function.Periodic (shear φ α L) L := periodFold_periodic _ _
  have h₂ : Function.Periodic (densityDerivative φ L) L := periodFold_periodic _ _
  have h₃ : densityDerivative φ L y = signedDensity φ y :=
    (central_fold hL (b'_supported he p) (show |y| < L/2+1 by linarith)).trans
      (congrFun (derivative_eq_signed p) y)
  rw [← h₁.sub_zsmul_eq (x:=Y) i,← h₂.sub_zsmul_eq (x:=Y) i,
    ← (graphDensity_periodic φ L e).sub_zsmul_eq (x:=Y) i,
    ← (profileMode_periodic α L k (graphDensity φ L e)).sub_zsmul_eq (x:=Y) i,
    graphDensity_cell hL he p e ht,h₃,← graphPotential_eq hL he p,graphProduct]
  by_cases hz : signedDensity φ y = 0
  · simp only [hz,Complex.ofReal_zero,zero_mul,mul_zero,add_zero]
  linear_combination (signedDensity φ y:ℂ) * hs y hz

theorem graphIdentity.solution (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ)
    (hper : δ * L = 2*π) (hn : n ≠ 0) (he : ε ≤ 1/10) (p : Band.Bump ε φ)
    (hc : ContDiff ℝ ∞ (graphProduct φ e))
    (hr : ∀ y, signedDensity φ y ≠ 0 → e (-y) = -conj (e y))
    (hs : graphIdentity φ α L (δ*n) h e) :
    Linearized α (steadyScalar φ α L δ) (steadyVelocity φ α L δ)
      (perturbation α δ h n (graphDensity φ L e))
      (perturbationVelocity α δ h n (graphDensity φ L e)) :=
  linearized_solution ha hu hL hδ hper hn he p (graphDensity_periodic _ _ _)
    (graphDensity_smooth hL he p hc) (graphDensity_symmetry hL he p hr) (hs.spectral hL he p)

theorem pointwise_growth (hL : 10 < L) (hδ : 0 < δ) (he' : 0 < ε)
    (he : ε ≤ 1/10) (p : Band.Bump ε φ) (hp : 0 < (e 1).re) (α h : ℝ) (n : ℤ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ,
      perturbation α δ h n (graphDensity φ L e) t (0,δ) = -A * exp (h*t) := by
  have hφ : φ 1 ≠ 0 := (p.active 1).mpr (by simpa using he')
  have hs : 0 < signedDensity φ 1 := by
    rw [signedDensity,p.left_zero he (show (-1:ℝ) ≤ 0 by norm_num),sq (0:ℝ),zero_mul,sub_zero]
    exact sq_pos_of_ne_zero hφ
  refine ⟨2 * δ^α * signedDensity φ 1 * (e 1).re,by positivity,fun t => ?_⟩
  simp only [perturbation,growth,Pi.smul_apply,smul_eq_mul,angular_eq hδ,mul_zero,
    div_self hδ.ne',graphDensity_cell hL he p e (y:=1) (by rw [abs_one]; linarith),
    graphProduct,GraphKernel.phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
    Complex.re_ofReal_mul]
  ring

end GsqgSingular.Riesz
