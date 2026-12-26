/- Jianuo Xu. Adapted in part from x-jn/gsqg-blowup,
   Gsqg/ExteriorSmooth.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a.
   CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldTail
public import GsqgSingular.PreparedOldTaylor

@[expose] public section

/-!
# The projected polynomial on the plane

The trigonometric polynomial is real for real heights. All derivatives of the
resulting scalar are computed on physical space, before the change to x = λX.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff ComplexConjugate Topology
namespace GsqgSingular.PreparedOld
open GlobalEnergy

variable {N : ℕ} {Ξ h h₀ C B d R : ℝ} {G : Jets} {φ : Field}

def sharpHat (N : ℕ) (Ξ h : ℝ) (G : Jets) (n : ℤ) :=
  series (N+1) (fun q => cut Ξ h (G q) n)

def sharp (N : ℕ) (Ξ h : ℝ) (G : Jets) (x : ℝ) :=
  series (N+1) (fun q => low Ξ h (G q) x)

theorem sharpHat_formula (N : ℕ) (Ξ h : ℝ) (G : Jets) (n : ℤ) (z : ℂ) :
    sharpHat N Ξ h G n z =
      (window Ξ (h*n) : ℂ) * series (N+1) (fun q => sample h (G q) n) z := by
  rw [sharpHat,series,series,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sharpHat_zero (hΞ : 0 < Ξ) {n : ℤ} (hn : 2*Ξ ≤ |h*n|) :
    sharpHat N Ξ h G n = 0 := by
  funext z
  rw [sharpHat_formula,window_out hΞ hn,Complex.ofReal_zero,zero_mul,Pi.zero_apply]

theorem sharpHat_entire (N : ℕ) (Ξ h : ℝ) (G : Jets) (n : ℤ) :
    ContDiff ℂ ∞ (sharpHat N Ξ h G n) := smooth_series _ _

theorem sharp_eq_sum (hΞ : 0 < Ξ) (hh₀ : 0 < h₀) (hh : h₀ ≤ h)
    (N : ℕ) (G : Jets) (x : ℝ) (z : ℂ) :
    sharp N Ξ h G x z =
      ∑ n ∈ modes Ξ h₀, sharpHat N Ξ h G n z * phase h n x := by
  simp only [sharp,sharpHat,series,low_eq_sum hΞ hh₀ hh,Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem sharp_hasSum (hΞ : 0 < Ξ) (hh : 0 < h) (N : ℕ) (G : Jets)
    (x : ℝ) (z : ℂ) :
    HasSum (fun n : ℤ => sharpHat N Ξ h G n z * phase h n x) (sharp N Ξ h G x z) := by
  rw [sharp_eq_sum hΞ hh le_rfl]
  exact hasSum_sum_of_ne_finset_zero fun n hn => by
    simp [sharpHat_formula,window_zero hΞ hh le_rfl hn]

theorem sharp_periodic (hh : 0 < h) (N : ℕ) (Ξ : ℝ) (G : Jets) (z : ℂ) :
    Function.Periodic (fun x => sharp N Ξ h G x z) (2*π/h) := by
  intro x
  have he (q : ℕ) := low_periodic hh Ξ (G q) x
  simp only [sharp,he]

theorem mixed_sharp (hG : ∀ q ≤ N, Slice R (G q))
    (hΞ : 0 < Ξ) (hh : 0 < h) (i j : ℕ) (x y : ℝ) :
    iteratedDeriv i (fun v => iteratedDeriv j (fun w : ℝ => sharp N Ξ h G v w) y) x =
      series (N+1-j) (fun q => low Ξ h (iteratedDeriv i (G (q+j))) x) y := by
  induction i generalizing x with
  | zero => simp only [iteratedDeriv_zero,sharp,series_iter]
  | succ i ih =>
    rw [iteratedDeriv_succ,funext ih]
    unfold series
    refine HasDerivAt.deriv (HasDerivAt.fun_sum fun q hq => ?_)
    have hj := Finset.mem_range.mp hq
    dsimp only
    rw [iteratedDeriv_succ]
    exact (low_deriv hΞ hh ((hG (q+j) (by omega)).iter i) x).const_mul _

theorem jet_flip (he : ∀ z, φ (-z) = φ z) (j : ℕ) (x : ℝ) :
    evalJets φ j (-x) = (-1:ℂ)^j * evalJets φ j x := by
  have h : (fun y => φ (-x,y)) = fun y => φ (x,-y) := by
    funext y
    simpa using he (x,-y)
  rw [evalJets,h,iteratedDeriv_comp_neg j (fun t => φ (x,t)) 0,neg_zero,smul_eq_mul]
  simp [evalJets]

theorem sharp_real (N : ℕ) (Ξ h : ℝ) (φ : Field) (x y : ℝ) :
    conj (sharp N Ξ h (evalJets φ) x y) = sharp N Ξ h (evalJets φ) x y := by
  unfold sharp series
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  have he : (fun t => conj (evalJets φ q t)) = evalJets φ q :=
    funext fun t => Complex.conj_ofReal _
  simp only [map_mul,map_div₀,map_pow,Complex.conj_ofReal,map_natCast,low_conj,he]

theorem sharp_even (he : ∀ z, φ (-z) = φ z) (N : ℕ) (Ξ h : ℝ) (x y : ℝ) :
    sharp N Ξ h (evalJets φ) (-x) (-y) = sharp N Ξ h (evalJets φ) x y := by
  unfold sharp series
  apply Finset.sum_congr rfl
  intro q _
  dsimp only
  rw [low_flip,show (fun t => evalJets φ q (-t)) =
        (fun t => (-1:ℂ)^q * evalJets φ q t) from funext (jet_flip he q),
      low_mul,neg_pow]
  rw [show ∀ a b c d : ℂ, a*b/c*(a*d) = (a*a)*(b/c*d) from fun _ _ _ _ => by ring,
    ← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

def plane (N : ℕ) (Ξ h : ℝ) (φ : Field) : Field := fun z =>
  (sharp N Ξ h (evalJets φ) z.1 z.2).re

theorem plane_repr (N : ℕ) (Ξ h : ℝ) (φ : Field) (x y : ℝ) :
    (plane N Ξ h φ (x,y) : ℂ) = sharp N Ξ h (evalJets φ) x y :=
  Complex.conj_eq_iff_re.mp (sharp_real N Ξ h φ x y)

theorem plane_even (he : ∀ z, φ (-z) = φ z) (N : ℕ) (Ξ h : ℝ) (z : Point) :
    plane N Ξ h φ (-z) = plane N Ξ h φ z := by
  apply Complex.ofReal_injective
  rcases z with ⟨x,y⟩
  change (plane N Ξ h φ (-x,-y):ℂ) = _
  rw [plane_repr,plane_repr,Complex.ofReal_neg,sharp_even he]

theorem plane_periodic (hh : 0 < h) (N : ℕ) (Ξ : ℝ) (φ : Field) (y : ℝ) :
    Function.Periodic (fun x => plane N Ξ h φ (x,y)) (2*π/h) :=
  fun x => congrArg Complex.re (sharp_periodic hh N Ξ (evalJets φ) y x)

theorem plane_smooth (hΞ : 0 < Ξ) (hh : 0 < h) (N : ℕ) (φ : Field) :
    ContDiff ℝ ∞ (plane N Ξ h φ) := by
  unfold plane sharp series
  apply Complex.reCLM.contDiff.comp
  apply ContDiff.sum
  intro q _
  exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow q |>.div_const _).mul
    ((low_smooth hΞ hh (evalJets φ q)).comp contDiff_fst)

private theorem cast_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (fun t => (f t:ℂ)) = fun t => Complex.ofReal (iteratedDeriv n f t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv n (by simp) x).hasDerivAt.ofReal_comp.deriv

theorem cast_mixed (hf : ContDiff ℝ ∞ φ) (i j : ℕ) (x y : ℝ) :
    (mixed i j φ (x,y) : ℂ) =
      iteratedDeriv i (fun v => iteratedDeriv j (fun w : ℝ => (φ (v,w) : ℂ)) y) x := by
  have he (v : ℝ) : iteratedDeriv j (fun w : ℝ => (φ (v,w) : ℂ)) y =
      (mixed 0 j φ (v,y):ℂ) := by
    rw [cast_deriv (f := fun w => φ (v,w)) (hf.comp (contDiff_const.prodMk contDiff_id))]
    simpa [mixed] using congrArg Complex.ofReal (vertical_mixed hf 0 0 j v y)
  simp_rw [he]
  rw [cast_deriv (f := fun v => mixed 0 j φ (v,y))
    ((smooth_mixed hf 0 j).comp (contDiff_id.prodMk contDiff_const))]
  have hv (t : ℝ) : mixed 0 j φ (t,y) =
      iteratedDeriv j (fun v => φ (t,v)) y := by
    simpa [mixed] using (vertical_mixed hf 0 0 j t y).symm
  simp_rw [hv]
  rw [mixed_slice hf]

theorem plane_mixed (hG : ∀ q ≤ N, Slice R (evalJets φ q))
    (hΞ : 0 < Ξ) (hh : 0 < h) (i j : ℕ) (x y : ℝ) :
    (mixed i j (plane N Ξ h φ) (x,y) : ℂ) =
      series (N+1-j) (fun q => low Ξ h (iteratedDeriv i (evalJets φ (q+j))) x) y := by
  rw [cast_mixed (plane_smooth hΞ hh N φ)]
  simp_rw [plane_repr]
  exact mixed_sharp hG hΞ hh i j x y

def errorBudget (C B R Ξ : ℝ) (N : ℕ) :=
  exp 2 * (C*B+16*(2*R*C*B)*Ξ) * exp (-2*N)

theorem Potential.approximate (hφ : Potential C B d R φ)
    (hD : Data C B d R N (evalJets φ)) (hsc : Scales C d Ξ N)
    (hh : 0 < h) (hhΞ : h ≤ Ξ) (hcell : 4*R < 2*π/h)
    {i j : ℕ} (hi : i+2 ≤ N) (hj : j ≤ N)
    {x y : ℝ} (hx : |x| ≤ 2*R) (hy : |y| ≤ 2) :
    |mixed i j φ (x,y) - mixed i j (plane N Ξ h φ) (x,y)| ≤
      errorBudget C B R Ξ N := by
  have hR := hD.pos
  have hC := hD.C_nonneg
  have hB := hD.B_nonneg
  have hΞ := hsc.pos
  have hT := hφ.taylor hC hB hD.d_pos hsc (i := i) (by omega) hj x hy
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    plane_mixed hD.slice hΞ hh]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (d := exp 2 * (16*(2*R*C*B)*Ξ*exp (-2*N))) hT ?_).trans_eq ?_)
  · rw [series_sub]
    apply series_le (by simpa [Real.norm_eq_abs] using hy)
      (by positivity : 0 ≤ 16*(2*R*C*B)*Ξ*exp (-2*N))
    intro k hk
    have hkj : k+j ≤ N := by omega
    exact (hD.gevrey _ hkj).truncation (hD.slice _ hkj) hR hC hB hD.d_pos
      hsc hh hhΞ hcell hkj hi hx
  · unfold errorBudget
    ring

end GsqgSingular.PreparedOld
