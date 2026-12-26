/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszEverywhere
public import GsqgSingular.BandSmoothShear
public import GsqgSingular.BandCenter

@[expose] public section

/-!
# Pointwise periodic shear and its compact scalar

A slightly enlarged central interval handles both seams in one chart.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz

variable {α q ε δ L y : ℝ} {φ f g : ℝ → ℝ}

theorem central_gap (hL : 10 < L) (hy : |y| < L/2+1) {j : ℤ} (hj : j ≠ 0) :
    4*|(j:ℝ)| ≤ |y+(j:ℝ)*L| := by
  have hL' : 0 < L := by linarith
  have hj' : 1 ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have hd : |(j:ℝ)*L| ≤ |y+(j:ℝ)*L| + |y| := by
    simpa using abs_sub (y+(j:ℝ)*L) y
  rw [abs_mul,abs_of_pos hL'] at hd
  linarith only [hd,hy,hj',hL,mul_nonneg (sub_nonneg.mpr hj')
    (sub_nonneg.mpr hL.le)]

theorem central_fold (hL : 10 < L) (hf : ∀ z, 5/4 ≤ |z| → f z = 0)
    (hy : |y| < L/2+1) : periodFold L f y = f y := by
  rw [periodFold,tsum_eq_single (0:ℤ)]
  · simp
  intro j hj
  apply hf
  have hj' : 1 ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
  linarith [central_gap hL hy hj]

theorem fold_local (hL : 10 < L) (y : ℝ) :
    ∃ i : ℤ, |y-(i:ℝ)*L| < L/2+1 ∧ ∀ f : ℝ → ℝ,
      periodFold L f = fun t => periodFold L f (t-(i:ℝ)*L) := by
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ioc (show 0 < L by linarith) y (-(L/2))
  rw [zsmul_eq_mul,show -(L/2)+L=L/2 by ring] at hi
  refine ⟨i,lt_of_le_of_lt (abs_le.mpr ⟨hi.1.le,hi.2⟩) (by linarith),fun f => ?_⟩
  funext t
  exact ((periodFold_periodic L f).sub_int_mul_eq i).symm

theorem fold_eq_near (hL : 10 < L) (hf : ∀ z, 5/4 ≤ |z| → f z = 0)
    {i : ℤ} (hy : |y-(i:ℝ)*L| < L/2+1)
    (he : periodFold L f = fun t => periodFold L f (t-(i:ℝ)*L)) :
    periodFold L f =ᶠ[𝓝 y] fun t => f (t-(i:ℝ)*L) := by
  have hc : Continuous fun t => |t-(i:ℝ)*L| := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hy)] with t ht
  exact (congrFun he t).trans (central_fold hL hf ht)

theorem fold_smooth (hL : 10 < L) (hf : ∀ z, 5/4 ≤ |z| → f z = 0)
    (hs : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (periodFold L f) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  obtain ⟨i,hi,he⟩ := fold_local hL t
  exact (hs.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
    (fold_eq_near hL hf hi (he f))

theorem fold_deriv (hL : 10 < L) (hf : ∀ z, 5/4 ≤ |z| → f z = 0)
    (hg : ∀ z, 5/4 ≤ |z| → g z = 0) (hd : ∀ z, HasDerivAt f (-(g z)) z)
    (t : ℝ) : HasDerivAt (periodFold L f) (-(periodFold L g t)) t := by
  obtain ⟨i,hi,he⟩ := fold_local hL t
  rw [(fold_eq_near hL hg hi (he g)).eq_of_nhds]
  apply HasDerivAt.congr_of_eventuallyEq _ (fold_eq_near hL hf hi (he f))
  simpa only [mul_one] using! (hd _).comp t ((hasDerivAt_id' t).sub_const ((i:ℝ)*L))

theorem periodicU_continuous (hq : q ∈ Ioo (0:ℝ) 1) (he : ε ≤ 1/4)
    (p : Band.Bump ε φ) (hL : 10 < L) :
    Continuous (periodicU (Band.density φ) q L) := by
  let _ := p.probability
  let f := Band.U (Band.density φ) q
  have hc : Continuous f := (p.shear_smooth hq).continuous
  let A := {z : ℝ | |z| < L/2+1}
  have ho : IsOpen A := isOpen_lt continuous_abs continuous_const
  let b (j : ℤ) := 3 * Band.d q * |(j:ℝ)|^(-q-1)
  have hs : Summable b := by
    unfold b
    apply Summable.mul_left
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using (Real.summable_nat_rpow.mpr (show -q-1 < -1 by linarith [hq.1]))
  have h₀ : ContinuousOn (periodFold L f) A := by
    have hd := Band.d_pos hq
    have ht : ContinuousOn (fun t => ∑' j : ℤ, if j = 0 then 0 else f (t+j*L)) A := by
      refine continuousOn_tsum (f:=fun (j : ℤ) t => if j = 0 then 0 else f (t+(j:ℝ)*L))
        ?_ hs ?_
      · intro j
        by_cases hj : j = 0
        · simp [hj,continuousOn_const]
        simp only [hj,ite_false]
        exact (hc.comp (continuous_id'.add continuous_const)).continuousOn
      · intro j t ht
        unfold b
        by_cases hj : j = 0
        · rw [ite_eq_left hj,norm_zero]
          positivity
        rw [ite_eq_right hj]
        have hj' : 1 ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
        have hh := central_gap hL ht hj
        refine (U_decay hq he p.profile (show 4 ≤ |t+(j:ℝ)*L| by linarith)).trans ?_
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by linarith)
          (by linarith) (by linarith [hq.1])) (by positivity)
    have he' : periodFold L f =
        fun t => f t + ∑' j : ℤ, if j = 0 then 0 else f (t+j*L) := by
      funext t
      have h : Summable (fun j : ℤ => f (t+j*L)) :=
        (periodicU_series hq he p.profile hL t).summable
      have hz : HasSum (fun j : ℤ => if j=0 then f t else 0) (f t) := hasSum_ite_eq _ _
      have heq : (fun j : ℤ => if j = 0 then 0 else f (t+j*L)) =
          (fun j : ℤ => f (t+j*L)) - (fun j => if j=0 then f t else 0) := by
        funext j
        by_cases hj : j = 0 <;> simp [hj]
      rw [heq,Pi.sub_def,h.tsum_sub hz.summable,hz.tsum_eq]
      unfold periodFold
      abel
    rw [he']
    exact hc.continuousOn.add ht
  refine continuous_iff_continuousAt.mpr fun y => ?_
  obtain ⟨i,hi,he'⟩ := fold_local hL y
  change ContinuousAt (periodFold L f) y
  rw [he' f]
  exact (h₀.continuousAt (ho.mem_nhds hi)).comp (f:=fun z => z-(i:ℝ)*L) (by fun_prop)

end GsqgSingular.Riesz
