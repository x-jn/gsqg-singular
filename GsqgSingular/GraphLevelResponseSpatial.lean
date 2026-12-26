/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseJet
public import GsqgSingular.GraphLevelResponseFirst
public import GsqgSingular.GraphLevelBoundedStep
public import GsqgSingular.GraphLevelIdentity

@[expose] public section

/-!
# Total-order Fourier bounds imply spatial bounds on the scaled graph

The horizontal derivative is taken with respect to X in x = ω(t) X.
No time derivatives, support restrictions on the frequencies, or upper
bound on the horizontal frequency scale enter this estimate.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)

variable {S ε : ℝ} {μ : Measure ℝ} {W : Weights (J S)} {m n : ℕ}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

theorem column_bound (h : 0 ≤ S) (u : Strip W μ ε m) (t : J S)
    (j : ℕ) (x y : ℝ) : ‖column h u j ((t,x),y)‖ ≤ W.w t * ‖u‖ := by
  rw [column,projIcc_of_mem h t.property,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((value_le _ _ _).trans
    ((norm_component_le _ _ _ _).trans (synth_norm u t x)))

theorem scaled_deriv (h : 0 ≤ S) (hn : n+1 ≤ m)
    (u : Strip W μ ε m) (t : J S) (x : ℝ) (y : domain ε) :
    HasDerivAt (fun r => column h u 0 ((t,W.ω t*r),y))
      (column h (scaledX hn u) 0 ((t,W.ω t*x),y)) x := by
  have hd := (column_horizontal h hn u t (W.ω t*x) y).comp x
    ((hasDerivAt_id' x).const_mul (W.ω t))
  simpa only [Function.comp_def,horizontal,projIcc_of_mem h t.property,
    mul_one,div_mul_cancel₀ _ (W.ω_pos t).ne'] using hd

theorem diff_bound {j a : ℕ} (hn : j+n+a ≤ m) (u : Strip W μ ε m) :
    ‖(W.diff (domain ε) hn).map μ u‖ ≤ ‖u‖ :=
  (((W.diff (domain ε) hn).map μ).le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((W.diff (domain ε) hn).map_norm μ))

theorem rescaled_to_order (h : 0 ≤ S) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hn : n ≤ m) (u : Strip W μ ε m) (t : J S) :
    Estimates.Bounded (univ ×ˢ domain ε) n (2^n * W.w t * ‖u‖)
      (Estimates.rescale (column h u 0) t (W.ω t)) := by
  induction n generalizing m with
  | zero =>
    refine ⟨?_,?_⟩
    · rw [Nat.cast_zero,contDiffOn_zero]
      let r := fun z : Point => ((t.val,W.ω t*z.1),z.2)
      have hc : Continuous r :=
        (continuous_const.prodMk (continuous_const.mul continuous_fst)).prodMk continuous_snd
      have hp : MapsTo r (univ ×ˢ domain ε) (shape (J S) (domain ε)) :=
        fun _ hz => ⟨⟨t.property,trivial⟩,hz.2⟩
      exact (column_continuous h u 0).comp hc.continuousOn hp
    · intro k hk z _
      rw [Nat.eq_zero_of_le_zero hk,norm_iteratedFDerivWithin_zero,pow_zero,one_mul]
      exact column_bound h u t _ _ _
  | succ n ih =>
    let D := (2:ℝ)^n * W.w t
    have hD : 0 ≤ D := mul_nonneg (by positivity) (W.w_pos _).le
    have hmap (v : Strip W μ ε n) (hv : ‖v‖ ≤ ‖u‖) :
        Estimates.Bounded (univ ×ˢ domain ε) n (D * ‖u‖)
          (Estimates.rescale (column h v 0) t (W.ω t)) :=
      (ih le_rfl v).enlarge (mul_le_mul_of_nonneg_left hv hD)
    have h₁ := hmap (scaledX hn u) (diff_bound (by omega : 0+n+1 ≤ m) u)
    have h₂ := hmap (verticalX hn u) (diff_bound (by omega : 1+n+0 ≤ m) u)
    rw [show (2:ℝ)^(n+1) * W.w t * ‖u‖ = D * ‖u‖ + D * ‖u‖ from by
      unfold D
      ring]
    refine Estimates.bounded_step (domain_geometry he he').2 ?_ h₁ h₂ ?_ ?_
    · intro z _
      have hd : W.w t ≤ D := le_mul_of_one_le_left (W.w_pos _).le
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
      exact (column_bound h u t _ _ _).trans
        ((mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans
          (le_add_of_nonneg_right (mul_nonneg hD (norm_nonneg _))))
    · exact fun x y hy => scaled_deriv h hn u t x ⟨y,hy⟩
    · intro x y hy
      have hd := column_vertical h he he' (by omega) u t (W.ω t*x) y hy
      rw [← verticalX_column h hn u] at hd
      exact hd

theorem rescaled_bound (h : 0 ≤ S) (he : 0 < ε) (he' : ε ≤ 1/10)
    (u : Strip W μ ε m) (t : J S) :
    Estimates.Bounded (Estimates.domain ε) m (2^m * W.w t * ‖u‖)
      (Estimates.rescale (column h u 0) t (W.ω t)) := by
  rw [Estimates.domain,bands_eq_domain]
  exact rescaled_to_order h he he' le_rfl u t

theorem shifted_bound (h : 0 ≤ S) (he : 0 < ε) (he' : ε ≤ 1/10)
    (u : Strip W μ ε m) {s : ℝ} (hs : s ∈ Icc (-S) 0) :
    Estimates.Bounded (Estimates.domain ε) m (2^m * W.w ⟨s+S,shift_mem hs⟩ * ‖u‖)
      (Estimates.rescale (shifted S (column h u 0)) s (W.ω ⟨s+S,shift_mem hs⟩)) :=
  rescaled_bound h he he' u ⟨s+S,shift_mem hs⟩

theorem rescaled_sub (h : 0 ≤ S) (he : 0 < ε) (he' : ε ≤ 1/10)
    (u v : Strip W μ ε m) (t : J S) :
    Estimates.Bounded (Estimates.domain ε) m (2^m * W.w t * ‖u-v‖)
      (Estimates.rescale (column h u 0) t (W.ω t) -
       Estimates.rescale (column h v 0) t (W.ω t)) := by
  apply (rescaled_bound h he he' (u-v) t).congr
  intro z hz
  let y : domain ε := ⟨z.2,bands_eq_domain ε ▸ (show z.2 ∈ bands ε from hz.2)⟩
  have hx := column_add h (u-v) v t (W.ω t*z.1) y
  rw [sub_add_cancel] at hx
  exact sub_eq_iff_eq_add.mpr hx

end GsqgSingular.GraphLevel.ErrorMode.Time
