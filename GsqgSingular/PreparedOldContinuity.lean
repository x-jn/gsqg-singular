/- Jianuo Xu. Adapted in part from x-jn/gsqg-blowup,
   Gsqg/ExteriorSmooth.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a.
   CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldGevrey
public import GsqgSingular.PreparedOldCoefficient

@[expose] public section

/-!
# Joint continuity on the closed input class

The topology controls evaluations of the original jets. First pass
to each Fourier integral by a uniform compactly supported majorant.
After projection a common finite set of integers controls any family
with physical mesh bounded away from zero.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld
open Causal.Exterior

variable {α D C d R Ξ : ℝ} {N : ℕ}

theorem class_data (q : Class α D C d R) (hR : 2 ≤ R) (hd : 0 < d)
    (hdr : d ≤ R) (hD : 0 < D) (hC : 1 ≤ C) (hN : 3 ≤ N) :
    Data (constant C) (R*D^(-(α-1)/2)) d R N (evalJets (potential q)) := by
  have hr : 0 < R := by linarith
  exact (gevrey q hR hd hdr hD hC).data hr (zero_le_one.trans (const_ge hC))
    (by positivity) hd hN

set_option maxHeartbeats 800000 in
theorem transform_joint (hR : 2 ≤ R) (hd : 0 < d) (hdr : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (j : ℕ) :
    Continuous fun p : Class α D C d R × ℝ =>
      transform (evalJets (potential p.1) j) p.2 := by
  let E := Class α D C d R
  let G := fun (q : E) => evalJets (potential q) j
  let A := constant C * (R*D^(-(α-1)/2)) * (constant C/d)^j * (Nat.factorial j : ℝ)^2
  let L := (Icc (-(2*R)) (2*R)).indicator (fun _ => A)
  have hL : Integrable L :=
    (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  have hφ (q : E) := gevrey q hR hd hdr hD hC
  have hbound (p : E) (x : ℝ) : ‖G p x‖ ≤ L x := by
    by_cases hx : x ∈ Icc (-(2*R)) (2*R)
    · rw [show L x = A from indicator_of_mem hx _]
      have h := (class_data p hR hd hdr hD hC (N := j+3) (by omega)).gevrey j (by omega) 0 x
      simpa [G,A] using h
    · have hz : G p x = 0 := by
        by_contra hn
        exact hx (((hφ p).slice j).support hn)
      simp [L,hx,hz]
  let k := fun (p : E × ℝ) (x : ℝ) => Complex.exp (-((p.2*x:ℝ):ℂ)*Complex.I) * G p.1 x
  refine continuous_of_dominated (F := k) ?_ ?_ hL ?_
  · intro p
    have he : Continuous (fun x : ℝ => Complex.exp (-((p.2*x:ℝ):ℂ)*Complex.I)) := by fun_prop
    exact (he.mul ((hφ p.1).slice j).smooth.continuous).aestronglyMeasurable
  · intro p
    filter_upwards with x
    simpa [k,Complex.norm_exp] using hbound p.1 x
  · filter_upwards with x
    have he : Continuous (fun p : E × ℝ => Complex.exp (-((p.2*x:ℝ):ℂ)*Complex.I)) := by fun_prop
    exact he.mul ((jets_continuous hR j x).comp continuous_fst)

variable {X : Type*} [TopologicalSpace X]
  {q : X → Class α D C d R} {h x y : X → ℝ} {z : X → ℂ}

theorem sample_continuous (hR : 2 ≤ R) (hd : 0 < d) (hdr : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hq : Continuous q) (hh : Continuous h)
    (j : ℕ) (n : ℤ) :
    Continuous fun t => sample (h t) (evalJets (potential (q t)) j) n := by
  exact (hh.div_const _).ofReal.mul ((transform_joint hR hd hdr hD hC j).comp
    (hq.prodMk (hh.mul continuous_const)))

theorem cut_continuous (hR : 2 ≤ R) (hd : 0 < d) (hdr : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hq : Continuous q) (hh : Continuous h)
    (Ξ : ℝ) (j : ℕ) (n : ℤ) :
    Continuous fun t => cut Ξ (h t) (evalJets (potential (q t)) j) n :=
  ((window_smooth Ξ).continuous.comp (hh.mul continuous_const)).ofReal.mul
    (sample_continuous hR hd hdr hD hC hq hh j n)

theorem sharpHat_continuous (hR : 2 ≤ R) (hd : 0 < d) (hdr : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hq : Continuous q) (hh : Continuous h)
    (hz : Continuous z) (N : ℕ) (Ξ : ℝ) (n : ℤ) (j : ℕ) :
    Continuous fun t =>
      iteratedDeriv j (sharpHat N Ξ (h t) (evalJets (potential (q t))) n) (z t) := by
  simp only [sharpHat,series_deriv_iter,series]
  exact continuous_finsetSum _ fun k _ =>
    ((hz.pow k).div_const _).mul (cut_continuous hR hd hdr hD hC hq hh Ξ (k+j) n)

theorem mixedHat_continuous (hR : 2 ≤ R) (hd : 0 < d) (hdr : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hq : Continuous q) (hh : Continuous h)
    (hz : Continuous z) (N : ℕ) (Ξ : ℝ) (n : ℤ) (i j : ℕ) :
    Continuous fun t =>
      mixedHat N Ξ (h t) (evalJets (potential (q t))) n i j (z t) :=
  (((hh.mul continuous_const).ofReal.mul continuous_const).pow i).mul
    (sharpHat_continuous hR hd hdr hD hC hq hh hz N Ξ n j)

theorem plane_mixed_continuous (hR : 2 ≤ R) (hd : 0 < d) (hdr : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hq : Continuous q) (hh : Continuous h)
    (hx : Continuous x) (hy : Continuous y) (N : ℕ) (hΞ : 0 < Ξ)
    {h₀ : ℝ} (hp : 0 < h₀) (hlo : ∀ t, h₀ ≤ h t) (i j : ℕ) :
    Continuous fun t =>
      mixed i j (plane N Ξ (h t) (potential (q t))) (x t,y t) := by
  let u := fun (t : X) (n : ℤ) =>
    mixedHat N Ξ (h t) (evalJets (potential (q t))) n i j (y t) * phase (h t) n (x t)
  have hu (n : ℤ) : Continuous (fun t => u t n) :=
    (mixedHat_continuous hR hd hdr hD hC hq hh hy.ofReal N Ξ n i j).mul
      (by unfold phase; fun_prop)
  have he (t : X) : mixed i j (plane N Ξ (h t) (potential (q t))) (x t,y t) =
      (∑ n ∈ modes Ξ h₀, u t n).re := by
    have hs : HasSum (u t)
        (mixed i j (plane N Ξ (h t) (potential (q t))) (x t,y t) : ℂ) :=
      plane_mixed_hasSum (fun k _ => (gevrey (q t) hR hd hdr hD hC).slice k)
        hΞ (hp.trans_le (hlo t)) i j (x t) (y t)
    have hv : HasSum (u t) (∑ n ∈ modes Ξ h₀, u t n) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      have ht := not_le.mp (fun h' => hn (mem_modes hp (hlo t) h'))
      unfold u
      rw [mixedHat_zero hΞ ht.le,zero_mul]
    exact congrArg Complex.re (hs.unique hv)
  simp_rw [he]
  exact (continuous_finsetSum (modes Ξ h₀) fun n _ => hu n).re

end GsqgSingular.PreparedOld
