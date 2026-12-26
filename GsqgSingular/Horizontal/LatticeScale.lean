/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticePhysical

@[expose] public section

/-!
# Relative scale variation for the actual graph increment

Only the horizontal scale changes. Both series are evaluated on the
same Fourier paths. Their difference has a bound in the initial
total-order norm, linear in the relative change of scale.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet GraphKernel

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {J K : ℝ≥0∞} {W V : Weights T} {U U' : ι → Weights T}
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {a b a' b' a'' b'' ε L η : ℝ}

/-- The same coefficients under two different choices of weights. -/
theorem synth_congr {u : Space G J W E m} {v : Space G K V E m}
    (h : ∀ j, coeff u j = coeff v j) (x : ℝ) (t : T) :
    synth G J W E m x t u = synth G K V E m x t v := by
  have hs := synth_hasSum u x t
  have he : wave u x t = wave v x t := by
    funext j
    rw [wave,wave,h]
  rw [he] at hs
  exact hs.unique (synth_hasSum v x t)

theorem Family.coeff_difference {F H : Family G U W E m} {F' : Family G U' V E m}
    (h : ∀ k, H.symbol k = F.symbol k - F'.symbol k)
    {u : ∀ i, Space G J (U i) E m} {v : ∀ i, Space G K (U' i) E m}
    (he : ∀ i j, coeff (u i) j = coeff (v i) j) (j : ℤ) :
    coeff (H.operator J u) j = coeff (F.operator J u) j - coeff (F'.operator K v) j := by
  have hv (k) : paths u k = paths v k := funext (fun i => he i _)
  have hf := (F.coefficient u j).sub (F'.coefficient v j)
  refine (H.coefficient u j).tsum_eq.symm.trans ((tsum_congr fun k => ?_).trans hf.tsum_eq)
  by_cases hj : j = ∑ i, k i <;> simp [h,hv,hj]

theorem Expansion.coeff_difference {F : Expansion G W E m b a} {H : Expansion G W E m b' a'}
    {F' : Expansion G V E m b'' a''}
    (h : ∀ n k, (H.family n).symbol k = (F.family n).symbol k - (F'.family n).symbol k)
    {u : Space G J W E m} {v : Space G K V E m}
    (hu : a*‖u‖ < 1) (hu' : a'*‖u‖ < 1) (hv : a''*‖v‖ < 1)
    (he : ∀ j, coeff u j = coeff v j) (j : ℤ) :
    coeff ((H.series J).sum u) j =
      coeff ((F.series J).sum u) j - coeff ((F'.series K).sum v) j := by
  have hf := ((atIndex G J W E m j).hasSum (F.hasSum hu)).sub
    ((atIndex G K V E m j).hasSum (F'.hasSum hv))
  have hh := (atIndex G J W E m j).hasSum (H.hasSum hu')
  exact hh.tsum_eq.symm.trans ((tsum_congr fun n => Family.coeff_difference (h n)
    (u := fun _ => u) (v := fun _ => v) (fun _ => he) j).trans hf.tsum_eq)

theorem A_double {ω ν : ℝ} (hω : 0 ≤ ω) (hν : 0 ≤ ν) (h : ν ≤ 2*ω)
    (k : ℝ) (u : Jet E m) : A ν k u ≤ 2^m * A ω k u := by
  have he : P ν k ≤ 2 * P ω k := by
    unfold P
    linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg k)]
  rw [A,A,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (pow_le_pow_left₀ (P_nonneg hν k) he _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (pow_nonneg (P_nonneg hω _) _)

def replaceScale (W V : Weights T) : Weights T :=
  { W with ω := V.ω, ω_pos := V.ω_pos }

def rescale (G : Grid) (K : ℝ≥0∞) (W V : Weights T) (E : Set ℝ) [CompactSpace E]
    (m : ℕ) (hr : ∀ t, V.ω t / W.ω t ∈ Icc (1/2:ℝ) 2) :
    Transform G K K W (replaceScale W V) E m m where
  symbol _ := LinearMap.id
  cost := 2^m
  nonneg := by positivity
  bound j v := by
    refine (atFreq (replaceScale W V) K (G.freq j)).envelope_le _ _
      (mul_nonneg (by positivity) (weight_nonneg _ _ _ _)) fun t => ?_
    let U := atFreq W K (G.freq j)
    have h := A_double (W.ω_pos t).le (V.ω_pos t).le
      ((div_le_iff₀ (W.ω_pos t)).mp (hr t).2) (G.freq j) (v t)
    refine (mul_le_mul_of_nonneg_left h (U.factor_pos (G.freq j) t).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (U.le_envelope _ _ _) (by positivity)

theorem rescale_coeff (hr : ∀ t, V.ω t / W.ω t ∈ Icc (1/2:ℝ) 2)
    (u : Space G K W E m) (j : ℤ) :
    coeff ((rescale G K W V E m hr).map u) j = coeff u j :=
  (rescale G K W V E m hr).coefficient u j

structure Variation (D : KernelData ε m) (W V : Weights T) (L η : ℝ) : Prop where
  cutoff : LogCutoff D.χ L
  nonneg : 0 ≤ η
  ratio : ∀ t, V.ω t / W.ω t ∈ Icc (1/2:ℝ) 2
  change : ∀ t, |V.ω t - W.ω t| ≤ η * W.ω t
  time : ∀ t, W.w t ≤ 1

namespace Variation
variable [FirstCountableTopology T] {D : KernelData ε m} (h : Variation D W V L η)

def expansion (G : Grid) (h : Variation D W V L η) :
    Expansion G W (domain ε) m (D.cost * (2*(5+L)*η)) 32 :=
  scale G W D h.time V h.cutoff h.nonneg h.ratio h.change

theorem lipschitz (s : Set ℤ) {u v : Space G K W (domain ε) m}
    (hu : ‖u‖ ≤ 1/64) (hv : ‖v‖ ≤ 1/64) :
    let P := (h.expansion G).series K
    ‖(project G K W s).map (domain ε) m (P.sum u - P.sum v)‖ ≤
      Series.majorant (m+1) (D.cost * (2*(5+L)) * 2^m * 32) 32 (1/64) * η * ‖u-v‖ := by
  refine ((h.expansion G).project_lipschitz s (by norm_num) hu hv).trans_eq ?_
  congr 1
  unfold Series.majorant
  rw [← tsum_mul_right]
  exact tsum_congr fun _ => by ring

set_option maxHeartbeats 1600000 in
/-- Agreement of the same analytic difference with the physical
potentials at both scales. The smallness hypothesis ensures absolute
convergence in each of the individual graph spaces. -/
theorem physical {q : ℝ → ℝ} (hq : D.q = fun y => (q y : ℂ))
    {κ : ℝ → ℝ → ℝ} (hκ : Agrees κ D.α D.c D.χ)
    {u : Space G K W (domain ε) m} (hu : 2^m * ‖u‖ ≤ 1/32)
    {t : T} {f : Field} (hf : Measurable f) (hrep : Represents u t f)
    (x : Point) (hx : x.2 ∈ domain ε) :
    observe G K W m t x.1 ⟨x.2,hx⟩ (((h.expansion G).series K).sum u) =
      ((GraphLevel.graphPotential κ (W.ω t) q f x -
        GraphLevel.graphPotential κ (W.ω t) q 0 x : ℝ) : ℂ) -
      ((GraphLevel.graphPotential κ (V.ω t) q f x -
        GraphLevel.graphPotential κ (V.ω t) q 0 x : ℝ) : ℂ) := by
  let M := rescale G K W V (domain ε) m h.ratio
  let v := M.map u
  have hm : (2:ℝ) ≤ 2^m := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ m from D.order)
  have hu' := (mul_le_mul_of_nonneg_right hm (norm_nonneg u)).trans hu
  have hv : ‖v‖ ≤ 1/32 := (M.bound_apply u).trans hu
  have hw' : ∀ t, (replaceScale W V).w t ≤ 1 := h.time
  have he (j : ℤ) : coeff u j = coeff v j := (rescale_coeff h.ratio u j).symm
  have hrep' : Represents v t f := by
    intro z hz
    rw [← synth_congr he]
    exact hrep z hz
  let F := graph G W D h.time
  let F' := graph G (replaceScale W V) D hw'
  let H := h.expansion G
  have hc (j : ℤ) : coeff ((F.series K).sum u - (H.series K).sum u) j =
      coeff ((F'.series K).sum v) j := by
    rw [coeff_sub, Expansion.coeff_difference (F := F) (F' := F') (H := H)
      (fun _ _ => rfl) (by linarith : 8 * ‖u‖ < 1) (by linarith) (by linarith : 8 * ‖v‖ < 1) he,
      sub_sub_cancel]
  let L₁ := observe G K W m t x.1 ⟨x.2,hx⟩
  let L₂ := observe G K (replaceScale W V) m t x.1 ⟨x.2,hx⟩
  have hobs : L₁ ((F.series K).sum u - (H.series K).sum u) = L₂ ((F'.series K).sum v) :=
    congrArg (coordCLM (domain ε) m 0 ⟨x.2,hx⟩) (synth_congr hc x.1 t)
  rw [map_sub] at hobs
  have hz := congrArg (fun z => L₁ ((F.series K).sum u) - z) hobs
  simp only [sub_sub_cancel] at hz
  exact hz.trans (congrArg₂ (· - ·)
    (graph_physical D hq hκ h.time (by linarith : ‖u‖ ≤ 1/32) hf hrep x hx)
    (graph_physical D hq hκ hw' hv hf hrep' x hx))

end Variation
end GsqgSingular.Horizontal.Capped
