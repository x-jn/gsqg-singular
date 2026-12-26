/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeExpansion

@[expose] public section

/-!
# Loss from discarding high input modes

Every frequency tuple is included in the reference value. With a gap
between two analytic radii, truncating all the inputs has an exponentially
small effect even on the low output modes to which large inputs cancel.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K J : ℝ≥0∞} {W V : Weights T} {U U' : ι → Weights T}
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {b a r d R : ℝ}

theorem Family.transport {F : Family G U W E m} {H : Family G U' V E m}
    (h : ∀ k, F.symbol k = H.symbol k)
    {u : ∀ i, Space G J (U i) E m} {v : ∀ i, Space G K (U' i) E m}
    (he : ∀ i j, coeff (u i) j = coeff (v i) j) (j : ℤ) :
    coeff (F.operator J u) j = coeff (H.operator K v) j := by
  have hv (k) : paths u k = paths v k := funext (fun i => he i _)
  have hs := F.coefficient u j
  simp only [h,hv] at hs
  exact hs.unique (H.coefficient v j)

theorem Expansion.transport {F : Expansion G W E m b a} {H : Expansion G V E m b a}
    (h : ∀ n k, (F.family n).symbol k = (H.family n).symbol k)
    {u : Space G J W E m} {v : Space G K V E m}
    (hu : a*‖u‖ < 1) (hv : a*‖v‖ < 1) (he : ∀ j, coeff u j = coeff v j) (j : ℤ) :
    coeff ((F.series J).sum u) j = coeff ((H.series K).sum v) j := by
  have hf := (atIndex G J W E m j).hasSum (F.hasSum hu)
  have hh := (atIndex G K V E m j).hasSum (H.hasSum hv)
  exact hf.tsum_eq.symm.trans ((tsum_congr fun n => Family.transport (h n)
    (u := fun _ => u) (v := fun _ => v) (fun _ => he) j).trans hh.tsum_eq)

/-- A one-sided radius gap. The polynomial scale may also be reduced. -/
structure Gap (W V : Weights T) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  scale : ∀ t, V.ω t ≤ W.ω t
  radius : ∀ t, V.ρ t + d ≤ W.ρ t
  time : ∀ t, W.w t ≤ V.w t

namespace Gap
variable (h : Gap W V d)

def mask (G : Grid) (K : ℝ≥0∞) (h : Gap W V d) : Mask G K K W V :=
  restrict G le_rfl h.scale
    (fun t => (le_add_of_nonneg_right h.nonneg).trans (h.radius t)) h.time

def weaken (h : Gap W V d) (u : Space G K W E m) := (mask G K h).map E m u

theorem coefficient (u : Space G K W E m) (j : ℤ) :
    coeff (h.weaken u) j = coeff u j := by
  rw [weaken, Mask.coefficient]
  exact one_smul ℂ _

theorem contract (u : Space G K W E m) : ‖h.weaken u‖ ≤ ‖u‖ :=
  ((h.mask G K).sum_bound u).trans_eq (one_mul _)

def low (h : Gap W V d) (R : ℝ) (u : Space G K W E m) :=
  (project G K V {j | |G.freq j| < R}).map E m (h.weaken u)

theorem tail (hR : 0 ≤ R) (u : Space G K W E m) :
    ‖h.weaken u - h.low R u‖ ≤ Real.exp (-(d * height K R)) * ‖u‖ := by
  let M := high G K h.nonneg hR h.scale h.radius h.time
  have he : h.weaken u - h.low R u = M.map E m u := by
    refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
    rw [coeff_sub, low, project_coeff, Mask.coefficient]
    by_cases hj : |G.freq j| < R
    · rw [indicator_of_mem (show j ∈ {l | |G.freq l| < R} from hj), sub_self]
      change (0 : Jet E m) = M.scalar j • coeff u j t
      simp [M,high,not_le.mpr hj]
    · rw [indicator_of_notMem (show j ∉ {l | |G.freq l| < R} from hj), sub_zero, h.coefficient]
      change coeff u j t = M.scalar j • coeff u j t
      simp [M,high,le_of_not_gt hj]
  rw [he]
  exact M.sum_bound u

/-- The input projection takes place in the smaller space. Equality of
symbols identifies the reference series with the full one in W. -/
theorem truncated {F : Expansion G W E m b a} {H : Expansion G V E m b a}
    (hs : ∀ n k, (F.family n).symbol k = (H.family n).symbol k)
    (hR : 0 ≤ R) (s : Set ℤ) (hr : a*r < 1) {u : Space G K W E m} (hu : ‖u‖ ≤ r) :
    ‖(project G K V s).map E m
        (h.weaken ((F.series K).sum u) - (H.series K).sum (h.low R u))‖ ≤
      Series.majorant (m+1) (b * 2^m * a) a r * (Real.exp (-(d * height K R)) * ‖u‖) := by
  have h₁ := (h.contract u).trans hu
  have h₂ : ‖h.low R u‖ ≤ r := (project_contract _ _).trans h₁
  have ha := F.A_nonneg
  have hb := F.B_nonneg
  have hr' := (norm_nonneg _).trans hu
  have he : h.weaken ((F.series K).sum u) = (H.series K).sum (h.weaken u) := by
    refine Capped.ext fun j => ?_
    rw [h.coefficient]
    exact Expansion.transport hs ((mul_le_mul_of_nonneg_left hu ha).trans_lt hr)
      ((mul_le_mul_of_nonneg_left h₁ ha).trans_lt hr) (fun i => (h.coefficient u i).symm) j
  rw [he]
  exact (H.project_lipschitz s hr h₁ h₂).trans (mul_le_mul_of_nonneg_left
    (h.tail hR u) (tsum_nonneg fun _ => by positivity))

end Gap
end GsqgSingular.Horizontal.Capped
