/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphMask
public import GsqgSingular.Horizontal.LatticeInverse

@[expose] public section

/-!
# Exact separation on the entire circle

The closed-cell support estimate includes the two identified endpoints.
The next window equals one on every translate of the support by at most
one eighth of the spacing, including the support of every derivative.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet Capped

variable {G : Grid} {Δ x d : ℝ} {i : ℕ}

theorem eta_annulus (hΔ : 0 < Δ)
    (h₁ : ((i:ℝ)+2+1/8)*Δ ≤ |x|) (h₂ : |x| ≤ G.period-((i:ℝ)+2+1/8)*Δ) :
    eta G Δ i x = 0 := by
  rcases le_or_gt |x| (G.period/2) with hx|hx
  · exact eta_zero hΔ hx h₁
  have he : eta G Δ i |x| = eta G Δ i x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,eta_even G Δ i x]
  rw [← he,← (eta_periodic G Δ i).sub_eq |x|]
  have hr : 0 ≤ ((i:ℝ)+2+1/8)*Δ := by positivity
  have hz : |x|-G.period ≤ 0 := by linarith only [h₂,hr]
  apply eta_zero hΔ
  · rw [abs_of_nonpos hz]
    linarith only [hx]
  rw [abs_of_nonpos hz]
  linarith only [h₂]

theorem eta_closed_separation (G : Grid) (hΔ : 0 < Δ) (i : ℕ) :
    tsupport (eta G Δ i) ∩ Icc (-(G.period/2)) (G.period/2) ⊆
      Icc (-(((i:ℝ)+2+1/8)*Δ)) (((i:ℝ)+2+1/8)*Δ) := by
  rintro x ⟨hx,hx'⟩
  apply abs_le.mp
  by_contra! h
  have h' : |x| < G.period - ((i:ℝ)+2+1/8)*Δ := by linarith only [abs_le.mpr hx',h]
  apply absurd hx
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h),
    continuous_abs.continuousAt.eventually (gt_mem_nhds h')] with y h₁ h₂
  exact eta_annulus hΔ (le_of_lt h₁) (le_of_lt h₂)

theorem eta_shift_one (hΔ : 0 < Δ) (hfit : Fits G Δ (i+1))
    (hx : x ∈ tsupport (eta G Δ i)) (hd : |d| ≤ Δ/8) :
    eta G Δ (i+1) (x+d) = 1 := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico G.period_pos x (-(G.period/2))
  let z := k • G.period
  have hs : x-z ∈ tsupport (eta G Δ i) := by
    by_contra hn
    have h : eta G Δ i =ᶠ[𝓝 (x-z)] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
    have ht : Tendsto (fun y => y-z) (𝓝 x) (𝓝 (x-z)) :=
      (continuous_id.sub continuous_const).tendsto x
    apply absurd hx
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [ht.eventually h] with y hy
    rw [← (eta_periodic G Δ i).sub_zsmul_eq (x := y) k]
    exact hy
  have hz : x-z ∈ Icc (-(G.period/2)) (G.period/2) :=
    ⟨hk.1,by unfold z; linarith only [hk.2]⟩
  have hr : |x-z| ≤ ((i:ℝ)+2+1/8)*Δ :=
    abs_le.mpr (eta_closed_separation G hΔ i ⟨hs,hz⟩)
  have he : |x-z+d| ≤ ((i:ℝ)+2+1/4)*Δ :=
    (abs_add_le _ _).trans (by linarith only [hr,hd])
  have hu : |x-z+d| ≤ G.period/2 := by
    unfold Fits at hfit
    push_cast at hfit
    linarith only [he,hfit,hΔ]
  rw [← (eta_periodic G Δ (i+1)).sub_zsmul_eq (x := x+d) k,
    show x+d-k • G.period = x-z+d by unfold z; ring]
  exact eta_next_one hΔ hu he

theorem eta_absorb (hΔ : 0 < Δ) (hfit : Fits G Δ (i+1)) (x : ℝ)
    (hd : |d| ≤ Δ/8) :
    eta G Δ (i+1) (x+d) * eta G Δ i x = eta G Δ i x ∧
    eta G Δ (i+1) (x+d) * deriv (eta G Δ i) x = deriv (eta G Δ i) x := by
  by_cases hx : x ∈ tsupport (eta G Δ i)
  · simp [eta_shift_one hΔ hfit hx hd]
  have h := notMem_tsupport_iff_eventuallyEq.mp hx
  have hd' : deriv (eta G Δ i) x = 0 := by rw [h.deriv_eq]; simp
  simp [image_eq_zero_of_notMem_tsupport hx,hd']

namespace Admissible
variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
  {W : Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ} {K ρ B c B' c' : ℝ}
  (h : Admissible W K ρ)

theorem nested_mask (hΔ : 0 < Δ) (hb : CutBound G Δ i m K ρ B c)
    (hb' : CutBound G Δ (i+1) m K ρ B' c')
    (u : Space G (ENNReal.ofReal K) W E m) :
    let V := h.mask G E m (etaCoeff G Δ i) u
    let D := h.mask G E m (dxCoeff G (etaCoeff G Δ i)) u
    let W' := h.mask G E m (etaCoeff G Δ (i+1))
    W' V = V ∧ W' D = D := by
  have he (x : ℝ) := eta_absorb hΔ hb'.fits x
    (show |(0:ℝ)| ≤ Δ/8 by rw [abs_zero]; positivity)
  simp only [add_zero] at he
  constructor
  · refine ext_synth fun x t => ?_
    rw [h.eta_mask hb',h.eta_mask hb,smul_smul,← Complex.ofReal_mul,(he x).1]
  refine ext_synth fun x t => ?_
  rw [h.eta_mask hb',h.derivative_mask hb,smul_smul,← Complex.ofReal_mul,(he x).2]

end Admissible
end GsqgSingular.LateGraph
