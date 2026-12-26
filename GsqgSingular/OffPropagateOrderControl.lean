/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffPropagateOrder

@[expose] public section

/-! # Quantitative control at a decreasing real order -/

noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.OffCenter.Order

open Galerkin LogTriad UniformDecay

variable {α β μ s S t P : ℝ} {f : Field} {θ : Path} {u : Velocity}

def speed (α β μ : ℝ) : ℝ := (2-α) * 1024 * scale β μ

theorem speed_nonneg (hu : α ≤ 2) (hμ : 1 + β < μ) : 0 ≤ speed α β μ :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (by norm_num)) (scale_pos hμ).le

/-- The coefficient multiplying the physical time interval. -/
def loss (α β μ s : ℝ) (f : Field) : ℝ :=
  (2-α) * 1024 * embedding β μ * Real.sqrt (Real.exp (s-μ) * square s f)

theorem loss_eq (α β μ s : ℝ) (f : Field) :
    loss α β μ s f = speed α β μ * Real.sqrt (LogRate.energy s (fourier f)) := by
  unfold loss speed scale
  rw [energy_eq,show s - μ = -μ + s by ring,Real.exp_add,
    mul_assoc (Real.exp (-μ)),Real.sqrt_mul (Real.exp_pos _).le]
  ring

/-- At a first crossing of the upper level the mean value theorem
would give a strictly positive derivative before that crossing. -/
private theorem below {E d : ℝ → ℝ}
    (hd : ∀ r ∈ Icc 0 S, HasDerivWithinAt E (d r) (Icc 0 S) r)
    (hi : E 0 < P) (hb : ∀ r ∈ Ioo 0 S, E r < P → d r ≤ 0)
    (ht : t ∈ Icc 0 S) : E t < P := by
  by_contra! hn
  have hc : ContinuousOn E (Icc 0 S) := fun r hr => (hd r hr).continuousWithinAt
  have hk : IsCompact {r ∈ Icc 0 S | P ≤ E r} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le continuousOn_const hc) fun _ hr => hr.1
  obtain ⟨r,hr,first⟩ := hk.exists_isLeast ⟨t,ht,hn⟩
  have hr₀ : 0 < r := hr.1.1.lt_of_ne fun e => hi.not_ge (by rw [e]; exact hr.2)
  have hsub : Ioo 0 r ⊆ Ioo 0 S := Ioo_subset_Ioo_right hr.1.2
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope E d hr₀
    (hc.mono (Icc_subset_Icc_right hr.1.2))
    (fun y hy => (hd y (Ioo_subset_Icc_self (hsub hy))).hasDerivAt
      (Icc_mem_nhds hy.1 (hsub hy).2))
  have hneg := hb x (hsub hx) (lt_of_not_ge fun h =>
    hx.2.not_ge (first ⟨Ioo_subset_Icc_self (hsub hx),h⟩))
  exact hneg.not_gt ((div_pos (sub_pos.mpr (hi.trans_le hr.2)) (sub_pos.mpr hr₀)).trans_eq he.symm)

/-- The initial energy may vanish. Only the freely chosen upper
threshold P needs to be strictly positive. -/
theorem controlled (ha : 1 < α) (hu : α ≤ 2) (hb : α ≤ β) (hμ : 1 + β < μ)
    (hs : s ≤ 5) (h : Solves α f S θ u)
    (hp : Real.sqrt (LogRate.energy s (fourier f)) < P)
    (hS : speed α β μ * P * S ≤ s - μ) (ht : t ∈ Icc 0 S) :
    (wiener α (θ t)).toReal ≤ scale β μ * P := by
  let B := speed α β μ * P
  let r (z : ℝ) := s - B*z
  let E (z : ℝ) := LogRate.energy (r z) (fourier (θ z))
  let d (z : ℝ) := LogRate.rate α (r z) (fourier (θ z)) -
    B * LogRate.cost (r z) (fourier (θ z))
  have hp₀ : 0 < P := (Real.sqrt_nonneg _).trans_lt hp
  have hB : 0 ≤ B := mul_nonneg (speed_nonneg hu hμ) hp₀.le
  have hi : E 0 < P ^ 2 := by
    simpa only [E,r,mul_zero,sub_zero,h.initial] using (Real.sqrt_lt' hp₀).mp hp
  have hup (z : ℝ) (hz : z ∈ Icc 0 S) : r z ≤ 5 :=
    (sub_le_self s (mul_nonneg hB hz.1)).trans hs
  have hlo (z : ℝ) (hz : z ∈ Icc 0 S) : μ ≤ r z :=
    le_sub_comm.mpr ((mul_le_mul_of_nonneg_left hz.2 hB).trans hS)
  have hd (z : ℝ) (hz : z ∈ Icc 0 S) : HasDerivWithinAt E (d z) (Icc 0 S) z :=
    LogRate.derivative_from (s := s) hu h hB hup hz
  have hc (z : ℝ) (hz : z ∈ Icc 0 S) (he : E z < P ^ 2) :
      control α (fourier (θ z)) ≤ scale β μ * P :=
    (control_le ha hu hb hμ (hlo z hz) (hup z hz)
      (Synthesis.moments (Lifetime.slice h hz))).trans
        (mul_le_mul_of_nonneg_left ((Real.sqrt_lt' hp₀).mpr he).le (scale_pos hμ).le)
  have hn (z : ℝ) (hz : z ∈ Ioo 0 S) (he : E z < P ^ 2) : d z ≤ 0 := by
    have hz' := Ioo_subset_Icc_self hz
    have hr : 0 ≤ r z := by linarith only [ha,hb,hμ,hlo z hz']
    have he' := LogRate.abs_rate_le_nonneg ha hu hr (hup z hz')
      (Synthesis.moments (Lifetime.slice h hz')) (Synthesis.fourier_symmetric _)
    refine sub_nonpos.mpr ((le_abs_self _).trans (he'.trans
      (mul_le_mul_of_nonneg_right ?_ (LogRate.cost_nonneg _ _))))
    exact (mul_le_mul_of_nonneg_left (hc z hz' he)
      (mul_nonneg (sub_nonneg.mpr hu) (by norm_num : (0:ℝ) ≤ 1024))).trans_eq
      (by unfold B speed; ring)
  rw [← Wiener.tsum_eq ha hu (Lifetime.slice h ht)]
  exact hc t ht (below hd hi hn ht)

end GsqgSingular.OffCenter.Order
