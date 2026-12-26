/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyTuning
public import GsqgSingular.EarlyProfileActive

@[expose] public section

/-!
# The regularized profile on the physical interval

There is one forcing and one transport field. The pointwise coefficients
are definitionally those of the characteristic construction. The drift
estimate on the support is only needed on a terminal interval satisfying
the bootstrap bound on first derivatives.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace GsqgSingular.EarlyEnergy
open StripTimes PacketBudget
open EarlyKernel (cost kc εc)
open GlobalEnergy (Word jet step SupBound)
open EarlyProfile (Spatial CompactSlab Margins cutoff)

structure Stream where
  χ : ℝ → ℝ
  shear : ℝ → ℝ
  ν : ℝ → ℝ
  Wb : Path
  O : Velocity
  Y : Velocity

namespace Stream

variable (s : Stream) (p : Tuning) (l : ℝ) (W : Path)

def sample (t : ℝ) : Input :=
  ⟨p.α,p.M l,p.d l,s.χ t,s.shear t,s.ν t,cutoff (edgeRadius p.α l),s.Wb t,s.O t,s.Y t⟩

def vel : Velocity :=
  EarlyProfile.driftEarly p.α (p.d l) (p.M l) (edgeRadius p.α l)
    s.χ s.shear s.ν s.Wb s.O s.Y W

def force : Velocity :=
  EarlyProfile.forcing s.Y s.ν (cutoff (edgeRadius p.α l))
    (kc p.α (p.d l) (εc p.α (p.M l))) (W-s.Wb)

def src := EarlyProfile.source (s.vel p l W) (s.force p l W) s.Wb (W-s.Wb)
def dt := EarlyProfile.rightHandSide (s.vel p l W) W

theorem vel_eq (t : ℝ) : s.vel p l W t = (s.sample p l t).vel ((W-s.Wb) t) := rfl
theorem src_eq (t : ℝ) : s.src p l W t = (s.sample p l t).source ((W-s.Wb) t) := rfl

def residual (V Y : Velocity) : Path :=
  fun t => (s.sample p l t).residual (V t) (Y t) (W t) (s.dt p l W t)

structure Calibrated (k : Clock) : Prop where
  time : k.T ≤ nextScale l ^ 40
  number : k.N = q l ^ 5
  ratio : k.P = l^2
  max : k.S = q l ^ 4
  chi : k.χ = s.χ
  caps : ∀ t ∈ Icc 0 k.T, Caps p.m (k.p t) (k.h t) (p.A l)
  gain : ∀ t ∈ Icc 0 k.T, s.ν t * k.h t ^ (1-p.α) ≤ q l ^ (-992:ℝ)

structure Regular (S : ℝ) : Prop where
  spatial : Spatial S (p.m+1) (W-s.Wb)
  src : Spatial S p.m (s.src p l W)
  compact : CompactSlab S (W-s.Wb)
  transport : EarlyProfile.Transport S (s.vel p l W) W
  difference : EarlyProfile.Difference S (s.vel p l W) (s.force p l W) s.Wb (W-s.Wb)

structure WithTrace (S : ℝ) : Prop where
  trace : Localized p.m (p.R l) (p.Y l) ((W-s.Wb) S)
  data : ∀ t ∈ Icc 0 S, (s.sample p l t).Bounds p.m (p.R l) p.D p.L (p.B₀ l) (p.Y l)
  shear : ∀ t ∈ Icc 0 S, |s.shear t| ≤ q l ^ 3
  drift : ∀ t ∈ Icc 0 S,
    (∀ r ∈ Icc t S, ∀ i y, |step 1 i ((W-s.Wb) r) y| ≤ 1) →
    ∀ x ∈ tsupport ((W-s.Wb) t), |(s.vel p l W t x).1 - 2*s.χ t*x.1| ≤ q l ^ 4

variable {s : Stream} {p : Tuning} {l : ℝ} {W : Path} {k : Clock} {t : ℝ}

theorem Regular.evolution (h : s.Regular p l W k.T) (hr : p.Ready l)
    (hc : s.Calibrated p l k) :
    Evolution k p.m (W-s.Wb) (s.src p l W) (4*p.R l) (p.d l) (p.A l) :=
  ⟨p.order,hr.d₁,h.spatial,h.src,h.compact,h.difference,hc.caps⟩

def costs (p : Tuning) (l : ℝ) (k : Clock) (t : ℝ) : Costs :=
  ⟨q l ^ (-990:ℝ), p.D, p.L, cost p.α, cost p.α * k.h t ^ (1-p.α),
    p.R l, p.Y₁ l, q l ^ 4⟩

theorem Calibrated.nu (hc : s.Calibrated p l k) (ht : t ∈ Icc 0 k.T)
    (hν : 0 ≤ s.ν t) : s.ν t ≤ q l ^ (-992:ℝ) :=
  gain_nu p.lower (k.h_pos ht) (k.scale ht).small hν (hc.gain t ht)

theorem Calibrated.nu_one (hc : s.Calibrated p l k) (ht : t ∈ Icc 0 k.T)
    (hν : 0 ≤ s.ν t) : s.ν t ≤ 1 :=
  (hc.nu ht hν).trans (Real.rpow_le_one_of_one_le_of_nonpos (q_ge_one _) (by norm_num))

theorem Calibrated.sum (hc : s.Calibrated p l k) (ht : t ∈ Icc 0 k.T)
    (hν : 0 ≤ s.ν t) :
    s.ν t * ((costs p l k t).C + (costs p l k t).J) ≤
      2*(costs p l k t).C*q l ^ (-990:ℝ) :=
  gain_sum p.lower (k.h_pos ht) (k.scale ht).small hν p.cost₀
    ((hc.gain t ht).trans (Real.rpow_le_rpow_of_exponent_le (q_ge_one _) (by norm_num)))

theorem Calibrated.linear (hc : s.Calibrated p l k) (hr : p.Ready l)
    (ht : t ∈ Icc 0 k.T) (hν : 0 ≤ s.ν t) (hy : |s.shear t| ≤ q l ^ 3) :
    modes p.m * (costs p l k t).linear p.m k.P k.N (k.N*k.S) (p.d l) (s.shear t) (s.ν t)
      ≤ p.linear l := by
  rw [hc.ratio,hc.number,hc.max,Tuning.linear,Tuning.lin,mul_assoc]
  exact mul_le_mul_of_nonneg_left (linear_cost (c := costs p l k t)
    (q_ge_one l) (sq_nonneg _) hr.power p.cost₀ p.cut p.slow₀ le_rfl (hc.sum ht hν) hy
    le_rfl hr.size) (modes_nonneg _)

theorem Calibrated.quadratic (hc : s.Calibrated p l k) (hr : p.Ready l)
    (ht : t ∈ Icc 0 k.T) (hν : 0 ≤ s.ν t) :
    modes p.m * (costs p l k t).quadratic p.m (s.ν t) (p.A l) ≤ p.quadratic l := by
  rw [Tuning.quadratic,Tuning.quad,mul_assoc]
  exact mul_le_mul_of_nonneg_left (quadratic_cost (c := costs p l k t)
    (q_ge_one l) p.cost₀ p.cut hr.A₁ (hc.nu_one ht hν) (hc.sum ht hν) _) (modes_nonneg _)

theorem WithTrace.good (h : s.WithTrace p l W k.T) (hr : p.Ready l)
    (hc : s.Calibrated p l k) (he : s.Regular p l W k.T) (ht : t ∈ Icc 0 k.T) :
    Good ((he.evolution hr hc).slice ht) (s.sample p l t).coeffs (costs p l k t) := by
  have h₁ := h.data t ht
  have hd := hr.drift _ (hc.nu ht h₁.nu)
  refine h₁.good _ rfl rfl hr.known hd ?_ _
  intro z hz
  have hR := p.R₀ l
  exact exponential_one (zero_lt_one.trans_le hr.d₁) (k.K_low ht) z (by linarith only [hR,hz])

theorem WithTrace.horizontal (h : s.WithTrace p l W k.T) (hr : p.Ready l)
    (he : s.Regular p l W k.T) (ht : t ∈ Icc 0 k.T)
    (hs : ∀ r ∈ Icc t k.T, SupBound 1 2 ((W-s.Wb) r) 1) :
    ∀ x ∈ tsupport ((W-s.Wb) t),
      |(s.sample p l t).coeffs.V ((W-s.Wb) t) false x - 2*(s.sample p l t).χ*x.1| ≤
        (costs p l k t).Z := by
  intro x hx
  rw [← (s.sample p l t).velocity_component (zero_lt_one.trans_le hr.d₁)
    (he.spatial.1 t ht).continuous]
  exact h.drift t ht (fun r h' i y => hs r h' [i] (by simp) y) x hx

end Stream

end GsqgSingular.EarlyEnergy
