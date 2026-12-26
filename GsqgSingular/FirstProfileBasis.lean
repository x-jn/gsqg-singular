/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileTorus
public import GsqgSingular.CarrierBudget
public import GsqgSingular.PacketBudgetCarrier

@[expose] public section

/-!
# The common spectral choice on the first torus

One tuned wave supplies the graph carrier, its uniform constants, and
the lower bound needed at the center. The same frequency determines
the physical width and period through the rounded lattice count.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter GraphLevel.ErrorMode FirstScale PacketBudget
open scoped Real Topology

variable {α e R f L κ : ℝ} {φ : ℝ → ℝ} {p : ℕ} {d : coefficientData}
  {u : ℝ → ℂ} {Z : Carrier.Coeff}

def threshold (α : ℝ) (h : Band.Bump e φ) :=
  letI := h.probability
  Band.kc (Band.density φ) (α-1) 0

def bottom (α : ℝ) (h : Band.Bump e φ) := 3/4 * threshold α h

theorem bottom_pos (s : Band.Scales (α-1) R e) (h : Band.Bump e φ) :
    0 < bottom α h := by
  let _ := h.probability
  exact mul_pos (by norm_num) (Band.kc_pos s h.profile le_rfl (Band.Bstar_pos s h.profile))

theorem interval (s : Band.Scales (α-1) R e) (h : Band.Bump e φ) :
    bottom α h ≤ threshold α h := by
  have h₀ := bottom_pos s h
  unfold bottom at h₀ ⊢
  linarith

structure Choice (α R L κ : ℝ) (h : Band.Bump e φ) (p : ℕ) (d : coefficientData)
    (f : ℝ) (u : ℝ → ℂ) (Z : Carrier.Coeff) : Prop where
  region : Carrier.Region α e f φ
  band : f ∈ Icc (bottom α h) (threshold α h)
  mode : Band.SmoothWave e φ (α-1) f (L^(-40:ℝ)) u
  resolves : Carrier.Resolves α e f (L^(-40:ℝ)) φ
  carrier : Carrier.Solution α e f (L^(-40:ℝ)) φ u p Z
  entries : Carrier.Controlled p e (L^(-40:ℝ)) Z d
  floor : ∀ y ∈ Band.I e, κ ≤ (u y).re
  tuned :
    letI := h.probability
    Hyperplane.Tuned (Band.density φ) (α-1) R (L^(-40:ℝ)) f ∧
    Band.tauSq (Band.density φ) (α-1) f 0 = (L^(-40:ℝ))^2 ∧
    Band.sigma (Band.density φ) (α-1) f 0 = f * L^(-40:ℝ)
  count : 0 < waveCount α L
  small : width α L f ≤ 1
  period : Period α (height α L f) (width α L f)

theorem Choice.pos {h : Band.Bump e φ} (s : Band.Scales (α-1) R e)
    (a : Choice α R L κ h p d f u Z) : 0 < f :=
  (bottom_pos s h).trans_le a.band.1

set_option maxHeartbeats 900000 in
theorem basis (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R e)
    (h : Band.Bump e φ) (hp : 1 ≤ p) :
    ∃ (κ : ℝ) (d : coefficientData), 0 < κ ∧ (∀ i, ∀ z ∈ Carrier.pairs p, 0 ≤ d i z) ∧
    ∀ᶠ b : ℝ in atTop, ∃ f u Z, Choice α R (Scales.L b 0) κ h p d f u Z := by
  let _ := h.probability
  obtain ⟨μ₀,Ω,κ,d,hμ₀,_,hκ,hd,H⟩ := Carrier.controlled_family s h hp
  refine ⟨κ,d,hκ,hd,?_⟩
  have hL : Tendsto (fun b => Scales.L b 0) atTop atTop := by
    simpa only [Scales.L_zero] using Real.tendsto_exp_atTop
  have hμ := hL.eventually (power_small 1 (by norm_num : (-40:ℝ) < 0)
    (by positivity : 0 < μ₀/2))
  filter_upwards [hμ,torus_limit ha hu (threshold α h)] with b hb hper
  rw [one_mul,Real.rpow_zero,mul_one] at hb
  have hp' := Real.rpow_pos_of_pos (Scales.L_pos b 0) (-40:ℝ)
  obtain ⟨f,u,Z,hr,hf,_,_,hm,hres,hc,he,hk,ht⟩ :=
    H _ ⟨hp',hb.trans_lt (half_lt_self hμ₀)⟩
  obtain ⟨hN,hδ,hP⟩ := hper f hf ht.1.upper
  exact ⟨f,u,Z,hr,⟨ht.1.lower,ht.1.upper⟩,hm,hres,hc,he,hk,ht,hN,hδ,hP⟩

end GsqgSingular.FirstProfile
