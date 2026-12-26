/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeDriver
public import GsqgSingular.WeightedStepResponse

@[expose] public section

/-!
# From the selected responses to the physical moving equation

Only the shear and scale at the requested instant enter the estimate.
In particular a large shear in the early window does not enlarge the
bound on the final one.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open Propagator (StripProfile signedProfile)
open Hyperplane (Schedule)
open WeightedStep (extend extend_on IsResponse)

variable {α ε a d Q : ℝ} {φ : ℝ → ℝ} {m n : ℕ}
    {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    (w : StripProfile α ε φ) (S : Schedule a 0 d)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hn : n+1 ≤ m) {u F : Space G K W (domain ε) m}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

theorem evolves_of_atoms (h : ∀ i, IsResponse w S (G.freq i) (coeff F i) (coeff u i)) :
    Evolves u (driver w S hp hn u F) := by
  apply evolves_driver
  intro i s
  have hd := h i s s.property
  rw [Propagator.StripProfile.jetForcing,extend_on _ s.property,extend_on _ s.property] at hd
  rw [smul_add]
  exact hd

def Equation (ha : a ≤ 0) (α : ℝ) (φ : ℝ → ℝ) (S : Schedule a 0 d)
    (u F : Space G K W (domain ε) m) : Prop :=
  ∀ (s : Window a) (x : ℝ), ∀ y ∈ bands ε,
    HasDerivWithinAt (fun t => graph ha u ((t,x),y))
      (S.lam s * deriv (fun r => frozenPotential α φ S u s r y -
        S.shear s*y*graph ha u ((s,r),y) + graph ha F ((s,r),y)) x) (Window a) s

theorem driver_equation (ha : a ≤ 0) (h : Evolves u (driver w S hp hn u F)) :
    Equation ha α φ S u F := by
  intro s x y hy
  let z : domain ε := ⟨y,bands_eq_domain ε ▸ hy⟩
  let U := linear w S hp u + F
  have h₁ := horizontal ha hn U s x hy
  have h₂ := h.potential (hn := hn) (F := scaledSource w S hp u F) ha s x hy
  have he : (fun r => graph ha (scaledSource w S hp u F) ((s,r),y)) =
      (fun r => (S.lam s / W.ω s) * graph ha U ((s,r),y)) :=
    funext fun r => graph_scaledSource w S hp u F ha s r z
  rw [he,(h₁.const_mul (S.lam s / W.ω s)).deriv,← mul_assoc,
    mul_div_cancel₀ _ (W.ω_pos s).ne'] at h₂
  have hf : (fun r => graph ha U ((s,r),y)) =
      fun r => frozenPotential α φ S u s r y - S.shear s*y*graph ha u ((s,r),y) +
        graph ha F ((s,r),y) := by
    funext r
    exact (graph_add ha _ _ s r y).trans
      (congrArg (· + graph ha F ((s,r),y)) (graph_linear w S ha hp u s r z))
  rw [← hf,h₁.deriv]
  exact h₂

theorem driver_time_bound (ha : a < 0) (h : Evolves u (driver w S hp hn u F))
    (s : Window a) :
    Estimates.Bounded (Estimates.domain ε) n
      (2^n * W.w s * (S.lam s / W.ω s * (modeCost w m Q (S.shear s) * ‖u‖ + ‖F‖)))
      (Estimates.rescale (timeDerivative a (graph ha.le u)) s (W.ω s)) := by
  let T := Schedule.frozen a 0 (S.lam s) (S.shear s)
    (S.lam_nonneg _ s.property) (S.shear_nonneg _ s.property)
  let Y := (↑(S.lam s / W.ω s) : ℂ) • (linear w T hp u + F)
  have he (i : ℤ) : coeff (driver w S hp hn u F) i s = coeff (dx hn Y) i s := by
    unfold Y
    rw [driver,dx_coeff,dx_coeff,scaledSource_coeff,coeff_smul,smul_apply,coeff_add,
      add_apply,linear_coeff]
    rfl
  have hY : ‖dx hn Y‖ ≤ S.lam s / W.ω s * (modeCost w m Q (S.shear s) * ‖u‖ + ‖F‖) := by
    refine (dx_norm hn Y).trans ?_
    have h₀ := div_nonneg (S.lam_nonneg _ s.property) (W.ω_pos s).le
    rw [show Y = (↑(S.lam s / W.ω s) : ℂ) • (linear w T hp u + F) from rfl,
      norm_smul,Complex.norm_real,Real.norm_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      (linear_frozen_norm w S hp u s) le_rfl)) h₀
  apply ((graph_bound ha.le w.width w.thin (dx hn Y) s).enlarge
    (mul_le_mul_of_nonneg_left hY (mul_nonneg (by positivity) (W.w_pos _).le))).congr
  intro p hp'
  exact ((h.time ha.le s (W.ω s*p.1) hp'.2).derivWithin (uniqueDiffOn_Icc ha _ s.property)).trans
    (graph_congr ha.le he _ _)

theorem equation_of_atoms (ha : a ≤ 0) (hm : 0 < m)
    (h : ∀ i, IsResponse w S (G.freq i) (coeff F i) (coeff u i)) : Equation ha α φ S u F := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet w.bump m
  exact driver_equation w S hQ (show 0+1 ≤ m from hm) ha
    (evolves_of_atoms w S hQ _ h)

end GsqgSingular.GraphLevel.Lattice
