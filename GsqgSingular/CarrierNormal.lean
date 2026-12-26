/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierTaylorMixed
public import GsqgSingular.CarrierTransport

@[expose] public section

/-!
# All mixed derivative bounds for the normal error

The two terms of this error are the actual uncut normal velocity
and the rate of displacement. Mixed derivatives are taken in the
phase and level variables, with one-sided traces at the band edges.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Horizontal.VerticalJet PacketBudget GraphLevel

variable {α ε R ρ B L Ω c κ r y : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ} {p : ℕ}
    {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ} {Z : Coeff} {f : ℝ → ℂ}

def normalError (α κ μ : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) (r : ℝ) (z : Point) :=
  κ * deriv (fun x => potentialChange α κ φ p Z r x z.2) z.1 -
    κ*μ*r * deriv (fun t => displacement p Z t z) r

theorem error_split (α ε κ : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) (r y : ℝ) :
    (fun x => taylorError α ε κ φ p Z p r (x,y)) =
      fun x => potentialChange α κ φ p Z r x y -
        displacement p (bundle α ε κ φ p Z) r (x,y) := by
  funext x
  rw [taylorError,nonlinearChange,bundle,displacement,displacement,displacement,
    polynomial_add,Complex.add_re,sub_add_eq_sub_sub]

namespace WaveAt
variable (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ κ f Z) (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
include w hρ hB

theorem normal_identity (hr : r ∈ Set.Icc (0:ℝ) (L^(-78:ℝ))) (hy : y ∈ domain ε) :
    (fun x => normalError α κ (L^(-40:ℝ)) φ p Z r (x,y)) =
    fun x => κ * deriv (fun t => taylorError α ε κ φ p Z p r (t,y)) x := by
  funext x
  have ha := (w.velocity_error hρ hB hr x hy).1
  let A := bundle α ε κ φ p Z
  have hb : HasDerivAt (fun t => displacement p A r (t,y))
      (polynomial p (dx A) r x y).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (polynomial_hasDerivAt_x _ _ _ _ _)
  obtain ⟨H,_,_,_,_,_,_,_,_,s,_⟩ := w
  rw [normalError,error_split,deriv_fun_sub ha hb.differentiableAt,s.truncated H r x hy,
    mul_sub]

theorem mixed_normal_identity (hr : r ∈ Set.Icc (0:ℝ) (L^(-78:ℝ)))
    (a b : ℕ) (x : ℝ) (hy : y ∈ domain ε) :
    mixed ε a b (normalError α κ (L^(-40:ℝ)) φ p Z r) x y =
      κ * mixed ε (a+1) b (taylorError α ε κ φ p Z p r) x y := by
  unfold mixed
  rw [← iteratedDerivWithin_const_mul_field]
  refine iteratedDerivWithin_congr ?_ hy
  intro u hu
  dsimp only
  rw [w.normal_identity hρ hB hr hu,iteratedDeriv_const_mul_field,iteratedDeriv_succ']

theorem mixed_normal (hr : r ∈ Set.Icc (0:ℝ) (L^(-78:ℝ)))
    (a b : ℕ) (x : ℝ) (hy : y ∈ domain ε) :
    ‖mixed ε a b (normalError α κ (L^(-40:ℝ)) φ p Z r) x y‖ ≤
      κ * (CQ (a+1) b * r^2 * (r/L^(-40:ℝ))^(p-1)) ∧
    κ * (CQ (a+1) b * r^2 * (r/L^(-40:ℝ))^(p-1)) ≤
      κ * (CQ (a+1) b * r^2 * L^defect p) := by
  rw [w.mixed_normal_identity hρ hB hr a b x hy,norm_mul]
  obtain ⟨H,hκ,_,_,_,_,_,_,_,s,_,_,_,_,_,_,hw⟩ := w
  obtain ⟨hs,he⟩ := hw r hr
  rw [Real.norm_of_nonneg hκ.le]
  obtain ⟨_,_,_,hb,hb'⟩ := hs (a+1) b
  refine ⟨mul_le_mul_of_nonneg_left ?_ hκ.le,mul_le_mul_of_nonneg_left hb' hκ.le⟩
  have hm (i) : Summable
      (remainderMass p ε ρ B |r| i b (form α ε κ φ p Z)) := by
    rw [abs_of_nonneg hr.1]
    exact (hs i b).2.2.1
  have hg := mixed_infinite H.small H.upper hρ hB (s.potential H) hm
    (G := taylorError α ε κ φ p Z p r)
    (fun t u hu => error_hasSum t (he t u hu).1 p) (a+1) x hy
  rw [abs_of_nonneg hr.1] at hg
  exact hg.trans hb

theorem physical_normal (hL : 1 ≤ L) {t : ℝ} (ht : t ≤ 0) (X : ℝ) (hy : y ∈ domain ε) :
    let r := carrierAmplitude L κ t
    normalError α κ (L^(-40:ℝ)) φ p Z r (κ*X,y) =
      deriv (alongGraph α κ φ p Z r y) X -
        deriv (fun s => motion p Z L κ ((s,κ*X),y)) t := by
  intro r
  have hr := amplitude_bounds hL w.2.1.le ht
  have ha := w.alongGraph_derivative hρ hB ⟨hr.1.le,hr.2⟩ X hy
  rw [ha.deriv,(motion_time p Z L κ t (κ*X) y).deriv]
  rfl

end WaveAt
end GsqgSingular.Carrier
