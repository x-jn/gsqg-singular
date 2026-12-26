/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothResolvent
public import GsqgSingular.BandSymbol

@[expose] public section

/-! # Signed resolvent equation in the scalar representation -/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.Band
open Horizontal.VerticalJet

variable {ε q R k ζ : ℝ} {φ : ℝ → ℝ} {f g : ℝ → ℂ}

theorem Bump.graph_potential_abs (h : Bump ε φ) (hε : ε ≤ 1/10)
    (q : ℝ) (hk : k ≠ 0) (f : ℝ → ℂ) (t : ℝ) :
    (∫ z, graphRow q k f t z ∂both (density φ)) =
      potential q |k| (scalarWave φ f) t := by
  rw [← h.graph_potential hε q (abs_pos.mpr hk)]
  simp only [graphRow,G,L,lossDensity,damp,sq_abs]

namespace Smooth

theorem local_solve (s : Scales q R ε) (h : Bump ε φ) (hk : k ≠ 0) (hζ : 0 ≤ ζ)
    {z : ℝ} (hz : z ∈ domain ε) {x y w : ℂ}
    (he : (ζ:ℂ) * x - Complex.I * (k:ℂ) * (w - (speed q φ 0 z:ℂ) * x) = y) :
    x = localInverse s φ (unitPair ζ k) z * (((ζ+|k|)⁻¹:ℝ) • y) +
      regularFactor s φ (unitPair ζ k) z * w := by
  let p := unitPair ζ k
  let u := speed q φ 0 z
  have hi := localInverse_mul s h (unitPair_spec hζ hk).2 hz
  have h₁ : ((p.1:ℂ) + Complex.I * (p.2:ℂ) * (u:ℂ)) * x =
      ((ζ+|k|)⁻¹:ℝ) • y + Complex.I * (p.2:ℂ) * w := by
    rw [← he,Complex.real_smul]
    simp only [p,unitPair,u,Complex.ofReal_mul,div_eq_mul_inv,Complex.ofReal_inv]
    ring
  calc
    _ = localInverse s φ p z * (((p.1:ℂ) + Complex.I * (p.2:ℂ) * (u:ℂ)) * x) := by
        rw [← mul_assoc,hi,one_mul]
    _ = _ := by rw [h₁,regularFactor]; unfold p; ring

theorem equation (s : Scales q R ε) (h : Bump ε φ) (hk : k ≠ 0) (hζ : 0 ≤ ζ)
    (he : ∀ᵐ z ∂both (density φ), (ζ:ℂ)*f z -
      graphAction (density φ) q k 0 f z = g z) :
    f =ᵐ[both (density φ)] fun z =>
      localInverse s φ (unitPair ζ k) z * (((ζ+|k|)⁻¹:ℝ) • g z) +
      regularFactor s φ (unitPair ζ k) z * potential q |k| (scalarWave φ f) z := by
  filter_upwards [h.profile.both_domain,he] with z hz he'
  rw [graphAction,h.graph_potential_abs s.thin q hk] at he'
  exact local_solve s h hk hζ hz he'

end Smooth
end GsqgSingular.Band
