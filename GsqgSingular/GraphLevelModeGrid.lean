/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelModePeriod
public import GsqgSingular.GraphLevelResponseGenerator

@[expose] public section

/-!
# The generator on the full periodic lattice
-/

noncomputable section
open Set MeasureTheory
open scoped Real
namespace GsqgSingular.GraphLevel.ErrorMode
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {W : Weights T} {m n N : ℕ} {α L δ ε ω : ℝ} {D : Family ε m}
    {φ : ℝ → ℝ} {hN : 0 < N}

theorem Period.grid (H : Period α L δ) (hN : 0 < N) (hω : ω*L = 2*π*N) (j : ℤ) :
    ω * Mixed.firstGrid N hN j = δ*j := by
  have he : ω = δ*N := by
    apply mul_right_cancel₀ H.pos.ne'
    rw [hω,mul_right_comm δ,H.hs]
  rw [he,Mixed.firstGrid_apply,mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

namespace Family.TorusResponse
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

/-- For every nonzero integer j the time generator is precisely the
periodic shear and block action at κ = δj on the signed two-sided space. -/
theorem generator_grid (R : D.TorusResponse W (Mixed.first N hN)) (hn : n+1 ≤ m)
    (hφ : Band.Bump ε φ) (hc : D.c = GraphKernel.greenConstant D.α)
    (hχ : D.χ = fun _ => 1) (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (u : Strip W (Mixed.first N hN) ε m)
    (t : T) (hω : W.ω t*D.L = 2*π*N) (y : domain ε) (j : ℤ) (hj : j ≠ 0) :
    let k := Mixed.firstGrid N hN j
    let a := value 0 (atTime u t k)
    Integrable (foldedRow (D.α-1) D.L (D.δ*j) a y) (Band.both (Band.density φ)) ∧
    coord (domain ε) n 0 (coeff (R.generator hn u) k t) y =
      foldedAction (Band.density φ) (D.α-1) D.L (D.δ*j) a y := by
  intro k a
  have he := R.generator_coeff hn hφ hc hχ hq u
  unfold Mixed.first at he
  have hg := Mixed.ae_atoms_iff.mp he j t y
  dsimp only at hg
  rw [D.period.grid hN hω j] at hg
  have ha := folded_action (a := a) D.period hφ D.upper hj y.property
    (GraphKernel.value_measurable _ _) (fun _ => value_le _ _ _)
  exact ⟨ha.1,hg.trans ha.2⟩

theorem transport_zero (R : D.TorusResponse W (Mixed.first N hN)) (hn : n+1 ≤ m)
    (u : Strip W (Mixed.first N hN) ε m) :
    coeff (R.transport hn u) 0 = 0 := by
  have he := diff_coeff (by omega : 0+n+1 ≤ m) (R.apply u)
  unfold Mixed.first at he
  have h₀ := Mixed.ae_atoms_iff.mp he 0
  simp only [Mixed.firstGrid_apply,Int.cast_zero,zero_div,zero_mul,Complex.ofReal_zero,
    pow_one,zero_smul] at h₀
  exact ContinuousMap.ext h₀

end Family.TorusResponse
end GsqgSingular.GraphLevel.ErrorMode
