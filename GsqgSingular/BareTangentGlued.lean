/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentClearance
public import GsqgSingular.BareGlueFrame

@[expose] public section

/-!
# Pointwise plateau and support margins after insertion

These two tests use the same physical time as the comparison division.
The inserted wave is the difference of the inner and slow profiles.
-/

noncomputable section
open Real Set
namespace GsqgSingular.BareTangent
open Scales FrameChain LayerScale
open BareGlue (Confined paste paste_support physical_cell)
open RecoveryEnergy (span region)
open TrialUpdate (axis axis_unit)

variable {α b first t : ℝ}

theorem plateau_difference {R : ℝ} {W Wb : Field} (hv : Confined R (W-Wb))
    (hw : ∀ x : Point, ‖x‖ ≤ R → |x.2| ≤ 1/2 → W x = 1)
    (hb : ∀ x : Point, ‖x‖ ≤ R → |x.2| ≤ 1/2 → Wb x = 1)
    (x : Point) (hy : |x.2| ≤ 1/2) : (W-Wb) x = 0 := by
  by_contra h
  have hx := hv x h
  exact h (by rw [Pi.sub_apply,hw x hx hy,hb x hx hy,sub_self])

theorem paste_conditions (y : ℕ → Stage b) (i : ℕ) (ht : t ∈ Icc 0 (T b)) {P V : Field}
    (hR : 2*span y first t (i+1)*exp (α/100 * √(L b i)) < 1)
    (hc : clearance α first y t i (tsupport P ∪ copies
      (Metric.closedBall 0 (2*span y first t (i+1)*exp (α/100 * √(L b i))))))
    (hp : ∀ x : Point, |x.1| ≤ 4*exp (α/100 * √(L b i)) → |x.2| ≤ 1/2 →
      P ((y i).F.A (w b i) t x) = 1)
    (hv : Confined (exp (α/100 * √(L b i))) V)
    (hz : ∀ x ∈ RecoveryEnergy.central α b i, |x.2| ≤ 1/2 → V x = 0) :
    let δ := span y first t (i+1)
    let e := axis y (i+1) t
    let G := paste δ e P V
    (∀ x ∈ RecoveryEnergy.central α b i, |x.2| ≤ 1/2 → G (TrialGap.axes e δ x) = 1) ∧
    clearance α first y t i (tsupport G) := by
  intro δ e G
  let D := exp (α/100 * √(L b i))
  have hD : 0 < D := exp_pos _
  have hδ : 0 < δ := (y i).F.δ_pos (w_pos b i) ht
  have he := axis_unit y (i+1) ht
  refine ⟨?_,hc.mono (paste_support hv hδ he P)⟩
  intro x hx hy
  have hx' : x ∈ GlobalEnergy.box (2*D) := hx
  change 2*δ*D < 1 at hR
  have hx₁ : |x.1| ≤ 2*D := abs_le.mpr ⟨hx'.1.1,hx'.2.1⟩
  have hp' := hp x (hx₁.trans
    (show 2*D ≤ 4*D by linarith only [hD])) hy
  have hcell := physical_cell hδ he
    (show 2*δ*(2*D) ≤ π by linarith only [hR,pi_gt_three]) hx'
  have hz' : BareGlue.place δ e V (TrialGap.axes e δ x) = V x :=
    (hv.frame hδ he hR hcell).eq_of_nhds
  change P ((y i).F.A (w b i) t x) + BareGlue.place δ e V (TrialGap.axes e δ x) = 1
  rw [hp',hz',hz x hx hy,add_zero]

end GsqgSingular.BareTangent
