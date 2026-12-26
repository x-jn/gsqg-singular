/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyDynamics
public import GsqgSingular.EarlyEnergyTime

@[expose] public section

/-!
# Backward energy inequality for each weighted jet

After integrating the full advective term by parts, its affine divergence
cancels exactly against the dilation part of the weight derivative. The
vertical contribution of the auxiliary clock has a favorable sign.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word step jet axis)

def driftCharge (v L : Field) (i : Bool) := v*L + (1/2:ℝ) • step 1 i v

def multiplier (a : Coeffs) (u F : Field) (L : Bool → Field) :=
  (F + driftCharge (a.V u false) (L false) false) +
    driftCharge (a.V u true) (L true) true

structure Material (s : Slice) (a : Coeffs) (c : Costs) (F : Field) (L : Bool → Field) : Prop where
  nonneg : 0 ≤ c.Z
  time : Continuous F
  space : ∀ i, Continuous (L i)
  deriv : ∀ i x, step 1 i s.Ω x = s.Ω x * L i x
  lower : ∀ x ∈ tsupport s.u,
    -(c.Z/s.d) ≤ F x + a.V s.u false x * L false x + a.V s.u true x * L true x

namespace Good
variable {s : Slice} {a : Coeffs} {c : Costs} {w : Word} {F : Field} {L : Bool → Field}
variable (ha : Good s a c) (hm : Material s a c F L)
include ha hm

theorem charge_cont (i : Bool) : Continuous (driftCharge (a.V s.u i) (L i) i) := by
  have h := s.order
  have hc : Continuous (step 1 i (a.V s.u i)) :=
    jet_cont (ha.velocity_reg i) (w := [i]) (by simp; omega)
  exact ((ha.velocity_reg i).continuous.mul (hm.space i)).add (continuous_const.mul hc)

theorem multiplier_cont : Continuous (multiplier a s.u F L) :=
  (hm.time.add (ha.charge_cont hm false)).add (ha.charge_cont hm true)

theorem multiplier_lower (x : Point) (hx : x ∈ tsupport s.u) :
    a.χ - (c.B + c.Z/s.d + c.remainder a.ν s.A * s.E) ≤ multiplier a s.u F L x := by
  have h₀ := (abs_le.mp (ha.derivative_velocity false x)).1
  have h₁ := (abs_le.mp (ha.derivative_velocity true x)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h₀ h₁
  simp only [multiplier, driftCharge, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [h₀,h₁,hm.lower x hx]

theorem parts (hw : w.length ≤ s.m) (i : Bool) :
    s.test w (a.V s.u i * step 1 i (s.U w)) =
      - s.test w (driftCharge (a.V s.u i) (L i) i * s.U w) := by
  have hv : ContDiff ℝ 1 (a.V s.u i) := by
    have h := s.order
    exact (ha.velocity_reg i).of_le (by exact_mod_cast (show 1 ≤ s.m by omega))
  unfold Slice.test driftCharge
  rw [parts_coordinate (s.testU hw) (s.regU hw) s.weightReg hv i (hm.space i) (hm.deriv i),
    mul_neg]

theorem material_id (hw : w.length ≤ s.m) :
    s.test w (jet 1 w (a.rhs s.u) + F * s.U w) =
      s.test w (jet 1 w (a.rhs s.u)) +
      s.test w (a.V s.u false * step 1 false (s.U w)) +
      s.test w (a.V s.u true * step 1 true (s.U w)) +
      s.test w (multiplier a s.u F L * s.U w) := by
  have h := (s.testU hw).cont
  have hc := mul_cont hm.time h
  have h₀ := mul_cont (ha.charge_cont hm false) h
  have h₁ := mul_cont (ha.charge_cont hm true) h
  rw [ha.parts hm hw, ha.parts hm hw, multiplier, add_mul, add_mul,
    s.test_add hw (add_cont hc h₀) h₁, s.test_add hw hc h₀,
    s.test_add hw (jet_cont ha.rhs_reg hw) hc]
  ring

theorem mass_lower (hw : w.length ≤ s.m) :
    (a.χ - (c.B + c.Z/s.d + c.remainder a.ν s.A * s.E)) * s.test w (s.U w) ≤
      s.test w (multiplier a s.u F L * s.U w) := by
  have hh := wpair_mono s.weight.cont (s.testU hw) (ha.multiplier_cont hm)
    (fun x hx => ha.multiplier_lower hm x
      (GlobalEnergy.jet_support 1 w s.u (subset_tsupport _ hx)))
  unfold Slice.test
  rw [wpair, pair_self, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem balance (hw : w.length ≤ s.m) {growth : ℝ} (hGrowth : 0 ≤ growth) :
    -(logRate a.χ growth w * s.test w (s.U w) +
      s.test w (jet 1 w (a.rhs s.u) + F * s.U w)) ≤
      ((c.linear s.m s.P s.N s.K s.d a.shear a.ν +
        c.quadratic s.m a.ν s.A * s.E) * s.E + c.forcing s.A) * s.E := by
  have hdiag : 0 ≤ s.test w (s.U w) := by
    rw [s.test_diag]
    exact weightedArea_nonneg _ _ _ _ _
  have hup : s.test w (s.U w) ≤ s.E^2 := by
    rw [s.test_diag]
    exact s.diag_le hw
  have hpositive := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (w.count true)) hGrowth) hdiag
  have hb : 0 ≤ c.B + c.Z/s.d + c.remainder a.ν s.A * s.E := by
    have hb := ha.B₀
    have hz := hm.nonneg
    have hd := zero_lt_one.trans_le s.weight.scale
    have hC := ha.C₀
    have hL := ha.L₀
    have hn := ha.nu
    have hA := s.Apos
    have hE := s.E₀
    unfold Costs.remainder
    positivity
  have hcharge := mul_le_mul_of_nonneg_left hup hb
  rw [ha.material_id hm hw]
  unfold logRate Costs.linear Costs.quadratic
  linarith only [hpositive, hcharge, ha.mass_lower hm hw, ha.rhs_lower hw]

end Good

end GsqgSingular.EarlyEnergy
