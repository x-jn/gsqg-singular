/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyBox
public import GsqgSingular.EarlyEnergyParts

@[expose] public section

/-!
# The scalar transport identity on one time slice

The prescribed source is the sum of the two components of Y · ∇W_b.
The field g holds the two components of ∇W_b. Each bound below concerns
the displayed inputs separately.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word step jet)

structure Coeffs where
  χ : ℝ
  shear : ℝ
  ν : ℝ
  ξ : Field
  k : Bool → Field
  drift : Bool → Field
  g : Bool → Field
  known : Field

namespace Coeffs

variable (a : Coeffs)

def linearPart : Bool → Field
  | false => affine (2*a.χ) a.shear
  | true => 0

def active (u : Field) (i : Bool) := a.ξ * act (a.k i) u

def V (u : Field) (i : Bool) :=
  (a.linearPart i + a.drift i) + a.ν • a.active u i

def axisTerm (u : Field) (i : Bool) :=
  a.V u i * step 1 i u + a.ν • (a.active u i * a.g i)

def rhs (u : Field) := (-1:ℝ) • a.axisTerm u false - a.axisTerm u true - a.known

end Coeffs

/-- Scalar pointwise bounds. No energy estimate is a field of this record. -/
structure Costs where
  B : ℝ
  D : ℝ
  L : ℝ
  C : ℝ
  J : ℝ
  R : ℝ
  F : ℝ
  Z : ℝ

structure Good (s : Slice) (a : Coeffs) (c : Costs) : Prop where
  nu : 0 ≤ a.ν
  cutoff : Cb s.m a.ξ c.L
  kernel : ∀ i, KernelData (a.k i) s.m s.d s.h c.C c.J
  background : ∀ i, Cb s.m (a.drift i) c.B
  grad : ∀ i, Cb s.m (a.g i) c.D
  localized : Localized s.m c.R c.F a.known
  flat : ∀ z : Point, |z.1| ≤ c.R → s.Ω z = 1

namespace Costs

variable (c : Costs)

def remainder (ν A : ℝ) := 8 * ν * c.C * c.L * A

def low (m : ℕ) (P K ν : ℝ) :=
  2^m * (c.B * (K * P^m)) +
    ν * (2^m * (2^m * (6 * (c.C+c.J) * (c.L*c.D) * P^m)))

def high (m : ℕ) (ν A : ℝ) :=
  ν * (2^m * (2^m * (12 * (c.C+c.J) * c.L * A^3)))

def linear (m : ℕ) (P N K d shear ν : ℝ) :=
  (m:ℝ) * (|shear|/N) + 2 * c.low m P K ν + c.B + c.Z/d

def quadratic (m : ℕ) (ν A : ℝ) := 2 * c.high m ν A + c.remainder ν A

def forcing (A : ℝ) := A * (√(8*c.R)*c.F)

end Costs

namespace Good
variable {s : Slice} {a : Coeffs} {c : Costs} {w : Word} (ha : Good s a c)
include ha

theorem B₀ : 0 ≤ c.B := (ha.background false).nonneg
theorem D₀ : 0 ≤ c.D := (ha.grad false).nonneg
theorem L₀ : 0 ≤ c.L := ha.cutoff.nonneg
theorem C₀ : 0 ≤ c.C := (ha.kernel false).one.nonneg zero_lt_one
theorem J₀ : 0 ≤ c.J := (ha.kernel false).small.nonneg s.scale.pos

theorem active_reg (i : Bool) : ContDiff ℝ s.m (a.active s.u i) :=
  mul_reg ha.cutoff.reg ((ha.kernel i).regular s.regular s.compact)

omit ha in
theorem linear_reg (a : Coeffs) (i : Bool) (m : ℕ) :
    ContDiff ℝ m (a.linearPart i) := by
  cases i
  · exact affine_reg _ _ _
  · exact contDiff_const

theorem fixed_reg (i : Bool) : ContDiff ℝ s.m (a.linearPart i + a.drift i) :=
  add_reg (linear_reg _ _ _) (ha.background i).reg

theorem velocity_reg (i : Bool) : ContDiff ℝ s.m (a.V s.u i) :=
  add_reg (ha.fixed_reg i) (smul_reg (ha.active_reg i) _)

theorem term_reg (i : Bool) : ContDiff ℝ s.m (a.axisTerm s.u i) :=
  add_reg (mul_reg (ha.velocity_reg i) (step_reg s.regular i))
    (smul_reg (mul_reg (ha.active_reg i) (ha.grad i).reg) _)

theorem rhs_reg : ContDiff ℝ s.m (a.rhs s.u) :=
  ((smul_reg (ha.term_reg false) (-1)).sub (ha.term_reg true)).sub ha.localized.reg

theorem bound0 (i : Bool) (x : Point) :
    |a.active s.u i x| ≤ c.L * (2*c.C*(2*(s.A*s.E))) := by
  rw [Coeffs.active, Pi.mul_apply, abs_mul]
  have hm := s.order
  exact mul_le_mul (ha.cutoff.val x) (s.local_act (w := []) (by simp; omega) (ha.kernel i) x)
    (abs_nonneg _) ha.L₀


theorem derivative_active (i j : Bool) (x : Point) :
    |step 1 j (a.active s.u i) x| ≤ 8*c.C*c.L*s.A*s.E := by
  have hm := s.order
  have hj : [j].length ≤ s.m := by simp; omega
  have hk := ha.kernel i
  have hg := hk.regular s.regular s.compact
  have hd := hg.differentiable (by exact_mod_cast (show s.m ≠ 0 by omega))
  have he : step 1 j (act (a.k i) s.u) = act (a.k i) (s.U [j]) :=
    hk.commute s.regular s.compact _ hj
  rw [Coeffs.active, step_mul (ha.cutoff.diff (by omega)) hd, he,
    Pi.add_apply, Pi.mul_apply, Pi.mul_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul (ha.cutoff.one (by omega) j x)
    (s.local_act (w := []) (by simp; omega) hk x) (abs_nonneg _) ha.L₀
  have h₂ := mul_le_mul (ha.cutoff.val x)
    (s.local_act (w := [j]) (by simp; omega) hk x) (abs_nonneg _) ha.L₀
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem derivative_velocity (i : Bool) (x : Point) :
    |step 1 i (a.V s.u i) x - (if i then 0 else 2*a.χ)| ≤
      c.B + c.remainder a.ν s.A * s.E := by
  have hm := s.order
  have hi : [i].length ≤ s.m := by simp; omega
  have he : jet 1 [i] (a.linearPart i) x = (if i then 0 else 2*a.χ) := by
    cases i
    · exact congrFun (affine_step (2*a.χ) a.shear false) x
    · simp [jet, Coeffs.linearPart, step]
  change |jet 1 [i] (a.V s.u i) x - _| ≤ _
  rw [Coeffs.V, jet_add (ha.fixed_reg i) (smul_reg (ha.active_reg i) _) hi,
    jet_add (linear_reg _ _ _) (ha.background i).reg hi,
    jet_smul (ha.active_reg i) hi, Pi.add_apply, Pi.add_apply, he,
    add_assoc, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add ((ha.background i).bound _ hi x) ?_)
  rw [abs_mul, abs_of_nonneg ha.nu]
  exact (mul_le_mul_of_nonneg_left (ha.derivative_active i i x) ha.nu).trans_eq
    (by unfold Costs.remainder; ring)

theorem velocity (i : Bool) (x : Point) :
    |a.V s.u i x - a.linearPart i x| ≤
      c.B + a.ν * (c.L * (2*c.C*(2*(s.A*s.E)))) := by
  rw [Coeffs.V, Pi.add_apply, Pi.add_apply, add_assoc, add_sub_cancel_left,
    Pi.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add ((ha.background i).val x) ?_)
  rw [abs_mul, abs_of_nonneg ha.nu]
  exact mul_le_mul_of_nonneg_left (ha.bound0 i x) ha.nu


end Good

namespace Slice

variable (s : Slice) {w : Word} {f g : Field}

def advCom (w : Word) (i : Bool) (f : Field) :=
  s.test w (jet 1 w (f * step 1 i s.u)) - s.test w (f * step 1 i (s.U w))

theorem step_cont (hw : w.length ≤ s.m) (i : Bool) :
    Continuous (step 1 i (s.U w)) :=
  ((s.regU hw).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem advCom_add (hw : w.length ≤ s.m) (i : Bool)
    (hf : ContDiff ℝ s.m f) (hg : ContDiff ℝ s.m g) :
    s.advCom w i (f+g) = s.advCom w i f + s.advCom w i g := by
  have h₁ := mul_reg hf (step_reg s.regular i)
  have h₂ := mul_reg hg (step_reg s.regular i)
  unfold advCom
  rw [add_mul, add_mul, jet_add h₁ h₂ hw,
    s.test_add hw (jet_cont h₁ hw) (jet_cont h₂ hw),
    s.test_add hw (mul_cont hf.continuous (s.step_cont hw i))
      (mul_cont hg.continuous (s.step_cont hw i))]
  ring

theorem advCom_smul (hw : w.length ≤ s.m) (i : Bool)
    (hf : ContDiff ℝ s.m f) (v : ℝ) :
    s.advCom w i (v • f) = v * s.advCom w i f := by
  unfold advCom
  rw [smul_mul_assoc, smul_mul_assoc, jet_smul (mul_reg hf (step_reg s.regular i)) hw,
    test_smul, test_smul, mul_sub]

theorem advCom_zero (hw : w.length ≤ s.m) (i : Bool) : s.advCom w i 0 = 0 := by
  simpa only [zero_smul, zero_mul] using
    s.advCom_smul hw i (f := 0) contDiff_const (0:ℝ)

end Slice

namespace Good
variable {s : Slice} {a : Coeffs} {c : Costs} {w : Word} (ha : Good s a c)
include ha

theorem term_eq (hw : w.length ≤ s.m) (i : Bool) :
    s.test w (jet 1 w (a.axisTerm s.u i)) - s.test w (a.V s.u i * step 1 i (s.U w)) =
      s.advCom w i (a.linearPart i) + s.advCom w i (a.drift i) +
      a.ν * s.advCom w i (a.active s.u i) +
      a.ν * s.test w (jet 1 w (a.active s.u i * a.g i)) := by
  have ht := mul_reg (ha.velocity_reg i) (step_reg s.regular i)
  have hg := mul_reg (ha.active_reg i) (ha.grad i).reg
  have hh : s.advCom w i (a.V s.u i) = s.advCom w i (a.linearPart i) +
      s.advCom w i (a.drift i) + a.ν * s.advCom w i (a.active s.u i) := by
    rw [Coeffs.V, s.advCom_add hw i (ha.fixed_reg i) (smul_reg (ha.active_reg i) _),
      s.advCom_add hw i (linear_reg _ _ _) (ha.background i).reg,
      s.advCom_smul hw i (ha.active_reg i)]
  rw [Coeffs.axisTerm, jet_add ht (smul_reg hg _) hw,
    s.test_add hw (jet_cont ht hw) (jet_cont (smul_reg hg _) hw),
    jet_smul hg hw, s.test_smul, ← hh]
  unfold Slice.advCom
  ring


theorem term_upper (hw : w.length ≤ s.m) (i : Bool) :
    s.test w (jet 1 w (a.axisTerm s.u i)) - s.test w (a.V s.u i * step 1 i (s.U w)) ≤
      s.advCom w i (a.linearPart i) +
      c.low s.m s.P s.K a.ν * s.E^2 + c.high s.m a.ν s.A * s.E^3 := by
  rw [ha.term_eq hw i]
  have hb := (le_abs_self _).trans (s.drift hw (ha.background i) i)
  have hq := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (s.quadratic hw i ha.cutoff (ha.kernel i))) ha.nu
  have hl := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (s.linear hw (ha.grad i) ha.cutoff (ha.kernel i))) ha.nu
  unfold Costs.low Costs.high
  exact (add_le_add (add_le_add (add_le_add le_rfl hb) hq) hl).trans_eq (by ring)

theorem rhs_lower (hw : w.length ≤ s.m) :
    -(s.test w (jet 1 w (a.rhs s.u)) +
      s.test w (a.V s.u false * step 1 false (s.U w)) +
      s.test w (a.V s.u true * step 1 true (s.U w))) ≤
    (w.count false:ℝ) * ((2*a.χ) * s.test w (s.U w)) +
      ((s.m:ℝ) * (|a.shear|/s.N) + 2*c.low s.m s.P s.K a.ν)*s.E^2 +
      2*c.high s.m a.ν s.A * s.E^3 + c.forcing s.A * s.E := by
  have hf := ha.term_reg false
  have hg := ha.term_reg true
  have hh := ha.localized.reg
  have hx := smul_reg hf (-1)
  have hxy : ContDiff ℝ s.m ((-1:ℝ) • a.axisTerm s.u false - a.axisTerm s.u true) :=
    hx.sub hg
  rw [Coeffs.rhs, jet_sub hxy hh hw,
    s.test_sub hw (jet_cont hxy hw) (jet_cont hh hw), jet_sub hx hg hw,
    s.test_sub hw (jet_cont hx hw) (jet_cont hg hw), jet_smul hf hw, s.test_smul]
  have h₀ := ha.term_upper hw false
  have h₁ := ha.term_upper hw true
  rw [Coeffs.linearPart, s.advCom_zero hw] at h₁
  have h₂ := (le_abs_self _).trans (s.affine_test hw (2*a.χ) a.shear)
  have h₃ := (le_abs_self _).trans (s.source ha.localized ha.flat hw)
  rw [Coeffs.linearPart, Slice.advCom] at h₀
  unfold Costs.forcing
  linarith only [h₀,h₁,h₂,h₃]

end Good

end GsqgSingular.EarlyEnergy
