/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyEvolution
public import GsqgSingular.EarlyKernelEnergy

@[expose] public section

/-!
# Inserting the actual regularized kernel

The time-slice model uses the exact velocity and forcing of EarlyProfile.
O and Y denote the two prepared exterior fields, including their vertical
cutoff. Their sum with the slow kernel field is the bounded part of the
prescribed drift.
-/

noncomputable section
open MeasureTheory Set
open scoped Real Topology ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word jet step axis)
open EarlyKernel (kc kcComp εc cost Kd)
open PV.Convolution (component)
open EarlyProfile (conv)

def coord (f : Point → Point) (i : Bool) : Field := fun x => component i (f x)

variable {α d ε h B C D L R : ℝ} {m : ℕ} {f g : Field}

theorem kernel_data (ha : 1 < α) (hb : α < 2) (hd : 1 ≤ d)
    (hε : 0 < ε) (hh : 0 < h) (i : Bool) (m : ℕ) :
    KernelData (kcComp α d ε i) m d h (cost α) (cost α * h^(1-α)) := by
  have hp := zero_lt_one.trans_le hd
  have ht := EarlyKernel.kcComp_test α hp hε i
  refine ⟨ht, ?_, EarlyKernel.kcComp_large ha hb hd hε i,
    EarlyKernel.kcComp_bound ha hb hp hε i hh, EarlyKernel.kcComp_support α ε hp i, ?_, ?_⟩
  · simpa using EarlyKernel.kcComp_bound ha hb hp hε i zero_lt_one
  · intro u hu _ w hw
    exact EarlyKernel.act_jet ht hu (Nat.le_succ_of_le hw)
  · intro u hu _
    exact (EarlyKernel.act_smooth α hp hε hu.continuous i).of_le (by simp)

theorem Cb.kernel (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : Cb (m+1) f B) (i : Bool) :
    Cb m (coord (Kd α d f) i) (cost α * (2*B)) := by
  have hg := EarlyKernel.Kd_regular ha hb hd hf.reg
  refine ⟨?_,mul_nonneg (EarlyKernel.cost_pos ha).le (mul_nonneg zero_le_two hf.nonneg),?_⟩
  · cases i
    · exact hg.fst
    · exact hg.snd
  exact (EarlyKernel.pv_supBound ha hb hd zero_lt_one hf.reg hf.bound i).1

theorem Cb.plus (hf : Cb m f B) (hg : Cb m g C) : Cb m (f+g) (B+C) := by
  refine ⟨add_reg hf.reg hg.reg, add_nonneg hf.nonneg hg.nonneg,?_⟩
  intro w hw x
  rw [jet_add hf.reg hg.reg hw, Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hf.bound w hw x) (hg.bound w hw x))

theorem Cb.scale (hf : Cb m f B) (hv : 0 ≤ C) : Cb m (C • f) (C*B) := by
  refine ⟨smul_reg hf.reg _,mul_nonneg hv hf.nonneg,?_⟩
  intro w hw x
  rw [jet_smul hf.reg hw, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_left (hf.bound w hw x) hv

theorem Cb.enlarge (hf : Cb m f B) (hc : B ≤ C) : Cb m f C :=
  ⟨hf.reg,hf.nonneg.trans hc,fun w hw x => (hf.bound w hw x).trans hc⟩

structure Input where
  α : ℝ
  M : ℝ
  d : ℝ
  χ : ℝ
  shear : ℝ
  ν : ℝ
  ξ : ℝ → ℝ
  Wb : Field
  O : Point → Point
  Y : Point → Point

namespace Input

variable (a : Input)

def background : Point → Point := a.ν • Kd a.α a.d a.Wb + a.O + a.Y
def fixed (x : Point) := (2*a.χ*x.1+a.shear*x.2, (0:ℝ)) + a.background x
def cut : Field := fun x => a.ξ x.1
def kernel := kc a.α a.d (εc a.α a.M)
def vel (u : Field) (x : Point) := a.fixed x + (a.ν*a.ξ x.1) • conv a.kernel u x
def force (u : Field) (x : Point) := a.Y x + (a.ν*a.ξ x.1) • conv a.kernel u x
def source (u : Field) : Field :=
  fun x => -(fderiv ℝ u x (a.vel u x)) - fderiv ℝ a.Wb x (a.force u x)

def coeffs : Coeffs where
  χ := a.χ
  shear := a.shear
  ν := a.ν
  ξ := a.cut
  k := kcComp a.α a.d (εc a.α a.M)
  drift := coord a.background
  g := fun i => step 1 i a.Wb
  known := coord a.Y false * step 1 false a.Wb + coord a.Y true * step 1 true a.Wb

def costs (h R D L B F Z : ℝ) : Costs where
  B := B
  D := D
  L := L
  C := cost a.α
  J := cost a.α * h^(1-a.α)
  R := R
  F := F
  Z := Z

theorem conv_component {u : Field} (hd : 0 < a.d) (hu : Continuous u) (i : Bool) :
    coord (conv a.kernel u) i = act (a.coeffs.k i) u :=
  EarlyKernel.conv_eq_act a.α hd (EarlyKernel.εc_pos _ _) hu i

theorem velocity_component {u : Field} (hd : 0 < a.d) (hu : Continuous u)
    (i : Bool) : coord (a.vel u) i = a.coeffs.V u i := by
  funext x
  rw [Coeffs.V, Coeffs.active, ← a.conv_component hd hu i]
  cases i <;> simp only [vel, fixed, coeffs, Coeffs.linearPart, affine, cut, coord,
    component, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.zero_apply, Pi.smul_apply, Pi.mul_apply,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem forcing_component {u : Field} (hd : 0 < a.d) (hu : Continuous u)
    (i : Bool) : coord (a.force u) i = coord a.Y i + a.ν • a.coeffs.active u i := by
  funext x
  rw [Coeffs.active, ← a.conv_component hd hu i]
  cases i <;> simp only [force, coeffs, cut, coord, component, Bool.false_eq_true, ↓reduceIte,
    Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem dot (f : Field) (v : Point → Point) (x : Point) :
    fderiv ℝ f x (v x) =
      coord v false x * step 1 false f x + coord v true x * step 1 true f x := by
  rw [GlobalEnergy.step_apply, GlobalEnergy.step_apply, one_mul, one_mul]
  exact EnergyUnique.gradient_components _ _

theorem source_eq {u : Field} (hd : 0 < a.d) (hu : Continuous u) :
    a.source u = a.coeffs.rhs u := by
  funext x
  rw [source, dot, dot, a.velocity_component hd hu, a.velocity_component hd hu,
    a.forcing_component hd hu, a.forcing_component hd hu]
  have h₀ : a.coeffs.known =
      coord a.Y false * step 1 false a.Wb + coord a.Y true * step 1 true a.Wb := rfl
  have hg (i : Bool) : a.coeffs.g i = step 1 i a.Wb := rfl
  have hν : a.coeffs.ν = a.ν := rfl
  simp only [Coeffs.rhs, Coeffs.axisTerm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
    smul_eq_mul, h₀, hg, hν]
  ring

theorem drift_component (i : Bool) :
    coord a.background i = (a.ν • coord (Kd a.α a.d a.Wb) i + coord a.O i) + coord a.Y i := by
  cases i <;> rfl

/-- Input bounds needed to estimate the right hand side. The support
of the young field includes the vertical cutoff. -/
structure Bounds (m : ℕ) (R D L B Y : ℝ) : Prop where
  alpha : 1 < a.α
  upper : a.α < 2
  radius : 1 ≤ a.d
  nu : 0 ≤ a.ν
  width : 0 ≤ R
  cutoff : Cb m a.cut L
  slow : Cb (m+1) a.Wb D
  old : ∀ i, Cb m (coord a.O i) B
  young : ∀ i, Cb m (coord a.Y i) Y
  support : ∀ z ∉ rect R, a.Y z = 0

namespace Bounds
variable {a : Input} {Y F Z : ℝ} (ha : a.Bounds m R D L B Y)
include ha

theorem background_cb (i : Bool) :
    Cb m (a.coeffs.drift i) (a.ν * (cost a.α * (2*D)) + B + Y) := by
  have hd := zero_lt_one.trans_le ha.radius
  change Cb m (coord a.background i) _
  rw [a.drift_component]
  exact ((((Cb.kernel ha.alpha ha.upper hd ha.slow i).scale ha.nu).plus
    (ha.old i)).plus (ha.young i))

theorem known_localized :
    Localized m R (2^m*(Y*D) + 2^m*(Y*D)) a.coeffs.known := by
  have hh := ((ha.young false).product (ha.slow.step false)).plus
    ((ha.young true).product (ha.slow.step true))
  refine ⟨hh,ha.width,closure_minimal ?_ isClosed_Icc⟩
  intro x hx
  by_contra hz
  change a.coeffs.known x ≠ 0 at hx
  exact hx (by simp [coeffs, coord, ha.support x hz, component])

theorem good (s : Slice) (hm : s.m = m) (hd : s.d = a.d)
    (hF : 2^m*(Y*D) + 2^m*(Y*D) ≤ F)
    (hC : a.ν * (cost a.α * (2*D)) + B + Y ≤ C)
    (hz : ∀ z : Point, |z.1| ≤ R → s.Ω z = 1) (Z : ℝ) :
    Good s a.coeffs (a.costs s.h R D L C F Z) := by
  subst m
  refine ⟨ha.nu,ha.cutoff,?_,fun i => (ha.background_cb i).enlarge hC,
    fun i => ha.slow.step i,?_,hz⟩
  · intro i
    rw [hd]
    exact kernel_data ha.alpha ha.upper ha.radius (EarlyKernel.εc_pos _ _)
      s.scale.pos i s.m
  · have h := ha.known_localized
    exact ⟨h.toCb.enlarge hF,h.width,h.support⟩

end Bounds

end Input

end GsqgSingular.EarlyEnergy
