/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyInput
public import GsqgSingular.EarlyEnergyLocal
public import GsqgSingular.EarlyProfileSupport

@[expose] public section

/-!
# Returning to the true kernel

The actual time derivative of the regularized solution is inserted in
the uncut equation. The young exterior field cancels on the support of
the gradient. For the last error term the convolution samples only the
horizontal tail. The inner kernel error instead uses a global C bound.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word jet step axis SupBound)
open EarlyProfile (conv Margins)
open EarlyKernel (εc kc kcComp Kd cost)
open PV.Convolution (component)

variable {m n : ℕ} {u W : Field} {B R L D : ℝ} {x : Point}

def band (x : Point) : Prop := 80/100 ≤ |x.2| ∧ |x.2| ≤ 120/100

theorem not_band_open (hx : ¬band x) : ∀ᶠ y in 𝓝 x, ¬band y := by
  have hc : IsClosed {y : Point | band y} :=
    (isClosed_le continuous_const continuous_snd.abs).inter
      (isClosed_le continuous_snd.abs continuous_const)
  exact hc.isOpen_compl.mem_nhds (show x ∈ {y : Point | band y}ᶜ from hx)

theorem outside_gradient (hW : Margins W) (hx : ¬band x) : fderiv ℝ W x = 0 := by
  have hc := continuous_snd.abs.continuousAt (x := x)
  unfold band at hx
  by_cases hs : |x.2| < 85/100
  · have he : W =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [hc.eventually (gt_mem_nhds hs)] with y hy
      exact hW.1 _ (le_of_lt hy)
    rw [he.fderiv_eq]
    simp
  have hl : 115/100 < |x.2| := by
    by_contra! h
    exact hx ⟨by linarith,by linarith⟩
  have he : W =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hc.eventually (lt_mem_nhds hl)] with y hy
    exact hW.2 _ (le_of_lt hy)
  rw [he.fderiv_eq]
  simp

theorem one_sub_cut (h : Cb m u L) : Cb m (1-u) (1+L) := by
  have hh : Cb m 1 1 := by
    refine ⟨contDiff_const,zero_le_one,?_⟩
    intro w hw x
    cases w using List.reverseRecOn with
    | nil => simp [jet]
    | append_singleton w i =>
      have he : step 1 i (1 : Field) = 0 := by funext y; simp [step]
      rw [GlobalEnergy.jet_snoc, he]
      exact (AtPoint.vanish (f := 0) (m := w.length) (x := x) EventuallyEq.rfl
        zero_le_one).bound w le_rfl
  refine ⟨hh.reg.sub h.reg,add_nonneg zero_le_one h.nonneg,?_⟩
  intro w hw x
  rw [jet_sub hh.reg h.reg hw, Pi.sub_apply]
  exact (abs_sub _ _).trans (add_le_add (hh.bound w hw x) (h.bound w hw x))

namespace Input

variable (a : Input)

/-- Coordinate form of the velocity defect after discarding the young
term on the set where it acts by zero. -/
def defect (u : Field) (V : Point → Point) (i : Bool) :=
  coord (V-a.O) i + a.ν • coord (Kd a.α a.d u - conv a.kernel u) i +
    a.ν • ((1-a.cut)*coord (conv a.kernel u) i)

def residual (V Y : Point → Point) (W dt : Field) : Field :=
  fun x => dt x + fderiv ℝ W x
    (((2*a.χ*x.1+a.shear*x.2,(0:ℝ)) + a.ν • Kd a.α a.d W x) + V x + Y x)

variable {a : Input} {V Y : Point → Point} {dt : Field}

theorem residual_outside (hW : Margins W) (ht : ∀ x, dt x = -(fderiv ℝ W x (a.vel u x)))
    (hx : ¬band x) : a.residual V Y W dt x = 0 := by
  rw [residual, ht, outside_gradient hW hx]
  simp

theorem residual_identity (ha : 1 < a.α) (hb : a.α < 2) (hd : 0 < a.d)
    (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 a.Wb) (he : W = a.Wb + u)
    (hW : Margins W) (ht : ∀ x, dt x = -(fderiv ℝ W x (a.vel u x)))
    (hY : ∀ x, band x → a.Y x = Y x) :
    a.residual V Y W dt =
      a.defect u V false * step 1 false W + a.defect u V true * step 1 true W := by
  funext x
  by_cases hx : band x
  · rw [residual, ht, neg_add_eq_sub, ← map_sub]
    let D : Point → Point := fun y =>
      (((2*a.χ*y.1+a.shear*y.2,(0:ℝ)) + a.ν • Kd a.α a.d W y) + V y + Y y) - a.vel u y
    have h (i : Bool) : coord D i x = a.defect u V i x := by
      have hkd : Kd a.α a.d W = Kd a.α a.d a.Wb + Kd a.α a.d u := by
        rw [he, EarlyKernel.Kd_add ha hb hd hw hu]
      cases i <;>
        simp only [D, vel, fixed, background, defect, cut, coord, component, hkd, hY x hx,
          Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
          Pi.smul_apply, Pi.one_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    change fderiv ℝ W x (D x) = _
    rw [dot, h, h]
    rfl
  · rw [residual_outside hW ht hx]
    simp only [Pi.add_apply, Pi.mul_apply, step, outside_gradient hW hx]
    simp

/-- The first unweighted constant here is 1. For the second estimate all
points in the convolution square are in the region of the ray bound. -/
theorem difference_at (ha : 1 < a.α) (hb : a.α < 2) (hd : 0 < a.d)
    (hu : Cb (m+1) u 1) (i : Bool) (x : Point) :
    AtPoint m x (coord (Kd a.α a.d u - conv a.kernel u) i)
      (4 * cost a.α * Real.exp (-100000*a.M)) := by
  have hε := EarlyKernel.εc_pos a.α a.M
  have hc : ContDiff ℝ m (conv a.kernel u) :=
    (EarlyKernel.conv_smooth _ hd hε hu.reg.continuous).of_le (by simp)
  have ht := (EarlyKernel.Kd_regular ha hb hd hu.reg).sub hc
  have hC := EarlyKernel.cost_pos ha
  refine ⟨?_,by positivity,?_⟩
  · cases i
    · exact ht.fst.contDiffAt
    · exact ht.snd.contDiffAt
  intro w hw
  have h := EarlyKernel.error_jet_early ha hb hd (M := a.M) (x := x) hu.reg hw zero_le_one
    (fun j y _ => hu.bound (j::w) (by simp only [List.length_cons]; omega) y) i
  rw [mul_one] at h
  exact h

theorem horizontal_at (ha : 1 < a.α) (hb : a.α < 2) (hd : 0 < a.d)
    (hu : Cb (m+1) u 1) (hξ : Cb m a.cut L)
    (h₁ : ∀ X, |X| ≤ R → a.ξ X = 1)
    (ht : ∀ w : Word, w.length ≤ m+1 → ∀ y : Point, R-a.d ≤ |y.1| →
      |jet 1 w u y| ≤ Real.exp (-90000*a.M))
    (i : Bool) (x : Point) :
    AtPoint m x ((1-a.cut)*coord (conv a.kernel u) i)
      (2^m * ((1+L) * (cost a.α * (2*Real.exp (-90000*a.M))))) := by
  have hε := EarlyKernel.εc_pos a.α a.M
  have hC := EarlyKernel.cost_pos ha
  have hL := hξ.nonneg
  rcases lt_or_ge |x.1| R with hx|hx
  · refine AtPoint.vanish ?_ (by positivity)
    filter_upwards [(continuous_fst.abs.continuousAt (x := x)).eventually
      (gt_mem_nhds hx)] with y hy
    show ((1-a.cut)*coord (conv a.kernel u) i) y = 0
    rw [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, cut, h₁ _ (le_of_lt hy), sub_self, zero_mul]
  refine ((one_sub_cut hξ).atPoint x).times ?_
  rw [a.conv_component hd hu.reg.continuous]
  have hreg := EarlyKernel.act_smooth a.α hd hε hu.reg.continuous i
  refine ⟨(hreg.of_le (m := m) (by simp)).contDiffAt,by positivity,fun w hw => ?_⟩
  exact EarlyKernel.kc_jet_tail ha hb hd hε hu.reg (by omega) (Real.exp_pos _).le hx
    (ht w (by omega)) (fun j => ht (j::w) (by simp only [List.length_cons]; omega)) i

def defectCost (a : Input) (m : ℕ) (L : ℝ) :=
  Real.exp (-50000*a.M) +
    a.ν * (4 * cost a.α * Real.exp (-100000*a.M)) +
    a.ν * (2^m * ((1+L) * (cost a.α * (2*Real.exp (-90000*a.M)))))

def residualCost (a : Input) (m : ℕ) (D L : ℝ) :=
  2 * (2^m * (a.defectCost m L * (D+1)))

/-- Pointwise and Sobolev estimates on the extended residual. The
true old field is required only at points in the smaller rectangle. -/
theorem residual_bound (ha : 1 < a.α) (hb : a.α < 2) (hd : 0 < a.d) (hν : 0 ≤ a.ν)
    (hu : Cb (m+1) u 1) (hw : Cb (m+1) a.Wb D) (he : W = a.Wb + u)
    (hW : Margins W) (ht : ∀ x, dt x = -(fderiv ℝ W x (a.vel u x)))
    (hY : ∀ x, band x → a.Y x = Y x)
    (hξ : Cb m a.cut L) (h₁ : ∀ X, |X| ≤ R → a.ξ X = 1)
    (htail : ∀ w : Word, w.length ≤ m+1 → ∀ y : Point, R-a.d ≤ |y.1| →
      |jet 1 w u y| ≤ Real.exp (-90000*a.M))
    {Rb : ℝ} (hRb : 0 ≤ Rb)
    (hV : ∀ x ∈ strip Rb, band x → ∀ i,
      AtPoint m x (coord (V-a.O) i) (Real.exp (-50000*a.M))) :
    StripBound m Rb (a.residualCost m D L) (a.residual V Y W dt) := by
  have hv (x : Point) (hx : ¬band x) :
      a.residual V Y W dt =ᶠ[𝓝 x] (0 : Field) := by
    filter_upwards [not_band_open hx] with y hy
    exact residual_outside hW ht hy
  refine ⟨hRb,?_,fun x hx => hv x (fun h => by linarith only [hx,h.2])⟩
  intro x hx
  by_cases hy : band x
  · have hreg : Cb (m+1) W (D+1) := he.symm ▸ hw.plus hu
    have hD (i : Bool) : AtPoint m x (a.defect u V i) (a.defectCost m L) :=
      ((hV x hx hy i).plus ((difference_at ha hb hd hu i x).scale hν)).plus
        ((horizontal_at ha hb hd hu hξ h₁ htail i x).scale hν)
    have hprod (i : Bool) :
        AtPoint m x (a.defect u V i * step 1 i W) (2^m*(a.defectCost m L*(D+1))) :=
      (hD i).times ((hreg.step i).atPoint x)
    have h₀ : ContDiff ℝ 1 u := hu.reg.of_le (by simp)
    have h₁ : ContDiff ℝ 1 a.Wb := hw.reg.of_le (by simp)
    rw [residual_identity ha hb hd h₀ h₁ he hW ht hY, residualCost, two_mul]
    exact (hprod false).plus (hprod true)
  · have hC := EarlyKernel.cost_pos ha
    have hD := hw.nonneg
    have hL := hξ.nonneg
    exact AtPoint.vanish (hv x hy) (by unfold residualCost defectCost; positivity)

end Input

end GsqgSingular.EarlyEnergy
