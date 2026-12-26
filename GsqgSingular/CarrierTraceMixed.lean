/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierTraceCutoff
public import GsqgSingular.CarrierSize
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-!
# Mixed derivatives on the whole strip and the four boundary traces
-/

noncomputable section
namespace GsqgSingular.Carrier

open Finset Horizontal Horizontal.VerticalJet
open scoped ContDiff

variable {ε T r x y : ℝ} {d p a b m : ℕ} {η : ℝ → ℝ} {Z : Coeff} {f : ℝ → ℂ}

def horizontal (d p a : ℕ) (Z : Coeff) (η : ℝ → ℝ) (r x : ℝ) : ℝ → ℂ :=
  ∑ j ∈ Icc d p, ∑ k ∈ shell j,
    ((r:ℂ)^j * iteratedDeriv a (localizedMode η j k) x) • Z j k

def traceValue (d p a : ℕ) (Z : Coeff) (η : ℝ → ℝ) (r : ℝ) (z : Point) : ℝ :=
  (horizontal d p a Z η r z.1 z.2).re

def mixed (ε : ℝ) (a b : ℕ) (F : Point → ℝ) (x y : ℝ) : ℝ :=
  iteratedDerivWithin b (fun u => iteratedDeriv a (fun t => F (t,u)) x) (domain ε) y

theorem Regular.real_trace (hf : Regular ε f) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hb : b ≤ m) (hy : y ∈ domain ε) :
    ‖iteratedDerivWithin b (fun u => (f u).re) (domain ε) y‖ ≤ size ε m f := by
  obtain ⟨v,rfl⟩ := hf m
  obtain ⟨hE,hd⟩ := domain_geometry h₀ hε
  have he (n : ℕ) (hn : n ≤ m) :
      Set.EqOn (iteratedDerivWithin n (fun u => (value 0 v u).re) (domain ε))
        (fun u => (value n v u).re) (domain ε) := by
    induction n with
    | zero => exact fun _ _ => by simp
    | succ n ih =>
      intro u hu
      rw [iteratedDerivWithin_succ]
      have ht : HasDerivWithinAt (fun w => (value n v w).re)
          (value (n+1) v u).re (domain ε) u :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _
          (deriv_component _ _ hE v hn hu)
      exact (ht.congr_of_mem (fun _ hw => ih (by omega) hw) hu).derivWithin (hd _ hu)
  rw [he b hb hy,size_value h₀ hε,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans
    ((value_le b v y).trans (norm_component_le _ _ b v))


theorem horizontal_regular (hZ : ∀ j k, Regular ε (Z j k))
    (d p a : ℕ) (η : ℝ → ℝ) (r x : ℝ) :
    Regular ε (horizontal d p a Z η r x) :=
  Regular.sum fun j _ => Regular.sum fun k _ => (hZ j k).smul _

theorem horizontal_derivative (hη : ContDiff ℝ ∞ η) (d p a : ℕ)
    (Z : Coeff) (r x y : ℝ) :
    HasDerivAt (fun t => horizontal d p a Z η r t y)
      (horizontal d p (a+1) Z η r x y) x := by
  simp only [horizontal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,iteratedDeriv_succ]
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => ?_
  exact (((localizedMode_smooth hη j k).differentiable_iteratedDeriv a
    (by simp) x).hasDerivAt.const_mul ((r:ℂ)^j)).mul_const (Z j k y)

theorem trace_derivative (hη : ContDiff ℝ ∞ η) (d p a : ℕ)
    (Z : Coeff) (r x y : ℝ) :
    HasDerivAt (fun t => traceValue d p a Z η r (t,y))
      (traceValue d p (a+1) Z η r (x,y)) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (horizontal_derivative hη d p a Z r x y)

theorem trace_iterated (hη : ContDiff ℝ ∞ η) (d p a i : ℕ)
    (Z : Coeff) (r y : ℝ) :
    iteratedDeriv i (fun t => traceValue d p a Z η r (t,y)) =
      fun t => traceValue d p (a+i) Z η r (t,y) := by
  induction i with
  | zero => simp
  | succ i ih =>
    funext x
    rw [iteratedDeriv_succ,ih,Nat.add_succ]
    exact (trace_derivative hη d p (a+i) Z r x y).deriv


theorem trace_smooth (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hη : ContDiff ℝ ∞ η) (d p a m : ℕ) (r : ℝ) :
    ContDiffOn ℝ m (traceValue d p a Z η r) (Set.univ ×ˢ domain ε) := by
  suffices hh : ContDiffOn ℝ m (fun z : Point => horizontal d p a Z η r z.1 z.2)
      (Set.univ ×ˢ domain ε) by
    exact Complex.reCLM.contDiff.comp_contDiffOn hh
  simp only [horizontal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ?_
  have ht : ContDiff ℝ m (iteratedDeriv a (localizedMode η j k)) := by
    rw [iteratedDeriv_eq_iterate]
    exact (ContDiff.iterate_deriv a (localizedMode_smooth hη j k)).of_le (by simp)
  exact (contDiffOn_const.mul (ht.comp contDiff_fst).contDiffOn).mul
    (((hZ j k).smooth h₀ hε m).comp contDiffOn_snd (fun _ hu => hu.2))

def traceCost (d p a : ℕ) (T : ℝ) (C : ℕ → ℤ → ℝ) :=
  ∑ j ∈ Icc d p, ∑ k ∈ shell j, modeCost a T j k * C j k

theorem traceCost_nonneg (hT : 0 ≤ T) {C : ℕ → ℤ → ℝ} (hC : ∀ j k, 0 ≤ C j k)
    (d p a : ℕ) : 0 ≤ traceCost d p a T C :=
  sum_nonneg fun _ _ => sum_nonneg fun j _ => mul_nonneg (modeCost_nonneg hT _ _ j)
    (hC _ j)


theorem horizontal_size (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε)
    (hε : ε ≤ 1/10) {n : ℕ} (hη : Cutoff η n T) (ha : a ≤ n)
    {C : ℕ → ℤ → ℝ} (hr : 0 ≤ r)
    (hC : ∀ j ∈ Icc d p, ∀ k ∈ shell j, r^j * size ε m (Z j k) ≤ C j k * r)
    (x : ℝ) :
    size ε m (horizontal d p a Z η r x) ≤ traceCost d p n T C * r := by
  let w (j : ℕ) (k : ℤ) := (r:ℂ)^j * iteratedDeriv a (localizedMode η j k) x
  have hv (j : ℕ) (k : ℤ) (_ : k ∈ shell j) : Regular ε (w j k • Z j k) :=
    (hZ j k).smul _
  refine (size_sum h₀ hε (s := Icc d p) (fun j _ => Regular.sum (hv j)) m).trans ?_
  rw [traceCost,sum_mul]
  refine sum_le_sum fun j hj => (size_sum h₀ hε (hv j) m).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun k hk => ?_
  unfold w
  rw [size_smul h₀ hε (hZ j k),norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hr,mul_comm (r^j),mul_assoc, mul_assoc]
  exact mul_le_mul (localizedMode_bound hη j k ha x) (hC j hj k hk)
    (mul_nonneg (by positivity) ((hZ j k).size_nonneg h₀ hε))
    (modeCost_nonneg hη.nonneg _ _ _)


theorem mixed_trace (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε)
    (hε : ε ≤ 1/10) {n i : ℕ} (hη : Cutoff η n T) (ha : i+a ≤ n) (hb : b ≤ m)
    {C : ℕ → ℤ → ℝ} (hr : 0 ≤ r)
    (hC : ∀ j ∈ Icc d p, ∀ k ∈ shell j, r^j * size ε m (Z j k) ≤ C j k * r)
    (x : ℝ) (hy : y ∈ domain ε) :
    ‖mixed ε a b (traceValue d p i Z η r) x y‖ ≤ traceCost d p n T C * r := by
  simp only [mixed,trace_iterated hη.1]
  exact ((horizontal_regular hZ d p (i+a) η r x).real_trace h₀ hε hb hy).trans
    (horizontal_size hZ h₀ hε hη ha hr hC x)

end GsqgSingular.Carrier
