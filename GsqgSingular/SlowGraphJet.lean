/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.VerticalSmooth

@[expose] public section

/-!
# Restriction of smooth vertical signals to the compact bands

A continuous family of classical derivatives gives one continuous
Banach-valued curve. In particular the restriction takes the derivative
of the entire potential before restricting to the closed bands.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 500000
open Set
namespace GsqgSingular.SlowGraph
open Horizontal Horizontal.VerticalJet Horizontal.Compactness

/-- A family of vertical signals, with its exact successive derivatives. -/
structure Vertical (T : Type*) [TopologicalSpace T] where
  read : ℕ → T → ℝ → ℂ
  continuous : ∀ j, Continuous (fun x : T × ℝ => read j x.1 x.2)
  differentiates : ∀ j t y, HasDerivAt (read j t) (read (j+1) t y) y

namespace Vertical
variable {T : Type*} [TopologicalSpace T] (f : Vertical T)
    (E : Set ℝ) [CompactSpace E] (m : ℕ)

def part (t : T) (j : ℕ) : C(E,ℂ) :=
  ⟨fun y => f.read j t y.val, (f.continuous j).comp
    (continuous_const.prodMk continuous_subtypeVal)⟩

def jet (t : T) : Jet E m :=
  VerticalJet.mk E m (fun i => f.part E t i.val) fun i y hy => by
    rw [rep_of_mem _ hy]
    refine (f.differentiates i.val t y).hasDerivWithinAt.congr_of_mem
      (fun z hz => ?_) hy
    rw [rep_of_mem _ hz]
    rfl

theorem component (t : T) (i : Fin (m+1)) (y : E) :
    coord E m i (f.jet E m t) y = f.read i.val t y.val := rfl

theorem continuous_jet : Continuous (f.jet E m) := by
  have hc (i : Fin (m+1)) : Continuous (fun t => coord E m i (f.jet E m t)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (f.continuous i.val).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hv : Continuous (fun t => (f.jet E m t).val) :=
    (PiLp.continuous_toLp 1 _).comp (continuous_pi hc)
  exact hv.subtype_mk (fun t => (f.jet E m t).property)

def path : C(T, Jet E m) := ⟨f.jet E m, f.continuous_jet E m⟩

theorem path_coord (t : T) (i : Fin (m+1)) (y : E) :
    coord E m i (f.path E m t) y = f.read i.val t y.val := rfl


theorem path_bound {t : T} {A : ℝ} (h : 0 ≤ A)
    (hb : ∀ j ≤ m, ∀ y ∈ E, ‖f.read j t y‖ ≤ A) :
    ‖f.path E m t‖ ≤ (m+1:ℝ)*A := by
  rw [norm_eq_sum]
  have hc (i : Fin (m+1)) : ‖coord E m i (f.path E m t)‖ ≤ A :=
    (ContinuousMap.norm_le _ h).mpr fun y =>
      hb i.val (Nat.le_of_lt_succ i.isLt) y.val y.property
  refine (Finset.sum_le_sum (fun i _ => hc i)).trans_eq ?_
  simp [nsmul_eq_mul]

theorem path_zero {t : T} (hz : ∀ j ≤ m, ∀ y ∈ E, f.read j t y = 0) :
    f.path E m t = 0 := by
  refine VerticalJet.ext E m fun i => ContinuousMap.ext fun y => ?_
  rw [map_zero, zero_apply, path_coord]
  exact hz _ (Nat.le_of_lt_succ i.isLt) _ y.property

def scaled (c : C(T,ℂ)) : Vertical T where
  read j t y := c t * f.read j t y
  continuous j := (c.continuous.comp continuous_fst).mul (f.continuous j)
  differentiates j t y := (f.differentiates j t y).const_mul (c t)

def shift (q : ℕ) : Vertical T where
  read j := f.read (j+q)
  continuous j := f.continuous _
  differentiates j t y := by
    rw [show j+1+q = j+q+1 by omega]
    exact f.differentiates _ _ _

def normalized (q : ℕ) : Vertical T where
  read j t y := f.read (j+q) t y / (Nat.factorial q : ℂ)
  continuous j := (f.continuous _).div_const _
  differentiates j t y := by
    rw [show j+1+q = j+q+1 by omega]
    exact (f.differentiates _ _ _).div_const _

theorem normalized_bound (q j : ℕ) (t : T) (y : ℝ) :
    ‖(f.normalized q).read j t y‖ ≤ ‖f.read (j+q) t y‖ := by
  change ‖_ / (_ : ℂ)‖ ≤ _
  rw [norm_div, Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos q))

end Vertical
end GsqgSingular.SlowGraph
