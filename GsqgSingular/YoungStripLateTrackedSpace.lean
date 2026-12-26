/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateMoving
public import GsqgSingular.LateIterationSpace

@[expose] public section

/-!
# Uniform realization of paths on a variable time interval
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped
open LateIteration (pad pad_coeff clamp Common Tracked)
open LateGraph (Moving)
open PreparedYoung (packetGrid spanBox)
open PacketBudget (cap)
open StripTimes (q)

namespace Late

variable (I : Set ℝ) [CompactSpace I]
    {P : Moving} {E : Set ℝ} [CompactSpace E]
    {G : Grid} {J J' : ℝ≥0∞} {m : ℕ} {K ε α C H T l lo ρ A : ℝ}

/-- In the common norm the analytic radius is zero. Changing the cap
therefore preserves the coefficient paths and costs at most one. -/
def changeCap (G : Grid) (J J' : ℝ≥0∞) :
    Mask G J J' (LateIteration.uniform I) (LateIteration.uniform I) where
  scalar _ := 1
  cost := 1
  nonneg := zero_le_one
  scale _ := le_rfl
  factor j t := by
    rw [norm_one,one_mul,one_mul,factor_eq,factor_eq]
    change Real.exp (0*_) / 1 ≤ Real.exp (0*_) / 1
    simp

theorem changeCap_coeff (u : Space G J (LateIteration.uniform I) E m) (j : ℤ) :
    coeff ((changeCap I G J J').map E m u) j = coeff u j := by
  rw [Mask.coefficient]
  exact one_smul ℂ _

theorem changeCap_bound (u : Space G J (LateIteration.uniform I) E m) :
    ‖(changeCap I G J J').map E m u‖ ≤ ‖u‖ :=
  ((changeCap I G J J').sum_bound u).trans_eq (one_mul _)


theorem pad_plain_weight (P : Moving) (K k : ℝ) (u : C(P.Time,Jet E m)) :
    weight (LateIteration.uniform I) 0 k (u.comp (clamp I P)) ≤
      weight (uniform P.W) (ENNReal.ofReal K) k u := by
  refine Weights.envelope_le _ _ _ (weight_nonneg ..) fun t => ?_
  let s := clamp I P t
  have he := (atFreq (uniform P.W) (ENNReal.ofReal K) k).le_envelope k u s
  rw [factor_eq] at he ⊢
  change Real.exp (0 * height 0 k) / 1 * Horizontal.A 1 k (u s) ≤ _
  rw [zero_mul,Real.exp_zero,div_one,one_mul]
  refine le_trans ?_ he
  change Horizontal.A 1 k (u s) ≤
    Real.exp (P.W.ρ s * height (ENNReal.ofReal K) k) / 1 * Horizontal.A 1 k (u s)
  rw [div_one]
  exact le_mul_of_one_le_left (A_nonneg zero_le_one _ _)
    (Real.one_le_exp (mul_nonneg (P.W.ρ_nonneg s) (height_nonneg _ _)))

theorem pad_plain (u : P.Paths G K E m) :
    ‖pad I u‖ ≤ ‖(normalize G (ENNReal.ofReal K) P.W).map E m u‖ := by
  refine hasSum_le (fun j => ?_) (hasSum_weight _) (hasSum_weight _)
  rw [pad_coeff,normalize_coeff]
  exact pad_plain_weight I P K _ _


abbrev liftCap (G : Grid) (K : ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    Common I G E m →L[ℂ] Space G (ENNReal.ofReal K) (LateIteration.uniform I) E m :=
  (changeCap I G 0 (ENNReal.ofReal K)).map E m

abbrev dropCap (G : Grid) (K : ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    Space G (ENNReal.ofReal K) (LateIteration.uniform I) E m →L[ℂ] Common I G E m :=
  (changeCap I G (ENNReal.ofReal K) 0).map E m

theorem lift_bound (u : Graph P.W ε C H l m) :
    ‖liftCap I (packetGrid H l) (cap C l) (domain ε) m (pad I u)‖ ≤
      ‖plain P.W ε C H l m u‖ :=
  (changeCap_bound I _).trans (pad_plain I u)

theorem lift_atom (u : P.Paths G K (domain ε) m) (t : I) (y : domain ε) (j : ℤ) :
    atom (liftCap I G K (domain ε) m (pad I u)) t y j = atom u (clamp I P t) y j := by
  rw [atom,atom,liftCap,changeCap_coeff,pad_coeff]
  rfl

theorem drop_atom (v : Space G (ENNReal.ofReal K) (LateIteration.uniform I) (domain ε) m)
    (t : I) (y : domain ε) (j : ℤ) :
    atom (dropCap I G K (domain ε) m v) t y j = atom v t y j := by
  rw [atom,atom,dropCap,changeCap_coeff]


variable {X R : Type*} [TopologicalSpace X] {Q : X → Moving}
    {σ : X → spanBox l → Icc 0 T} {L U : X → spanBox l → ℝ}

def point (Q : X → Moving) (hq : ∀ z, (Q z).Q = q l) (z : X) (t : I) : spanBox l :=
  embed (Q z) (hq z) (clamp I (Q z) t)

def extend (Q : X → Moving) (hq : ∀ z, (Q z).Q = q l) (f : X → spanBox l → R)
    (z : X) (t : I) := f z (point I Q hq z t)

omit [CompactSpace I] in
theorem point_continuous (hq : ∀ z, (Q z).Q = q l)
    (hs : Continuous fun z => (Q z).a) :
    Continuous (Function.uncurry (point I Q hq)) := by
  have h : Continuous fun p : X × I => max (Q p.1).a (min 0 p.2.val) :=
    (hs.comp continuous_fst).max (continuous_const.min continuous_snd.subtypeVal)
  exact h.subtype_mk (fun p => (point I Q hq p.1 p.2).property)

omit [CompactSpace I] in
theorem Clocks.extend (h : Clocks lo ρ A l σ L U)
    (hq : ∀ z, (Q z).Q = q l) (hs : Continuous fun z => (Q z).a) :
    Clocks lo ρ A l (extend I Q hq σ) (extend I Q hq L) (extend I Q hq U) :=
  let f := continuous_fst.prodMk (point_continuous I hq hs)
  ⟨h.time.comp f,h.freq.comp f,h.speed.comp f,fun z t => h.bounds z (point I Q hq z t)⟩

end Late
end GsqgSingular.YoungStrip

