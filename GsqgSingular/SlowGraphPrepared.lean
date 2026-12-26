/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphPacking
public import GsqgSingular.SlowGraphRows
public import GsqgSingular.PreparedOldField

@[expose] public section

/-!
# Applying the prescribed-field construction to the actual strip

A uniform threshold works for every admissible moving frame with terminal
frequency in the specified compact interval. The field is evaluated on
the integer grid of the prepared exterior and varies with the frame.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Filter Real
namespace GsqgSingular.SlowGraph
open Causal StripTimes PacketBudget

variable {α A ε H B l T R lo hi : ℝ} {a m : ℕ} {P : Profile α ε m}

def envelope (α A B H l : ℝ) (L : Scalar T) (n : ℤ) :=
  PreparedOld.unitCost α A B l *
    PreparedOld.commonWeight (cells H l) (PreparedOld.cutoff α A B l) L n

def fieldCost (B : ℝ) (m : ℕ) :=
  exp (4*xiFactor (PreparedOld.constant B)) * 2^m * (m+1:ℝ)

structure Prepared (P : Profile α ε m) (A H B lo hi R : ℝ) (a : ℕ) (l : ℝ) : Prop
    extends Ready P A H lo R a l where
  constant : 1 ≤ B
  upper : hi*l^2 ≤ exp l
  largeR : 2 ≤ boxSize α l
  degree : 3 ≤ PreparedOld.degree A l
  scales : PreparedOld.Scales (PreparedOld.constant B) (radius α 20 l)
    (PreparedOld.cutoff α A B l) (PreparedOld.degree A l)
  packed : ∀ lam, 0 < lam → lam ≤ exp ((2*H+1)*l) →
    lam / (cells H l : ℝ) ≤ PreparedOld.cutoff α A B l
  field : ∀ {T : ℝ} (S : Strip T H l), lo ≤ S.f → S.f ≤ hi →
    2 * (∑' n, envelope α A B H l S.frequency n) ≤ PreparedOld.upperPower α A l
  cost : fieldCost B m ≤ q l
  source : q l ^ 2 * PreparedOld.upperPower α A l ≤ sizeScale l / 2

theorem prepared (P : Profile α ε m) (hA : 0 < A) (hH : 0 ≤ H) (hB : 1 ≤ B)
    (hlo : 0 < lo) (hi R : ℝ) (a : ℕ) :
    ∀ᶠ l in atTop, Prepared P A H B lo hi R a l := by
  have hg := zero_lt_one.trans_le (PreparedOld.const_ge hB)
  filter_upwards [ready P A H hlo R a, high_small hi,
    PreparedOld.scale_choice P.lower P.upper hH hA hg 0,
    PreparedOld.field_weight P.lower P.upper hH hA hB hlo,
    tendsto_q.eventually_ge_atTop (fieldCost B m), field_small P.lower A]
    with l hr hh hs hw hc hf
  refine ⟨hr,hB,hh,hs.1,hs.2.1,hs.2.2.1,fun _ hp hk => (hs.2.2.2 _ hp hk).1,?_,hc,hf⟩
  intro T S hmin hmax
  let : Nonempty (Time T) := ⟨⟨0,Set.left_mem_Icc.mpr S.time.le⟩⟩
  exact (hw S.frequency (S.frequency_lower hr.large hmin)
    (S.frequency_upper hmax hh)).2.1

namespace Prepared

variable (h : Prepared P A H B lo hi R a l) (S : Strip T H l)
    (hlo : lo ≤ S.f) (hhi : S.f ≤ hi) (X : C(Time T, PreparedOld.Input α B l))

def fieldPath : Clock.Exterior (S.clock α A h.large) (PreparedOld.grid H l) where
  α := α
  D := width α l
  B := B
  d := radius α 20 l
  R := boxSize α l
  Ξ := PreparedOld.cutoff α A B l
  N := PreparedOld.degree A l
  input := X
  large := h.largeR
  positive := radius_pos _ _ _
  box := box_large P.lower _
  width := width_pos _ _
  constant := h.constant
  degree := h.degree
  cutoff := h.scales
  packed t := h.packed _ (S.frequency_pos t) (S.frequency_upper hhi h.upper t)

theorem fieldPath_stream (t : Time T) :
    (h.fieldPath S hhi X).stream t = PreparedOld.stream A H (S.frequency t) (X t) := rfl

theorem supportCost_le :
    (S.clock α A h.large).supportCost m (2 * PreparedOld.cutoff α A B l) *
      (m+1:ℝ) ≤ fieldCost B m := by
  have hq := q_pos l
  have hc := cap_pos A l
  have hd := radius_pos α 20 l
  have hb := zero_lt_one.trans_le (PreparedOld.const_ge h.constant)
  have hx := zero_lt_one.trans_le (xiFactor_ge hb.le)
  have hk : 2*unitScale α A l*(2*PreparedOld.cutoff α A B l) =
      (4*xiFactor (PreparedOld.constant B))/q l := by
    unfold unitScale PreparedOld.cutoff xi
    field_simp
    ring
  have he := exp_monotone (div_le_self (show 0 ≤ 4*xiFactor (PreparedOld.constant B)
    by positivity) (q_ge_one l))
  have hpos := h.scales.pos
  have hp : 1 + 2*PreparedOld.cutoff α A B l ≤ 2 := by linarith [h.scales.le]
  unfold Clock.supportCost fieldCost
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hp m) (by positivity)
    (exp_pos _).le
  change exp (2*unitScale α A l*(2*PreparedOld.cutoff α A B l)) ≤ _
  rwa [hk]

include hlo

theorem source_bound :
    q l * (h.fieldPath S hhi X).size m ≤ sizeScale l / 2 := by
  let L := h.fieldPath S hhi X
  have hq := q_pos l
  have hn : 0 ≤ ∑' n, L.bound n := tsum_nonneg L.bound_nonneg
  have hs : 2 * (∑' n, L.bound n) ≤ PreparedOld.upperPower α A l := h.field S hlo hhi
  have hk : (S.clock α A h.large).supportCost m (2*L.Ξ) * (m+1:ℝ) ≤ q l :=
    (h.supportCost_le S).trans h.cost
  have hsize : L.size m ≤ q l * PreparedOld.upperPower α A l := by
    rw [Clock.Exterior.size, ← mul_assoc]
    exact mul_le_mul hk (by linarith only [hn,hs]) hn hq.le
  refine (mul_le_mul_of_nonneg_left hsize hq.le).trans ?_
  rw [← mul_assoc, ← sq]
  exact h.source

theorem size_le_one : (h.fieldPath S hhi X).size m ≤ 1 := by
  have hb := (le_mul_of_one_le_left ((h.fieldPath S hhi X).size_nonneg m)
    (q_ge_one l)).trans (h.source_bound S hlo hhi X)
  linarith only [hb,h.toReady.size_le]

theorem force_bound : T * (h.fieldPath S hhi X).size m ≤ sizeScale l / 2 :=
  (mul_le_mul_of_nonneg_right (S.length.trans h.time)
    ((h.fieldPath S hhi X).size_nonneg m)).trans (h.source_bound S hlo hhi X)

theorem budget :
    Clock.Budget (P.kernel (radius α 20 l)) (Clock.complexify (S.speedPath α))
      ((h.fieldPath S hhi X).rows m P.small S.shearPath) (sizeScale l)
      1 ((h.fieldPath S hhi X).rowCost m S.shearPath) :=
  (h.fieldPath S hhi X).budget m P.small S.shearPath _ _ (size_pos l).le
    h.toReady.distorted h.toReady.exterior (h.force_bound S hlo hhi X)
    (h.toReady.contract S _ (h.size_le_one S hlo hhi X))

end Prepared
end GsqgSingular.SlowGraph
