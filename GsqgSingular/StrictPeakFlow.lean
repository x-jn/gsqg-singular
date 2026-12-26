module

public import GsqgSingular.StrictPeakBasic

@[expose] public section

/-! # Transport and positive rescaling of a strict flat maximum -/

noncomputable section
open Set
namespace GsqgSingular.StrictPeak

open TorusFlow SmoothLimit StripLimit

variable {α S T a t : ℝ} {f : Field} {χ : Path} {v : Velocity}

def During (S : ℝ) (χ : Path) : Prop := ∀ t ∈ Ico 0 S, Peak (χ t)

theorem off_lattice (ha : 1 < α) (hu : α ≤ 2) (h : Solves α f S χ v)
    (he : Function.Even f) (s u : Icc 0 S) {x : Point} (hx : x ∉ range lattice) :
    flow (of_solves h) s u x ∉ range lattice := by
  rintro ⟨k,hk⟩
  apply hx
  refine ⟨k,(flow (of_solves h) s u).injective ?_⟩
  have hl := flow_lattice (of_solves h) s u 0 k
  rw [zero_add,FlowReflection.origin_fixed ha hu h he,zero_add] at hl
  exact hl.trans hk

theorem transport (ha : 1 < α) (hu : α ≤ 2) (h : Solves α f S χ v)
    (he : Function.Even f) (hf : Peak f) (ht : t ∈ Icc 0 S) : Peak (χ t) := by
  let s : Icc 0 S := ⟨t,ht⟩
  let u : Icc 0 S := ⟨0,left_mem_Icc.mpr h.positive.le⟩
  intro x hx
  have hc : χ 0 (flow (of_solves h) s u x) = χ t x := flow_transport h s u x
  rw [h.initial] at hc
  rw [← hc,FlowReflection.origin_value ha hu h he ht]
  exact hf _ (off_lattice ha hu h he s u hx)

theorem maximal (ha : 1 < α) (hu : α ≤ 2) (hs : 0 < S)
    (hl : lifetime α f = ENNReal.ofReal S) (hm : Maximal α f χ v)
    (he : Function.Even f) (hf : Peak f) : During S χ := by
  intro t ht
  obtain ⟨s,h₁,h₂⟩ := exists_between ht.2
  have h := hm.solves s (ht.1.trans_lt h₁)
    (((ENNReal.ofReal_lt_ofReal_iff hs).mpr h₂).trans_eq hl.symm)
  exact transport ha hu h he hf ⟨ht.1,h₁.le⟩

theorem During.eq_iff (h : During S χ)
    (hs : ∀ s ∈ Ioo 0 S, Solves α f s χ v) (ht : t ∈ Ico 0 S) (x : Point) :
    χ t x = χ t 0 ↔ x ∈ range lattice := by
  obtain ⟨s,h₁,h₂⟩ := exists_between ht.2
  exact (h t ht).eq_iff ((hs s ⟨ht.1.trans_lt h₁,h₂⟩).periodic t ⟨ht.1,h₁.le⟩) x

theorem time_mem (ha : 0 < a) (hT : a * T = S) (ht : t ∈ Ico 0 T) :
    a * t ∈ Ico 0 S :=
  ⟨mul_nonneg ha.le ht.1,(mul_lt_mul_of_pos_left ht.2 ha).trans_eq hT⟩

theorem During.scale (h : During S χ) (ha : 0 < a) (hT : a * T = S) :
    During T (fun r => a • χ (a*r)) :=
  fun _ ht => (h _ (time_mem ha hT ht)).smul ha

theorem differential_smul (hf : SmoothPeriodic f) (a : ℝ) (u : List Bool) :
    differential u (a • f) = a • differential u f := by
  have h := StripLimit.differential_sum ({0} : Finset ℕ) (fun _ => a) (fun _ => f)
    (fun _ _ => hf) u
  change differential u (fun x => a * f x) = fun x => a * differential u f x
  simpa only [Finset.sum_singleton] using h

theorem scale_flat (h : FlatMaximum S χ) (ha : 0 < a) (hT : a * T = S)
    (hs : ∀ s ∈ Ioo 0 S, Solves α f s χ v) :
    FlatMaximum T (fun r => a • χ (a*r)) := by
  intro r hr
  have hu := time_mem ha hT hr
  obtain ⟨s,h₁,h₂⟩ := exists_between hu.2
  have hf := Lifetime.slice (hs s ⟨hu.1.trans_lt h₁,h₂⟩) (show a*r ∈ Icc 0 s from ⟨hu.1,h₁.le⟩)
  refine ⟨fun x => mul_le_mul_of_nonneg_left ((h _ hu).1 x) ha.le,?_⟩
  intro u hu'
  rw [differential_smul hf,Pi.smul_apply,(h _ hu).2 u hu',smul_zero]

end GsqgSingular.StrictPeak
