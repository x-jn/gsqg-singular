/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateEnvelope
public import GsqgSingular.PreparedYoungContinuity

@[expose] public section

/-!
# Analytic coefficient rows of the compact packet

Here b(t) denotes the positive multiplier ν⁻¹ on the moving clock.
It enters each Fourier coefficient before the graph is evaluated.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped MeasureTheory Filter
open PeriodicYoung (target)
open PreparedYoung (mesh size DataBound Close distance budget)
open scoped Topology

namespace Late
variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {W : Weights T} {ε α d lo ρ K R M S : ℝ} {m : ℕ}
    {F H : T → Field} {a a' b b' : T → ℝ}

/-- Actual compact-packet coefficients in the coordinate x=λX.
The frequency passed to the plane transform is λj/N. -/
def modes (α d : ℝ) (G : Grid) (F : T → Field) (a b : T → ℝ) : Family T :=
  fun t j => PreparedYoung.coeff α d (mesh G (a t)) (b t) (F t) j

/-- Geometry for the compact potential. -/
structure Window (W : Weights T) (ε α d lo ρ K R : ℝ) : Prop where
  thin : 0 < ε
  upper : ε ≤ 1/10
  lower : 1 < α
  singular : α < 2
  large : 8 ≤ d
  positive : 0 < lo
  radius : 0 ≤ ρ
  cap : 0 ≤ K
  room : 4*ρ^2*K ≤ PreparedYoung.c₀^2*d*lo
  support : 0 ≤ R
  time : ∀ t, W.w t = 1
  scale : ∀ t, W.ω t ≤ 1
  allowance : ∀ t, W.ρ t ≤ ρ

def Temporal (F : T → Field) (a b : T → ℝ) : Prop :=
  ∀ t : T, ∀ η : ℝ, 0 < η → ∀ᶠ s in 𝓝 t, Close η (F s) (F t) (a s) (a t) (b s) (b t)

namespace Window

variable (P : Window W ε α d lo ρ K R)

include P
omit [CompactSpace T] in
theorem one_le : 1 ≤ d := by linarith [P.large]

omit [CompactSpace T] in
theorem price_le (G : Grid) (m : ℕ) (t : T) (j : ℤ) :
    price G (ENNReal.ofReal K) W m t j ≤ PacketBudget.multiplier m K ρ (G.freq j) := by
  rw [price, PreparedYoung.mult_eq m P.cap,mul_comm]
  refine mul_le_mul (pow_le_pow_left₀ (P_nonneg (W.ω_pos t).le _) ?_ m)
    (Real.exp_monotone (mul_le_mul_of_nonneg_right (P.allowance t) (height_nonneg _ _)))
    (Real.exp_pos _).le (by positivity)
  simpa only [Horizontal.P,one_mul] using P_mono (P.scale t) (G.freq j)

omit [CompactSpace T] in
theorem packet_le (G : Grid) (m : ℕ) (t : T)
    (hb : 0 ≤ b t) (j : ℤ) (z : target) :
    price G (ENNReal.ofReal K) W m t j * ‖modes α d G F a b t j z‖ ≤
      PreparedYoung.packet α d K ρ G m F a b j (t,z) := by
  refine (mul_le_mul_of_nonneg_right (P.price_le G m t j) (norm_nonneg _)).trans ?_
  unfold PreparedYoung.packet PreparedYoung.value modes PreparedYoung.coeff
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb,← mul_assoc]
  have hp := (one_le_price G (ENNReal.ofReal K) W m t j).trans (P.price_le G m t j)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (zero_le_one.trans hp) hb)
  simpa only [iteratedDeriv_zero] using
    (Finset.single_le_sum (s := Finset.range (m+1))
      (f := fun i => ‖iteratedDeriv i (PreparedYoung.mode α d (mesh G (a t)) (F t) j) z‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos m)))

omit [CompactSpace T] in
theorem difference_le (G : Grid) (m : ℕ) (t : T) (j : ℤ) (z : target) :
    price G (ENNReal.ofReal K) W m t j *
      ‖(modes α d G F a b - modes α d G H a' b') t j z‖ ≤
      PreparedYoung.difference α d K ρ G m F H a a' b b' j (t,z) := by
  refine (mul_le_mul_of_nonneg_right (P.price_le G m t j) (norm_nonneg _)).trans ?_
  have hp := (one_le_price G (ENNReal.ofReal K) W m t j).trans (P.price_le G m t j)
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hp)
  simpa only [iteratedDeriv_zero, Pi.sub_apply, modes] using
    (Finset.single_le_sum (s := Finset.range (m+1))
      (f := fun i => ‖iteratedDeriv i (modes α d G F a b t j) z -
        iteratedDeriv i (modes α d G H a' b' t j) z‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos m)))

variable (hf : ∀ t, DataBound R lo ρ M (F t) (a t) (b t))

include hf
omit [CompactSpace T] in
theorem temporal_modes (ht : Temporal F a b) (G : Grid) (t : T) (j : ℤ)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ s in 𝓝 t, ∀ z ∈ target, ‖modes α d G F a b s j z - modes α d G F a b t j z‖ ≤ η := by
  let C := PreparedYoung.variation α d R M j
  let δ := η/(|C|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [ht t δ hδ] with s hs z hz
  obtain ⟨hi,_,_,ha,_,hm,hb⟩ := hf s
  obtain ⟨hj,hc,hM,_,_,_,hb'⟩ := hf t
  have hh : mesh G (a s) ∈ Icc (0:ℝ) M :=
    ⟨(PreparedYoung.mesh_pos _ (P.positive.trans_le ha)).le,
      (PreparedYoung.mesh_le G (P.positive.trans_le ha).le).trans hm⟩
  have he := PreparedYoung.coeff_dist P.lower P.singular (zero_lt_one.trans_le P.one_le)
    P.support hi hj hc hh hb hb' hM hs.1 ((PreparedYoung.mesh_dist G _ _).trans hs.2.1)
    hs.2.2 j (PeriodicYoung.target_subset hz)
  refine he.trans ((mul_le_mul_of_nonneg_left
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) hδ.le).trans_eq ?_)
  exact div_mul_cancel₀ _ (by positivity)

variable [Nonempty T]

omit [CompactSpace T] in
theorem distance_bound (hg : ∀ t, DataBound R lo ρ M (H t) (a' t) (b' t))
    (G : Grid) (m : ℕ) :
    Bound G (ENNReal.ofReal K) W m (modes α d G F a b - modes α d G H a' b')
      (distance α d K ρ G m F H a a' b b') := by
  have hd := PreparedYoung.distance_bound P.lower P.singular P.one_le P.positive P.radius
    P.cap P.room hf hg G m
  refine ⟨fun j => (hd j).2.1, PreparedYoung.distance_summable P.lower P.singular
    P.one_le P.positive P.radius P.cap P.room hf hg G m,fun t j z hz => ?_⟩
  exact (P.difference_le G m t j ⟨z,hz⟩).trans (le_ciSup (hd j).1 (t,⟨z,hz⟩))

omit [CompactSpace T] in
theorem budget_input (G : Grid) (m : ℕ) (hs : ∀ t, b t * size (F t) * a t ≤ S) :
    Bound G (ENNReal.ofReal K) W m (modes α d G F a b) (budget α d K ρ G m F a b) ∧
    (∑' j, budget α d K ρ G m F a b j) ≤ S * PreparedYoung.totalCost α lo m := by
  have hb (t : T) : 0 ≤ b t := (hf t).2.2.2.2.2.2.1
  obtain ⟨hp,hi,hq⟩ := PreparedYoung.weighted_sum P.lower P.singular P.one_le P.positive
    P.radius P.cap P.room (fun t => (hf t).1) (fun t => (hf t).2.2.2.1)
    (fun t => (hf t).2.2.2.2.1) hb hs G m
  have he (t : T) (j : ℤ) (z : target) :
      price G (ENNReal.ofReal K) W m t j * ‖modes α d G F a b t j z‖ ≤
        budget α d K ρ G m F a b j :=
    (P.packet_le G m t (hb t) j z).trans (le_ciSup (hp j) (t,z))
  refine ⟨⟨?_,hi,fun t j z hz => he t j ⟨z,hz⟩⟩,hq⟩
  let t := Classical.arbitrary T
  let z := Classical.choice PreparedYoung.target_nonempty
  exact fun j => (mul_nonneg (zero_le_one.trans (one_le_price _ _ _ _ _ _))
    (norm_nonneg _)).trans (he t j z)

theorem input (ht : Temporal F a b) (G : Grid) (m : ℕ) :
    Input G (ENNReal.ofReal K) W ε m (modes α d G F a b) (budget α d K ρ G m F a b) := by
  have hs (t : T) : b t * size (F t) * a t ≤ M*M*M := by
    obtain ⟨_,_,hs,ha,_,hm,hb⟩ := hf t
    have hM := (PreparedYoung.size_nonneg _).trans hs
    exact mul_le_mul (mul_le_mul hb.2 hs (PreparedYoung.size_nonneg _) hM) hm
      (P.positive.trans_le ha).le (mul_nonneg hM hM)
  exact ⟨(P.budget_input hf G m hs).1,P.thin,P.upper,P.time,
    fun t j => PreparedYoung.coeff_holomorphic P.lower P.singular _ _ _ (hf t).1 j,
    P.temporal_modes hf ht G⟩

end Window
end Late
end GsqgSingular.YoungStrip
