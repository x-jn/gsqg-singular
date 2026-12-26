/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRowExpansion

@[expose] public section

/-!
# The leading periodic shear defect with a uniform fourth-order error

The Riemann zeta values here are defined by the absolutely convergent
real Dirichlet series. Its index starts at one.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open Band (Profile Bump density U d)

variable {q L α s y ε : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def realZeta (s : ℝ) := ∑' n : ℕ, ((n+1:ℕ):ℝ)^(-s)

theorem realZeta_sum (hs : 1 < s) :
    HasSum (fun n : ℕ => ((n+1:ℕ):ℝ)^(-s)) (realZeta s) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr
    (show -s < -1 by linarith))).hasSum

theorem realZeta_pos (hs : 1 < s) : 0 < realZeta s :=
  (realZeta_sum hs).summable.tsum_pos (fun _ => by positivity) 0 (by positivity)

theorem realZeta_scale (hs : 1 < s) (hL : 0 < L) (C : ℝ) :
    HasSum (fun n : ℕ => C*(((n+1:ℕ):ℝ)*L)^(-s)) (C*realZeta s*L^(-s)) := by
  refine (((realZeta_sum hs).mul_left C).mul_right _).congr_fun fun n => ?_
  rw [mul_rpow (Nat.cast_nonneg _) hL.le,mul_assoc]

theorem shear_pairs (hq : q ∈ Ioo (0:ℝ) 1) (he : ε ≤ 1/4) (p : Profile ε ν)
    (hL : 10 < L) (y : ℝ) :
    HasSum (fun n : ℕ => U ν q (y+((n+1:ℕ):ℝ)*L) + U ν q (y-((n+1:ℕ):ℝ)*L))
      (periodicU ν q L y - U ν q y) := by
  have h := (hasSum_nat_add_iff' 1).mpr (periodicU_series hq he p hL y).nat_add_neg
  simp only [Finset.sum_range_one,Nat.cast_zero,Int.cast_zero,zero_mul,
    add_zero,sub_zero,Int.cast_natCast,Int.cast_neg,neg_mul,← sub_eq_add_neg] at h
  rwa [show periodicU ν q L y + U ν q y - (U ν q y + U ν q y) =
    periodicU ν q L y - U ν q y by ring] at h

def shearLead (ν : Measure ℝ) (q : ℝ) :=
  2*d q*q*(q+1)*firstMoment ν*realZeta (q+2)

def shearTail (q : ℝ) := 2*d q*rowPrice q*realZeta (q+4)

theorem shearLead_pos (hq : q ∈ Ioo (0:ℝ) 1) (he : ε ≤ 1/4) (p : Profile ε ν) :
    0 < shearLead ν q := by
  have := hq.1
  have := firstMoment_pos he p
  have := Band.d_pos hq
  have := realZeta_pos (show 1 < q+2 by linarith [hq.1])
  unfold shearLead
  positivity

theorem shearTail_pos (hq : q ∈ Ioo (0:ℝ) 1) : 0 < shearTail q := by
  have := rowPrice_pos hq.1
  have := Band.d_pos hq
  have := realZeta_pos (show 1 < q+4 by linarith [hq.1])
  unfold shearTail
  positivity

theorem shear_expansion (ha : 1 < α) (hu : α < 2) (he : ε ≤ 1/4) (p : Profile ε ν)
    (hL : 10 < L) (hy : |y| < 7/2) :
    |shearError ν α L y + shearLead ν (α-1)*y*L^(-(α+1))| ≤
      shearTail (α-1)*L^(-(α+3)) := by
  let q := α-1
  have hq : q ∈ Ioo (0:ℝ) 1 := ⟨by unfold q; linarith,by unfold q; linarith⟩
  have hL' : 0 < L := by linarith
  have h₁ := (shear_pairs hq he p hL y).add
    (realZeta_scale (show 1 < q+2 by linarith [hq.1]) hL' (2*d q*q*(q+1)*firstMoment ν*y))
  have h₂ := realZeta_scale (show 1 < q+4 by linarith [hq.1]) hL' (2*d q*rowPrice q)
  have h₃ (n : ℕ) := abs_le.mp
    (shear_pair_expansion hq he p (show 10 < ((n+1:ℕ):ℝ)*L by
      apply hL.trans_le
      exact le_mul_of_one_le_left hL'.le (by exact_mod_cast Nat.succ_pos n)) hy)
  rw [show α+1 = q+2 by unfold q; ring,show α+3 = q+4 by unfold q; ring,
    shearTail,shearLead,shearError,
    show 2*d (α-1)*(α-1)*(α-1+1)*firstMoment ν*realZeta (q+2)*y =
      2*d q*q*(q+1)*firstMoment ν*y*realZeta (q+2) by unfold q; ring,abs_le]
  exact ⟨hasSum_le (fun n => (h₃ n).1) h₂.neg h₁,hasSum_le (fun n => (h₃ n).2) h₁ h₂⟩

end GsqgSingular.Riesz
