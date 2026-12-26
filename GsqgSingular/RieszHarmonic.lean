/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszWeightedInverse
public import GsqgSingular.BandSmoothShift

@[expose] public section

/-!
# Uniform bounds for both signs of every periodic harmonic

The time-series index is independent of the lattice index. The
fundamental is treated at its exact reduced rate, without estimating
the reciprocal of this rate by the size of a period correction.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Bump Scales Profile density d kc floorK harmonicGap)
open Hyperplane (FullGraph ShiftBound resolventWeight)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {α R ε a k L δ C B ζ μ M : ℝ} {n : ℕ} {φ : ℝ → ℝ}

theorem on_moving_period (hR : 0 < R) {P : ℝ → Prop} (h : ∀ᶠ L : ℝ in atTop, P L) :
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ Ioc 0 R, P (movingLength n k) := by
  have ht : Tendsto (fun n : ℕ => 2*π*n/R) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop two_pi_pos).atTop_div_const hR
  obtain ⟨L,hL⟩ := eventually_atTop.mp h
  filter_upwards [ht.eventually (eventually_ge_atTop L)] with n hn
  exact fun k hk => hL _ (hn.trans (div_le_div_of_nonneg_left (by positivity) hk.1 hk.2))

def GridNorm (ν : Measure ℝ) [IsProbabilityMeasure ν] (α L δ M : ℝ) : Prop :=
  ∀ k : ℝ, 0 < k → (∃ n : ℤ, δ*n = k) →
    ∀ H : Operators ν α L k, ‖op H.A‖ ≤ M ∧ ‖op H.K‖ ≤ M

def PositiveHarmonics (ν : Measure ℝ) (α L k μ C : ℝ) : Prop :=
  ∀ j : ℕ, ∀ ζ : ℝ, (j = 1 ∧ 2*(k*μ) ≤ |ζ|) ∨ 2 ≤ j →
    WeightedInverse ν α L (j*k) ζ (C * Band.shiftCost j |ζ|)

def SignedHarmonics (ν : Measure ℝ) (α L k μ C : ℝ) : Prop :=
  ∀ j : ℤ, ∀ ζ : ℝ, (|(j:ℝ)| = 1 ∧ 2*(k*μ) ≤ |ζ|) ∨ 2 ≤ |(j:ℝ)| →
    WeightedInverse ν α L (k*j) ζ (C * Band.shiftCost j |ζ|)

omit [IsProbabilityMeasure ν] in
theorem PositiveHarmonics.signed (h : PositiveHarmonics ν α L k μ C) :
    SignedHarmonics ν α L k μ C := by
  intro j ζ hj
  have he : (j.natAbs:ℝ) = |(j:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [← he] at hj
  have hh : (j.natAbs = 1 ∧ 2*(k*μ) ≤ |ζ|) ∨ 2 ≤ j.natAbs := by exact_mod_cast hj
  have hw : Band.shiftCost j.natAbs |ζ| = Band.shiftCost j |ζ| := by
    simp only [Band.shiftCost,he,abs_abs]
  rcases le_total 0 (j:ℝ) with h₁|h₁
  · have hp := h j.natAbs ζ hh
    rwa [hw,he,abs_of_nonneg h₁,mul_comm (j:ℝ)] at hp
  have hp := (h j.natAbs (-ζ) (by rwa [abs_neg])).flip
  rwa [abs_neg,hw,he,abs_of_nonpos h₁,neg_mul,neg_neg,neg_neg,mul_comm (j:ℝ)] at hp

theorem rate_harmonics (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (h₀ : 0 < a) (hk : k ∈ Icc a R) (hn : 5*R < n)
    (hμ : μ ∈ Ioc (0:ℝ) 1)
    (hd : 2*movingPrice α R n < d (α-1))
    (hK : 2*movingPrice α R n ≤ floorK (α-1) R a/2)
    (hM : 1 ≤ M) (hgrid : GridNorm (density φ) α (movingLength n k) (k/n) M)
    (hgap : ∀ j : ℕ, 2 ≤ j → Gap (density φ) α (movingLength n k) (j*k) (harmonicGap (α-1) R/2))
    (hat : AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) μ) :
    SignedHarmonics (density φ) α (movingLength n k) k μ
      (max (firstPrice M (floorK (α-1) R a/2) R) (highPrice M (harmonicGap (α-1) R/2) a)) := by
  have hp := h₀.trans_le hk.1
  have hf := half_pos (Band.floorK_pos s h₀)
  have hh := half_pos (Band.harmonicGap_pos s)
  have h₁ := firstPrice_pos hM hf s.Rpos
  have h₂ := highPrice_pos hM hh h₀
  obtain ⟨_,hδ,_,hL,hper,he⟩ := movingLength_facts hp (by linarith [hk.2] : 5*k < n)
  apply PositiveHarmonics.signed
  intro j ζ hj
  rcases hj with ⟨rfl,ht⟩|hj
  · obtain ⟨H⟩ := movingBlock_exists ha hu s p h₀ hn hK hk
    obtain ⟨hA,hB⟩ := hgrid k hp ⟨_,he⟩ H.operators
    have h := H.first_shift (sub_pos.mpr hd)
      (moving_gap ha hu s p hn ⟨hp,hk.2⟩ H) hat hM hA hB hp hk.2 hμ.1 ht
    have hi := inverse_at_lattice ha hu s p hL hδ hper hp he H.operators (by positivity) h
    rw [Nat.cast_one,one_mul,Band.shiftCost,abs_one,ite_eq_left rfl]
    exact hi.weaken (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hk' : 0 < j*k := by positivity
  have he' : k/n*((j:ℤ)*(n:ℤ):ℤ) = (j:ℝ)*k := by
    rw [Int.cast_mul,Int.cast_natCast,mul_left_comm,he]
  have hne : (j:ℤ)*(n:ℤ) ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,mul_zero] at he'
    exact hk'.ne he'
  have hx : Nonempty (Operators (density φ) α (movingLength n k) (j*k)) := by
    rw [← he']
    exact operators_exist ha hu s p hL hδ hper hne
  obtain ⟨H⟩ := hx
  obtain ⟨hA,hB⟩ := hgrid _ hk' ⟨_,he'⟩ H
  have hw := H.high_shift hh hM hA hB (hgap j hj) h₀ hk.1 hj' rfl ζ
  have hi := inverse_at_lattice ha hu s p hL hδ hper hk' he' H (by positivity) hw
  rw [Band.shiftCost,abs_of_pos hj',ite_eq_right (by exact_mod_cast (by omega : j ≠ 1))]
  exact hi.weaken (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem harmonic_resolvent (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let a := 3/4*kc (density φ) (α-1) 0
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ k ∈ Icc a R, ∀ μ ∈ Ioc (0:ℝ) 1,
      AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) μ →
      SignedHarmonics (density φ) α (movingLength n k) k μ C := by
  intro a
  have hb := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  have h₀ : 0 < a := by unfold a; positivity
  obtain ⟨M,hM,h⟩ := operators_uniform ha hu s p
  have hK := half_pos (Band.floorK_pos s h₀)
  have hd := Band.d_pos s.exponent
  have ht := (movingPrice_limit ha R).const_mul 2
  rw [mul_zero] at ht
  refine ⟨max (firstPrice M (floorK (α-1) R a/2) R) (highPrice M (harmonicGap (α-1) R/2) a),
    lt_max_of_lt_left (firstPrice_pos hM hK s.Rpos),?_⟩
  filter_upwards [on_moving_period s.Rpos h,on_moving_period s.Rpos (all_harmonic_gaps ha hu s p),
    ht.eventually (gt_mem_nhds hK),ht.eventually (gt_mem_nhds hd),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (5*R))]
    with n hu' hh he hd' hn
  intro k hk μ hμ hat
  have hk' : k ∈ Ioc 0 R := ⟨h₀.trans_le hk.1,hk.2⟩
  obtain ⟨_,hδ,_,_,hper,he'⟩ := movingLength_facts hk'.1 (by linarith [hk.2] : 5*k < n)
  refine rate_harmonics ha hu s p h₀ hk hn hμ hd' (le_of_lt he) hM ?_ ?_ hat
  · rintro y hy ⟨j,rfl⟩
    exact hu' k hk' _ hδ hper j hy
  intro j hj
  have h₁ := (hh k hk' _ hδ hper (n:ℤ) (by rw [he']; exact hk.1) j hj).1
  rwa [he'] at h₁

end GsqgSingular.Riesz
