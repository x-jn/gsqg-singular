/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileSource
public import GsqgSingular.LateStartMask
public import GsqgSingular.LateGraphSlice
public import GsqgSingular.LateIterationRow

@[expose] public section

/-!
# A fixed-time coefficient sum on the active part of the clock

We retain the individual jet denominators before evaluating at the
given time. Replacing them by the maximum price on the whole clock
would introduce the large initial factor in the active interval.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 155000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 920000
open Set Filter
open scoped ENNReal
namespace GsqgSingular.LateProfile.Lattice.Instant
open Horizontal Horizontal.Capped LateGraph LateIteration Propagator
open scoped LateGraph.Moving
open LateStart (Clip)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {E : Set ℝ} [CompactSpace E] {G : Grid} {K B c Δ R D C : ℝ} {m i : ℕ}
  {P : Moving} {O : Observation E m H} {X : P.Paths G K E m}

def point (s : P.Time) : Clip P {s.val} where
  time := ContinuousMap.const _ s
  inside _ := rfl
  fixed t ht := Subtype.ext (show s.val = t.val from (show t.val = s.val from ht).symm)

def mass (s : P.Time) (u : P.Paths G K E m) :=
  P.allowance s * P.sliceMass {s.val} u

theorem nonneg (s : P.Time) (u : P.Paths G K E m) : 0 ≤ mass s u :=
  mul_nonneg (P.allowance_pos _).le (LateStart.slice_nonneg _ _)

theorem slice_add (s : P.Time) (u v : P.Paths G K E m) :
    P.sliceMass {s.val} (u+v) ≤ P.sliceMass {s.val} u + P.sliceMass {s.val} v := by
  simp only [← (point s).exact_norm, Clip.apply, map_add]
  exact norm_add_le _ _

theorem add (s : P.Time) (u v : P.Paths G K E m) :
    mass s (u+v) ≤ mass s u + mass s v := by
  unfold mass
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (slice_add s u v) (P.allowance_pos _).le

theorem slice_point (s : P.Time) (K k : ℝ) (u : C(P.Time,VerticalJet.Jet E m)) :
    P.slice {s.val} K k u ≤ P.work K k u s := by
  refine P.slice_le (P.work_nonneg ..) fun t ht => ?_
  rw [show t = s from Subtype.ext ht]

theorem le_frozen (s : P.Time) (u : P.Paths G K E m) :
    P.sliceMass {s.val} u ≤ ‖freeze s u‖ := by
  refine hasSum_le ?_ (P.slice_summable _ u).hasSum (hasSum_weight (freeze s u))
  intro j
  refine (slice_point s K (G.freq j) (coeff u j)).trans ?_
  simp only [freeze,Capped.Finite.coefficient]
  have h := (atFreq (fixed P.W s) (ENNReal.ofReal K) (G.freq j)).le_envelope
    (G.freq j) (ContinuousMap.const _ (coeff u j s)) base
  rw [factor_eq] at h
  exact h

theorem graph (s : P.Time) (hx : (P.Z O).mass X ≤ D) :
    mass s X ≤ P.w m s * D :=
  (mul_le_mul_of_nonneg_left (le_frozen s X) (P.allowance_pos _).le).trans
    (freeze_weight s hx)

theorem source_mode (O : Observation E m H) (s : P.Time) (hs : s.val ∈ P.J)
    (K k : ℝ) (u : C(P.Time,VerticalJet.Jet E m)) :
    P.allowance s * P.slice {s.val} K k u ≤
      P.w m s * (P.r₀ * P.L^37) * P.Ymode O K k u := by
  have he := mul_nonneg (WeightedStep.rate_nonneg P.Lpos k) (P.A0_nonneg O K k u)
  have hi := mul_nonneg P.Dpos.le (P.early_nonneg K k u)
  have hj : (∑ j ∈ Finset.range (m+1), P.Aj K k u j) ≤ P.L^37 * P.Ymode O K k u := by
    rw [mul_comm,← div_le_iff₀ (pow_pos P.Lpos 37),← inv_mul_eq_div,← one_div]
    exact (le_add_of_nonneg_left he).trans (le_add_of_nonneg_right hi)
  refine (mul_le_mul_of_nonneg_left (slice_point s K k u) (P.allowance_pos _).le).trans ?_
  rw [← mul_assoc (P.w m s),mul_assoc (P.w m s * _),P.work_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (mul_nonneg (P.w_pos _ _).le P.rpos.le))
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj'
  rw [mul_div_cancel₀ _ (P.allowance_pos _).ne']
  have ha := (P.Aj_le_iff K k u j (P.Aj_nonneg K k u j)).mp le_rfl s hs
  have hw : P.w j s ≤ P.w m s := by
    have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
    unfold Moving.w jetWeight
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.jet (Nat.succ_le_succ h))
      P.re_pos.le) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.ηinv (Nat.succ_le_succ h))
        (activeAmplitude_nonneg P.rpos.le _ _ _))
  exact ha.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hw P.rpos.le).trans_eq (mul_comm _ _)) (P.Aj_nonneg ..))

theorem source (O : Observation E m H) (s : P.Time) (hs : s.val ∈ P.J)
    (u : P.Paths G K E m) :
    mass s u ≤ P.w m s * (P.r₀ * P.L^37) * P.Y O u :=
  hasSum_le (fun j => source_mode O s hs K (G.freq j) (coeff u j))
    ((P.slice_summable _ u).hasSum.mul_left (P.allowance s))
    ((P.Y_summable O u).hasSum.mul_left _)

theorem cutoff (s : P.Time) (hK : 0 ≤ K) (hb : CutBound G Δ i m K P.base B c)
    (u : P.Paths G K E m) :
    mass s (window hK Δ i u) ≤ B * Real.log ((i:ℝ)+2) * mass s u := by
  unfold mass
  rw [mul_left_comm (B * _)]
  apply mul_le_mul_of_nonneg_left _ (P.allowance_pos _).le
  let d := point s
  rw [← d.exact_norm,← d.exact_norm,LateIteration.window,d.mask_commute hK hb.summable]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (((d.admissible hK).mask_norm E hb.summable).trans hb.total)
      (norm_nonneg _))

theorem projection (s : P.Time) (J : Set ℤ) (u : P.Paths G K E m) :
    P.sliceMass {s.val} ((project G (ENNReal.ofReal K) P.W J).map E m u) ≤
      P.sliceMass {s.val} u := by
  rw [← one_mul (P.sliceMass {s.val} u)]
  refine P.sliceMass_transfer _ zero_le_one _ _ fun j t _ => ?_
  rw [project_coeff,one_mul]
  by_cases h : j ∈ J
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h]
  have hz := A_smul (0:ℂ) 1 (G.freq j) (coeff u j t)
  rw [zero_smul,norm_zero,zero_mul] at hz
  exact hz.le.trans (A_nonneg zero_le_one ..)

theorem action (s : P.Time) (F : Moving.Diagonal P E m)
    (hD : 0 ≤ D) (hF : ∀ k (v : C(P.Time,VerticalJet.Jet E m)),
      A 1 k (F.atMode k v s) ≤ D * A 1 k (v s))
    (u : P.Paths G K E m) :
    P.sliceMass {s.val} (F.act G K u) ≤ D * P.sliceMass {s.val} u := by
  refine P.sliceMass_transfer _ hD _ _ fun j t ht => ?_
  rw [F.coefficient,show t = s from Subtype.ext ht]
  exact hF _ _

variable {hK : 0 ≤ K}

theorem velocity (s : P.Time) (S : Scheme P G E m hK Δ)
    (hR : S.scale.lam s ≤ R) (hD : 0 ≤ D)
    (hF : ∀ k (v : C(P.Time,VerticalJet.Jet E m)),
      A 1 k (S.full.atMode k v s) ≤ D * A 1 k (v s))
    (u : P.Paths G K E m) :
    mass s (S.rhs u) ≤ R * (D * mass s (S.X u) + mass s u) := by
  let d := point s
  have hr := (S.scale.pos s).le.trans hR
  have ht : ∀ t : P.Time, t.val ∈ ({s.val} : Set ℝ) → ‖S.scale.scalar t‖ ≤ R := by
    intro t ht
    rw [show t = s from Subtype.ext ht]
    change ‖(S.scale.lam s:ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_of_nonneg (S.scale.pos _).le]
    exact hR
  unfold mass
  refine (mul_le_mul_of_nonneg_left (d.slice_clock _ hr ht _) (P.allowance_pos _).le).trans ?_
  rw [mul_left_comm (P.allowance s),mul_left_comm D (P.allowance s),← mul_add]
  apply mul_le_mul_of_nonneg_left _ hr
  apply mul_le_mul_of_nonneg_left _ (P.allowance_pos _).le
  exact (slice_add s _ _).trans (add_le_add (action s _ hD hF _) (projection s _ _))

theorem velocity_bound (O : Observation E m H) (s : P.Time) (hs : s.val ∈ P.J)
    (S : Scheme P G E m hK Δ) (hR : S.scale.lam s ≤ R) (hD : 0 ≤ D)
    (hF : ∀ k (v : C(P.Time,VerticalJet.Jet E m)),
      A 1 k (S.full.atMode k v s) ≤ D * A 1 k (v s))
    (u : P.Paths G K E m)
    (hx : (P.Z O).mass (S.X u) ≤ C * P.Y O u) :
    mass s (S.rhs u) ≤ R * (D*C + P.r₀*P.L^37) * P.w m s * P.Y O u := by
  have hr := (S.scale.pos s).le.trans hR
  refine (velocity s S hR hD hF u).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (graph s hx) hD) (source O s hs u)) hr).trans_eq ?_
  ring

end GsqgSingular.LateProfile.Lattice.Instant
