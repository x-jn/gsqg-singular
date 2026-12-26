module

public import GsqgSingular.PropagatorJet

@[expose] public section

/-! # Induction on vertical derivatives on the early interval

The factor for each induction step depends only on the early
generator bound and the radius slope. In particular it is independent
of the exponents C₆ and C₇ used when gluing the two time windows.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : ℝ → E →L[ℝ] E} {F X : ℝ → E} {x : E}
    {a b u s t k m B C I : ℝ} {W : ℕ → ℝ} {J : ℕ → ℝ → ℝ}
    {ρ : ℝ → ℝ} {N : ℕ}

def jetNumerator (ρ : ℝ → ℝ) (k : ℝ) (W : ℕ → ℝ) (J : ℕ → ℝ → ℝ) (i : ℕ) (r : ℝ) :=
  Real.exp (ρ r * k) * W i * J i r

/-- Control every weighted jet on the whole early interval. The quantity
I bounds both the initial jets and the source plus energy terms. -/
theorem ev_earlyjet (D : ℕ → Y → E →L[ℝ] H)
    (hX : Solves A F a b u x X) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hk : 0 ≤ k) (hm : 0 < m) (hW : ∀ j ≤ N, 0 ≤ W j)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hI : 0 ≤ I)
    (hc : ContinuousOn ρ (Icc s t))
    (hρ : ∀ v ∈ Icc s t, ∀ r ∈ Icc s v, m * (v-r) ≤ ρ r - ρ v)
    (hj : ∀ j ≤ N, ContinuousOn (J j) (Icc s t))
    (hJ : ∀ j ≤ N, ∀ r ∈ Icc s t, IsGreatest (range (fun y => ‖D j y (X r)‖)) (J j r))
    (hi : ∀ j ≤ N, jetNumerator ρ k W J j s ≤ I)
    (hsmall : C * (1/m) ≤ 1/2)
    (h : ∀ j ≤ N, ∀ y, ∀ᵐ r ∂volume.restrict (Icc s t), ∃ z, ⟪D j y (X r),z⟫ = 0 ∧
      Real.exp (ρ r*k) * W j * ‖D j y (A r (X r) + F r) - z‖ ≤
        (C * jetNumerator ρ k W J j r +
          B * (I + ∑ i ∈ Finset.range j, jetNumerator ρ k W J i r)) * k) :
    ∀ j ≤ N, ∀ r ∈ Icc s t,
      jetNumerator ρ k W J j r ≤ (3 + 2 * B * (1/m))^(N+1) * I := by
  let g := jetNumerator ρ k W J
  have hbase : 1 ≤ 3 + 2 * B * (1/m) := by
    linarith only [show 0 ≤ 2 * B * (1/m) by positivity]
  have hsum (j : ℕ) : j ≤ N+1 → ∀ r ∈ Icc s t, I + ∑ i ∈ Finset.range j, g i r ≤
      (3 + 2 * B * (1/m))^j * I := by
    induction j with
    | zero => intro _ r _; simp
    | succ j ih =>
      intro hjn r hr
      have hj' := Nat.le_of_succ_le_succ hjn
      have hj'' := Nat.le_succ_of_le hj'
      let T := (3 + 2 * B * (1/m))^j * I
      have hT : I ≤ T := le_mul_of_one_le_left hI (one_le_pow₀ hbase)
      have hu : g j r ≤ 2 * (I + B * T * (1/m)) := by
        have hsub : Icc s r ⊆ Icc s t := Icc_subset_Icc_right hr.2
        have hw := jet_window (D j) hX hs ⟨hr.1,hr.2.trans ht.2⟩ hk hm (hW j hj')
          (mul_nonneg hB (hI.trans hT)) hC hI (w := fun _ => 1)
          (fun _ _ _ _ _ => le_rfl) zero_le_one (hc.mono hsub)
          (fun v hv => hρ v (hsub hv)) ((hj j hj').mono hsub)
          (fun v hv => hJ j hj' v (hsub hv))
          (by simpa only [jetNumerator,mul_one] using hi j hj') hsmall
        rw [← mul_one (2 * (I + B * T * (1/m)))]
        apply hw
        intro y
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae_restrict_of_subset hsub (h j hj' y)] with v hv hp
        obtain ⟨z,hz,hz'⟩ := hp
        refine ⟨z,hz,hz'.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hk)⟩
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (ih hj'' v (hsub hv)) hB
      rw [Finset.sum_range_succ,← add_assoc,pow_succ']
      calc
        _ ≤ T + 2 * (I + B * T * (1/m)) := add_le_add (ih hj'' r hr) hu
        _ ≤ (3 + 2 * B * (1/m)) * T := by linarith only [hT]
        _ = _ := by unfold T; ring
  intro j hjn r hr
  have hg (i : ℕ) (hi : i ∈ Finset.range (N+1)) : 0 ≤ g i r := by
    have hni := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    obtain ⟨y,hy⟩ := (hJ i hni r hr).1
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hW i hni))
      (hy ▸ norm_nonneg (D i y (X r)))
  have hle := Finset.single_le_sum hg (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
  exact (hle.trans (le_add_of_nonneg_left hI)).trans (hsum (N+1) le_rfl r hr)

/-- Conversion of the induction constant to one fixed power of Q. -/
theorem earlyjet_power {Q d c a : ℝ} (hQ : 1 ≤ Q) (hm : 0 < m)
    (hB : 0 ≤ B) (hI : 0 ≤ I) (hi : I ≤ Q^c * a)
    (h : 3 + 2 * B * (1/m) ≤ Q^d) (N : ℕ) :
    (3 + 2 * B * (1/m))^(N+1) * I ≤ Q^(d * ((N+1:ℕ):ℝ) + c) * a := by
  have hq := zero_lt_one.trans_le hQ
  rw [Real.rpow_add hq,Real.rpow_mul_natCast hq.le,mul_assoc _ (Q^c)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h _) hi hI (by positivity)

end GsqgSingular.Propagator
