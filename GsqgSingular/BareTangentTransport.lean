/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentProbe

@[expose] public section

/-!
# Propagation with no loss of test derivatives

The affine error vanishes to second order at the trajectory. Thus the
estimate at order k uses only estimates strictly below k. Strong induction
removes the need for any regularity in time of the test sets.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace GsqgSingular.BareTangent
open TorusFlow
open PV.Convolution (component)

variable {a b t A M ε : ℝ} {F : Path} {U : Velocity} {X : ℝ → Point}
variable {L : ℝ → Point →L[ℝ] Point}
variable {m k : ℕ} {S : ℝ → Set Point} {V : ℝ → Point → Set Point} {σ : ℝ → ℝ}

theorem probe_increment (hab : a ≤ b)
    (hf : Family (fun s : Icc a b => F s)) (hu : Family (fun s : Icc a b => U s))
    (hX : ContinuousOn X (Icc a b)) (hL : ContinuousOn L (Icc a b))
    (hx : ∀ s ∈ Ioo a b, HasDerivAt X (U s (X s)) s)
    (hl : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun t => L t y)
      (fderiv ℝ (U s) (X s) (L s y)) s)
    (hd : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun t => F t x) (-(fderiv ℝ (F s) x (U s x))) s)
    (v : Fin k → Point) (hM : ∀ s ∈ Icc a b,
      |iteratedFDeriv ℝ k (residue (U s) (F s) (X s)) (X s) (fun i => L s (v i))| ≤ M) :
    |iteratedFDeriv ℝ k (F b) (X b) (fun i => L b (v i)) -
      iteratedFDeriv ℝ k (F a) (X a) (fun i => L a (v i))| ≤ (b-a)*M := by
  let Q : Path := fun s => F s ∘ probe X L s
  have hQ : Family (fun s : Icc a b => Q s) := hf.comp (probe_family hX hL)
  have hs := source_family hf hu hX hL
  have ha' : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb' : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hinc := time_increment (Q := Q) hab hs (hQ.slice ⟨a,ha'⟩) (hQ.slice ⟨b,hb'⟩)
    (time_continuous hQ)
    (fun y s ht => probe_transport hf hu ht (hx _ ht) (hl _ ht) (hd _ ht) y) 0 v
  have he (s : ℝ) (ht : s ∈ Icc a b) :
      iteratedFDeriv ℝ k (Q s) 0 v =
      iteratedFDeriv ℝ k (F s) (X s) (fun i => L s (v i)) :=
    probe_jet (hf.slice ⟨s,ht⟩) _ _ _
  rw [← he _ hb', ← he _ ha', hinc, ← (time_integral hs 0).2 k v]
  refine time_estimate hab hs _ _ ?_
  intro s ht
  have he' : iteratedFDeriv ℝ k (source U F X L s) 0 v =
      iteratedFDeriv ℝ k (residue (U s) (F s) (X s)) (X s) (fun i => L s (v i)) :=
    probe_jet (residue_smooth (hu.slice ⟨s,ht⟩) (hf.slice ⟨s,ht⟩) (X s)) _ _ _
  rw [he']
  exact hM _ ht

theorem probe_small (hA : 1 ≤ A) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hat : a ≤ t) (htb : t ≤ b) (hk : k ≤ m)
    (hsmall : (b-a) * (4 * (m:ℝ)^2 * ε * (1+ε)^m) ≤ 1) :
    (t-a) * (2 * (k:ℝ)^2 * ε * (1+ε)^k * (2*M) * weight A k) ≤ M * weight A k := by
  have hw := weight_nonneg (zero_le_one.trans hA) k
  have h₁ : (t-a) * (4 * (k:ℝ)^2 * ε * (1+ε)^k) ≤ 1 := by
    refine le_trans ?_ hsmall
    have h₂ : (k:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr hk
    have h₃ := pow_le_pow_right₀ (show 1 ≤ 1+ε by linarith) hk
    exact mul_le_mul (sub_le_sub_right htb a)
      (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2) (by norm_num)) he)
        h₃ (by positivity) (by positivity)) (by positivity) (sub_nonneg.mpr (hat.trans htb))
  exact (show (t-a) * (2 * (k:ℝ)^2 * ε * (1+ε)^k * (2*M) * weight A k) =
      ((t-a) * (4 * (k:ℝ)^2 * ε * (1+ε)^k)) * (M * weight A k) by ring).trans_le
    (mul_le_of_le_one_left (mul_nonneg hM hw) h₁)

/-- An endpoint form of the propagation estimate. The last hypothesis
is the geometric inclusion for the linearized equation, stated along
characteristics so that the velocities need only be continuous in time. -/
theorem propagate (hA : 1 ≤ A) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hsmall : (b-a) * (4 * (m:ℝ)^2 * ε * (1+ε)^m) ≤ 1)
    (hf : Family (fun s : Icc a b => F s)) (hu : Family (fun s : Icc a b => U s))
    (hd : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun t => F t x) (-(fderiv ℝ (F s) x (U s x))) s)
    (hbase : Bound (S a) (V a) A m (F a) M)
    (hσ : ∀ s ∈ Icc a b, 0 < σ s)
    (hin : ∀ s ∈ Icc a b, ∀ z ∈ S s, ∀ u, PV.radius u ≤ σ s → u ∈ V s z)
    (hhigh : ∀ s ∈ Icc a b, ∀ z ∈ S s, ∀ i : Bool,
      Higher (V s z) z m (fun y => component i (U s y)) (σ s) ε)
    (hpath : ∀ t ∈ Icc a b, ∀ z ∈ S t, ∃ (X : ℝ → Point) (L : ℝ → Point →L[ℝ] Point),
      X t = z ∧ (∀ y, L t y = y) ∧ ContinuousOn X (Icc a t) ∧ ContinuousOn L (Icc a t) ∧
      (∀ s ∈ Ioo a t, HasDerivAt X (U s (X s)) s) ∧
      (∀ s ∈ Ioo a t, ∀ y, HasDerivAt (fun r => L r y) (fderiv ℝ (U s) (X s) (L s y)) s) ∧
      (∀ s ∈ Icc a t, X s ∈ S s ∧ ∀ y ∈ V t z, L s y ∈ V s (X s))) :
    ∀ t ∈ Icc a b, Bound (S t) (V t) A m (F t) (2*M) := by
  have result (k : ℕ) (hk : k ≤ m) :
      ∀ t ∈ Icc a b, ∀ z ∈ S t, ∀ v : Fin k → Point, (∀ i, v i ∈ V t z) →
        |iteratedFDeriv ℝ k (F t) z v| ≤ 2*M*weight A k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro t ht z hz v hv
      obtain ⟨X,L,hxt,hlt,hX,hL,hx,hl,hm⟩ := hpath t ht z hz
      have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      have hidx : Continuous (fun r : Icc a t => (⟨r.val,hsub r.property⟩ : Icc a b)) :=
        continuous_subtypeVal.subtype_mk _
      have hsrc (s : ℝ) (hs : s ∈ Icc a t) :
          |iteratedFDeriv ℝ k (residue (U s) (F s) (X s)) (X s) (fun i => L s (v i))| ≤
            2 * (k:ℝ)^2 * ε * (1+ε)^k * (2*M) * weight A k := by
        have hlow : Below (S s) (V s) A k (F s) (2*M) := by
          intro j hj r hr
          have hr' := hr.trans_lt hj
          exact ih r hr' (hr'.le.trans hk) s (hsub hs)
        have hs' := hsub hs
        obtain ⟨hz',hv'⟩ := hm s hs
        exact residue_jet hA (hσ s hs') (by positivity) he (hu.slice ⟨s,hs'⟩)
          (hf.slice ⟨s,hs'⟩) hlow hz' (hin s hs' _ hz') (hhigh s hs' _ hz')
          hk _ (fun i => hv' _ (hv i))
      have h₁ := probe_increment (F := F) (U := U) ht.1 (hf.reindex hidx) (hu.reindex hidx)
        hX hL hx hl (fun s hs => hd s ⟨hs.1,hs.2.trans_le ht.2⟩) v hsrc
      have h₂ := h₁.trans (probe_small hA hM he ht.1 ht.2 hk hsmall)
      have h₃ := hm a (left_mem_Icc.mpr ht.1)
      have h₄ := hbase k hk _ h₃.1 (fun i => L a (v i)) (fun i => h₃.2 _ (hv i))
      simp only [hxt, hlt] at h₂
      have h₅ := (abs_add_le _ _).trans (add_le_add h₂ h₄)
      rw [sub_add_cancel] at h₅
      exact h₅.trans_eq (by ring)
  exact fun t ht k hk => result k hk t ht

end GsqgSingular.BareTangent
