/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetThreshold
public import GsqgSingular.PacketBudgetCutoff

@[expose] public section

/-!
# One transition with a frequency tail in a physical norm

The estimates on a single update and on the selected linear solve
are hypotheses. The discarded part is measured by an ordinary sum,
not a second application of the selected solve. Every step estimate
is needed only while the current correction stays in its ball.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes FirstScale Set

def omitted (b : ℕ) (K k x : ℝ) :=
  if K < |k| then (1+|k|)^b * x else 0

theorem omitted_bound {ι : Type*} {b : ℕ} {K ρ σ : ℝ} {k a : ι → ℝ}
    (hK : 0 ≤ K) (hσ : ρ/2 ≤ σ) (ha : ∀ n, 0 ≤ a n)
    (hs : Summable (fun n => multiplier b K σ (k n) * a n)) :
    Summable (fun n => omitted b K (k n) (a n)) ∧
    ∑' n, omitted b K (k n) (a n) ≤
      exp (-ρ*K/2) * ∑' n, multiplier b K σ (k n) * a n := by
  have h₀ (n : ι) : 0 ≤ omitted b K (k n) (a n) := by
    unfold omitted
    split
    · exact mul_nonneg (by positivity) (ha n)
    · exact le_rfl
  have hm (n : ι) : omitted b K (k n) (a n) ≤
      exp (-ρ*K/2) * (multiplier b K σ (k n) * a n) := by
    have hn := ha n
    rw [omitted,multiplier]
    split
    · rename_i h
      rw [min_eq_right h.le]
      have h₁ : 1 ≤ exp (-ρ*K/2)*exp (σ*K) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_right hσ hK])
      linarith only [mul_le_mul_of_nonneg_right h₁
        (show 0 ≤ (1+|k n|)^b * a n by positivity)]
    · positivity
  have ht := hs.mul_left (exp (-ρ*K/2))
  have hw := Summable.of_nonneg_of_le h₀ hm ht
  exact ⟨hw,by simpa only [tsum_mul_left] using hw.tsum_le_tsum hm ht⟩

def sourceSet (α c d G A l lam : ℝ) :=
  (fun s : ℝ => cost α c d G A l (start l * exp (growth lam (nextScale l)*s))) ''
    Icc (-duration c lam (nextScale l)) 0

theorem sourceSup {α lo c d C ρ G γ A P l lam : ℝ}
    (h : MovingTest α lo c d C ρ G γ A P l) (hc : 0 < c)
    (hlo : 0 < lo) (hlam : lo ≤ lam) :
    (sourceSet α c d G A l lam).Nonempty ∧
      BddAbove (sourceSet α c d G A l lam) ∧
      sSup (sourceSet α c d G A l lam) ≤ nextScale l ^ (-2*ballPower α 14) := by
  obtain ⟨hL,_,_,_,_,_,_,_,_,_,ht⟩ := h
  have hp := zero_lt_one.trans_le hL
  have hv := hlo.trans_le hlam
  have hx : 0 < duration c lam (nextScale l) := by unfold duration growth; positivity
  have hn : (sourceSet α c d G A l lam).Nonempty :=
    ⟨_,0,⟨neg_nonpos.mpr hx.le,le_rfl⟩,rfl⟩
  have hb : ∀ x ∈ sourceSet α c d G A l lam, x ≤ nextScale l ^ (-2*ballPower α 14) := by
    rintro _ ⟨s,hs,rfl⟩
    exact ((ht lam hlam).2 s hs).1
  exact ⟨hn,⟨_,hb⟩,csSup_le hn hb⟩

/-- Scalar transition on a specified strip. The defect bound uses a
single arbitrary space of physical residuals E. The sources may be
indexed by any type ι, in particular the actual lattice ℤ. -/
theorem one_transition {E ι : Type*} [NormedAddCommGroup E]
    {α lo c d C ρ G γ A P l lam : ℝ} {b : ℕ}
    (h : MovingTest α lo c d C ρ G γ A P l)
    (hc : 0 < c) (hlo : 0 < lo) (hlam : lo ≤ lam) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (f z : ℕ → ℝ) (R F D : ℕ → E) (a : ℕ → ι → ℝ) (k : ι → ℝ) (σ : ℕ → ℝ) :
    let N := rounds (mass C l)
    let L := nextScale l
    let B := ballPower α 14
    let S := q l ^ A
    let K := cap C l
    z 0 ≤ 0 → (∀ i ≤ N, 0 ≤ f i) →
    f 0 ≤ sSup (sourceSet α c d G A l lam) →
    (∀ i < N, z i ≤ L^(-B) → z (i+1) ≤ z i + updateCost C G l * f i) →
    (∀ i < N, z i ≤ L^(-B) → z (i+1) ≤ L^(-B) →
      f (i+1) ≤ fraction α C G A l * f i) →
    R 0 = F 0 →
    (∀ i < N, z i ≤ L^(-B) → z (i+1) ≤ L^(-B) →
      R (i+1) - R i = F (i+1) - F i + D i) →
    (z N ≤ L^(-B) → ‖F N‖ ≤ S * f N) →
    (∀ i < N, z i ≤ L^(-B) → ρ/2 ≤ σ i ∧ (∀ n, 0 ≤ a i n) ∧
      Summable (fun n => multiplier b K (σ i) (k n) * a i n) ∧
      (∑' n, multiplier b K (σ i) (k n) * a i n) ≤ f i ∧
      ‖D i‖ ≤ S * ∑' n, omitted b K (k n) (a i n)) →
    (∀ i ≤ N, z i ≤ L^(-B) ∧ f i ≤ (1/2:ℝ)^i * L^(-2*B)) ∧
    (∑ i ∈ Finset.range N, f i) ≤ 2 * L^(-2*B) ∧
    ‖R N‖ ≤ exp (-60000 * mass C l) ∧ q l ^ P * ‖R N‖ ≤ exp (-50000 * mass C l) := by
  intro N L B S K hz hf h₀ hinc hdec hR hstep hF hD
  have hini := h₀.trans (sourceSup h hc hlo hlam).2.2
  obtain ⟨hL,hK,hS,hball,hfr,_,_,_,_,hfin,_⟩ := h
  have hp : 0 ≤ S := (Real.rpow_pos_of_pos (q_pos l) A).le
  have hd (i) (hi : i < N) (h : z i ≤ L^(-B)) (h' : z (i+1) ≤ L^(-B)) :
      f (i+1) ≤ f i / 2 := by
    refine (hdec i hi h h').trans ?_
    linarith only [mul_le_mul_of_nonneg_right hfr (hf i hi.le)]
  have hs := iteration (updateCost_nonneg hG C l) hball hz hf hini hinc hd
  have hstep' (i) (hi : i < N) :=
    hstep i hi (hs i hi.le).1 (hs _ hi).1
  have hD' (i) (hi : i < N) : ‖D i‖ ≤ S * exp (-ρ*K/2) * f i := by
    obtain ⟨hσ,ha,hw,hv,hx⟩ := hD i hi (hs i hi.le).1
    have hv' := (omitted_bound (K := K) (sq_nonneg _) hσ ha hw).2
    rw [mul_assoc]
    exact hx.trans (mul_le_mul_of_nonneg_left
      (hv'.trans (mul_le_mul_of_nonneg_left hv (exp_pos _).le)) hp)
  obtain ⟨hz',hf',ht,_⟩ := hs N le_rfl
  have hsum : (∑ i ∈ Finset.range N, f i) ≤ 2 * L^(-2*B) :=
    by linarith only [ht,hf N le_rfl]
  have hsmall := Real.rpow_le_one_of_one_le_of_nonpos hL
    (show -2*B ≤ 0 by have : 1000 ≤ B := ballPower_ge α 14; linarith)
  have he := physical_residual hR hstep' (hF hz') hD'
  have hend := terminal_error (mass_ge hC l) hK hp hS (hf'.trans
    (mul_le_of_le_one_right (by positivity) hsmall))
    (hsum.trans (by linarith only [hsmall])) he
  exact ⟨fun i hi => ⟨(hs i hi).1,(hs i hi).2.1⟩,hsum,hend,
    (mul_le_mul_of_nonneg_left hend (Real.rpow_pos_of_pos (q_pos l) P).le).trans hfin⟩
end GsqgSingular.PacketBudget
