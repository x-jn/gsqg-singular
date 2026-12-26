/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.PropagatorMass

@[expose] public section

/-!
# Counting measure in the weighted linear step

All sums use integer labels. The real frequency indexed by i is ξ i.
Only selected labels require solution estimates. The source controls
are kept at every label, including zero. The final constant is
independent of ξ, the selection and the radius divisor P.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Propagator Horizontal.VerticalJet Filter
open scoped Topology

variable {M : ℕ} {L P C D S U u : ℝ}
    {ρ v : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    {E : Set ℝ} [CompactSpace E]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Jet E M →L[ℝ] H}
    {ξ g b : ℤ → ℝ} {A : ℤ → ℕ → ℝ} {F : ℤ → C(Icc u 0,Jet E M)}

/-- The source summand in ev:linn with the optional divisor of ev:thin. -/
def price (M : ℕ) (L P D k g b : ℝ) (A : ℕ → ℝ) :=
  energyRate L k * g + (P / L^37) * (∑ j ∈ Finset.range (M+1), A j) + D*b

/-- Multiplicative constant outside the lattice sum. -/
def cost (M : ℕ) (C U : ℝ) :=
  max (3*C) (max (2*C*U) (3 + 2*((M:ℝ)+1)))

theorem cost_nonneg (M : ℕ) (C U : ℝ) : 0 ≤ cost M C U :=
  le_trans (by positivity : 0 ≤ 3 + 2*((M:ℝ)+1)) ((le_max_right _ _).trans (le_max_right _ _))

theorem rate_nonneg (hL : 0 < L) (k : ℝ) : 0 ≤ energyRate L k := by
  unfold energyRate
  split <;> positivity

theorem price_nonneg {k a i : ℝ} {N : ℕ → ℝ}
    (hL : 0 < L) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hi : 0 ≤ i) (hn : ∀ j ≤ M, 0 ≤ N j) :
    0 ≤ price M L P D k a i N := by
  have hs := Finset.sum_nonneg (s := Finset.range (M+1)) (f := N)
    (fun j hj => hn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  exact add_nonneg (add_nonneg (mul_nonneg (rate_nonneg hL k) ha)
    (mul_nonneg (by positivity) hs)) (mul_nonneg hD hi)

theorem allowance_le {k a i : ℝ} {N : ℕ → ℝ}
    (hL : 0 < L) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hi : 0 ≤ i) (hn : ∀ j ≤ M, 0 ≤ N j) :
    linearAllowance M L P C D U k a i N ≤ cost M C U * price M L P D k a i N := by
  have hs := Finset.sum_nonneg (s := Finset.range (M+1)) (f := N)
    (fun j hj => hn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hc : 3*C ≤ cost M C U := le_max_left _ _
  have hj : 2*C*U ≤ cost M C U := (le_max_left _ _).trans (le_max_right _ _)
  have he : 3 + 2*((M:ℝ)+1) ≤ cost M C U := (le_max_right _ _).trans (le_max_right _ _)
  unfold linearAllowance price
  rw [mul_add (cost M C U), mul_add (cost M C U)]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [mul_assoc (3*C)]
    exact mul_le_mul_of_nonneg_right hc (mul_nonneg (rate_nonneg hL k) ha)
  · rw [mul_div_assoc, mul_assoc (2*C*U)]
    exact mul_le_mul_of_nonneg_right hj (mul_nonneg (by positivity) hs)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right he (mul_nonneg hD hi)

theorem price_summable
    (hg : Summable (fun i => energyRate L (ξ i) * g i))
    (hb : Summable b) (hA : ∀ j ≤ M, Summable (fun i => A i j)) :
    Summable (fun i => price M L P D (ξ i) (g i) (b i) (A i)) := by
  have hs : Summable (fun i => ∑ j ∈ Finset.range (M+1), A i j) :=
    summable_sum (f := fun j i => A i j) (fun j hj => hA j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  exact (hg.add (hs.mul_left (P/L^37))).add (hb.mul_left D)

theorem integrand_zero (hu : u ≤ 0) (ι : Jet E M →L[ℝ] H)
    (L k : ℝ) (ρ v : ℝ → ℝ) (w : ℕ → ℝ → ℝ) :
    graphIntegrand (u := u) ι L ρ v w k 0 = 0 := by
  have : Nonempty (Icc u (0:ℝ)) := ⟨⟨u,left_mem_Icc.mpr hu⟩⟩
  simp [graphIntegrand, graphEnergy, graphJets, pathSup, Set.range_const]

/-- The lattice version of ev:linear and ev:thin. The support of the
source need not be contained in the selection. In particular the output
has an absolutely convergent lattice norm even for the entire first grid. -/
theorem lattice_step
    {s : Set ℤ} (hu : u ≤ 0)
    (hL : 2 ≤ L) (hM : (M:ℝ)+1 ≤ L) (hp : P ∈ Icc 1 (L^20))
    (hS : S ≤ U * L^41) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hn : ∀ i, 0 ≤ g i ∧ 0 ≤ b i ∧ ∀ j ≤ M, 0 ≤ A i j)
    (hin : Summable (fun i => price M L P D (ξ i) (g i) (b i) (A i)))
    (hz : ∀ i ∉ s, F i = 0)
    (h : ∀ i ∈ s, LinearEstimates M L P S C D (ξ i) (g i) (b i)
      (graphEnergy ι ρ v (ξ i) (F i)) (A i) (graphJets ρ w (ξ i) (F i))) :
    Summable (fun i => graphIntegrand ι L ρ v w (ξ i) (F i)) ∧
    (∑' i, graphIntegrand ι L ρ v w (ξ i) (F i)) ≤
      cost M C U * ∑' i, price M L P D (ξ i) (g i) (b i) (A i) := by
  have hL₀ : 0 < L := by linarith
  have hP := zero_le_one.trans hp.1
  have hh (i : ℤ) : 0 ≤ graphIntegrand ι L ρ v w (ξ i) (F i) ∧
      graphIntegrand ι L ρ v w (ξ i) (F i) ≤
        cost M C U * price M L P D (ξ i) (g i) (b i) (A i) := by
    obtain ⟨ha,hi,hj⟩ := hn i
    by_cases hs : i ∈ s
    · obtain ⟨h₀,h₁⟩ := (h i hs).bound hL hM hP hp.2 hS hC hD
      exact ⟨h₀,h₁.trans (allowance_le hL₀ hP hD ha hi hj)⟩
    rw [hz i hs, integrand_zero hu]
    exact ⟨le_rfl,mul_nonneg (cost_nonneg _ _ _) (price_nonneg hL₀ hP hD ha hi hj)⟩
  have hs := hin.mul_left (cost M C U)
  have ho := Summable.of_nonneg_of_le (fun i => (hh i).1) (fun i => (hh i).2) hs
  exact ⟨ho,(ho.tsum_le_tsum (fun i => (hh i).2) hs).trans_eq (by rw [tsum_mul_left])⟩

/-- Initial trace at every spatial order. The coefficient estimate is used
only on the bounded band. Its constant T includes the early time weight.
Neither summability of the traces nor a count of selected modes enters
the hypotheses. -/
theorem trace_sum {a : ℕ} {T : ℝ} {t : ℤ → ℝ}
    (hL : 1 ≤ L) (hT : 0 ≤ T)
    (hs : Summable (fun i => graphIntegrand ι L ρ v w (ξ i) (F i)))
    (hn : ∀ i, 0 ≤ graphEnergy ι ρ v (ξ i) (F i) ∧
      ∀ j ≤ M, 0 ≤ graphJets ρ w (ξ i) (F i) j)
    (ht : ∀ i, 0 ≤ t i)
    (hz : ∀ i, 7/2 < |ξ i| → t i = 0)
    (hb : ∀ i, |ξ i| ≤ 7/2 → t i ≤ T * graphEnergy ι ρ v (ξ i) (F i)) :
    Summable (fun i => (1+|ξ i|)^a * t i) ∧
    (∑' i, (1+|ξ i|)^a * t i) ≤
      ((9/2)^a * T * L^5) * ∑' i, graphIntegrand ι L ρ v w (ξ i) (F i) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hb' (i : ℤ) : (1+|ξ i|)^a * t i ≤
      ((9/2)^a * T * L^5) * graphIntegrand ι L ρ v w (ξ i) (F i) := by
    obtain ⟨hV,hJ⟩ := hn i
    have he : graphEnergy ι ρ v (ξ i) (F i) ≤ L^5 * graphIntegrand ι L ρ v w (ξ i) (F i) := by
      rw [← div_le_iff₀' (by positivity : 0 < L^5),← inv_mul_eq_div, ← one_div]
      exact (mul_le_mul_of_nonneg_right (discount_bounds hL (ξ i)).1 hV).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j hj =>
          hJ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
    have hh : (1+|ξ i|)^a * t i ≤ (9/2)^a * (T * graphEnergy ι ρ v (ξ i) (F i)) := by
      rcases le_or_gt |ξ i| (7/2) with h | h
      · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (hb i h)
          (ht i) (by positivity)
      rw [hz i h,mul_zero]
      exact mul_nonneg (by positivity) (mul_nonneg hT hV)
    exact hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hT)
      (by positivity : 0 ≤ (9/2:ℝ)^a)).trans_eq (by ring))
  have hsum := hs.mul_left ((9/2)^a * T * L^5)
  have hout := Summable.of_nonneg_of_le (fun i => mul_nonneg (by positivity) (ht i)) hb' hsum
  exact ⟨hout,(hout.tsum_le_tsum hb' hsum).trans_eq (by rw [tsum_mul_left])⟩

/-- The time weights may have the jump at the join. Continuity is in
the coefficient path, without any continuity assumption on these weights. -/
theorem continuous_integrand (ι : Jet E M →L[ℝ] H) (L k : ℝ)
    (hu : u ≤ 0) (hρ : ContinuousOn ρ (Icc u 0))
    (hv : MonotoneOn v (Icc u 0)) (hv₀ : 0 < v u)
    (hw : ∀ j ≤ M, MonotoneOn (w j) (Icc u 0)) (hw₀ : ∀ j ≤ M, 0 < w j u) :
    Continuous (graphIntegrand (u := u) ι L ρ v w k) := by
  have hp : Continuous (fun z : C(Icc u 0,Jet E M) => (k,z)) :=
    continuous_const.prodMk continuous_id
  have he : Continuous (graphEnergy (u := u) ι ρ v k) :=
    (continuous_pathSup (g := vFactor M) hu hv hv₀ hρ
      (by unfold vFactor; fun_prop) ι.continuous.norm).comp hp
  refine (continuous_const.mul he).add (continuous_finsetSum _ fun j hj => ?_)
  have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (continuous_pathSup (g := fun z => horizontal M z j) hu (hw j hi) (hw₀ j hi) hρ
    (by unfold horizontal; fun_prop) (component E M j).continuous.norm).comp hp

variable {T : Type*} {l : Filter T} {s : Set ℤ}

/-- All selected labels lie in a single finite set for the moving strip.
Convergence of coefficient paths therefore gives convergence of the
summed norm, even with path-dependent initial times already extended. -/
theorem moving_continuity (ι : Jet E M →L[ℝ] H) (L : ℝ) (ξ : ℤ → ℝ)
    (hu : u ≤ 0) (hρ : ContinuousOn ρ (Icc u 0))
    (hv : MonotoneOn v (Icc u 0)) (hv₀ : 0 < v u)
    (hw : ∀ j ≤ M, MonotoneOn (w j) (Icc u 0)) (hw₀ : ∀ j ≤ M, 0 < w j u)
    {X : T → ℤ → C(Icc u 0,Jet E M)} (hs : s.Finite)
    (hz : ∀ n i, i ∉ s → X n i = 0)
    (hx : ∀ i ∈ s, Tendsto (fun n => X n i) l (𝓝 0)) :
    (∀ n, Summable (fun i => graphIntegrand ι L ρ v w (ξ i) (X n i))) ∧
    Tendsto (fun n => ∑' i, graphIntegrand ι L ρ v w (ξ i) (X n i)) l (𝓝 0) := by
  have hz' (n : T) (i : ℤ) (hi : i ∉ hs.toFinset) :
      graphIntegrand ι L ρ v w (ξ i) (X n i) = 0 := by
    rw [hz n i (by simpa using hi),integrand_zero hu]
  refine ⟨fun n => summable_of_ne_finset_zero (hz' n),?_⟩
  simp_rw [tsum_eq_sum (hz' _)]
  have hi (i : ℤ) (hi : i ∈ hs.toFinset) :
      Tendsto (fun n => graphIntegrand ι L ρ v w (ξ i) (X n i)) l (𝓝 0) := by
    have h := ((continuous_integrand ι L (ξ i) hu hρ hv hv₀ hw hw₀).tendsto 0).comp
      (hx i (by simpa using hi))
    rw [integrand_zero hu] at h
    exact h
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum hs.toFinset hi

/-- The same finite-support passage at the initial time works at every
vertical order and with any fixed horizontal moment. -/
theorem moving_trace_continuity (ξ : ℤ → ℝ) (a : ℕ)
    {V : Type*} [NormedAddCommGroup V] {X : T → ℤ → V} (hs : s.Finite)
    (hz : ∀ n i, i ∉ s → X n i = 0)
    (hx : ∀ i ∈ s, Tendsto (fun n => X n i) l (𝓝 0)) :
    (∀ n, Summable (fun i => (1 + |ξ i|)^a * ‖X n i‖)) ∧
    Tendsto (fun n => ∑' i, (1 + |ξ i|)^a * ‖X n i‖) l (𝓝 0) := by
  have hz' (n : T) (i : ℤ) (hi : i ∉ hs.toFinset) :
      (1 + |ξ i|)^a * ‖X n i‖ = 0 := by
    rw [hz n i (by simpa using hi),norm_zero,mul_zero]
  refine ⟨fun n => summable_of_ne_finset_zero (hz' n),?_⟩
  simp_rw [tsum_eq_sum (hz' _)]
  have hi (i : ℤ) (hi : i ∈ hs.toFinset) :
      Tendsto (fun n => (1 + |ξ i|)^a * ‖X n i‖) l (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using
      (hx i (by simpa using hi)).norm.const_mul ((1 + |ξ i|)^a)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum hs.toFinset hi

end GsqgSingular.WeightedStep
