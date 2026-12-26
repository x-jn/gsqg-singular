/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepFirstMass

@[expose] public section

/-!
# Continuity on the untruncated first lattice

The full source sum, with its frequency discount, controls the
difference of the outputs. The lifts at the left endpoint are unique
in each vertical order. Taking differences of lifts therefore gives
the lift for the difference of the solutions.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Band (density Scales)
open scoped Topology

variable {α ε R L P C f : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    {I : Type*} {l : Filter I}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε) (ξ : ℤ → ℝ)
    {N : ℤ → Course ε M (-(L^40))} {N' : I → ℤ → Course ε M (-(L^40))}
    {F : ℝ → Course ε M (-(L^40)) → Course ε M (-(L^40))}

theorem first_mass_nonneg (hL : 1 ≤ L) (k : ℝ) {N X : Course ε M (-(L^40))}
    (he : FirstEstimates w σ L P f C k N X) :
    0 ≤ firstMass w σ L P f k X := by
  have hL₀ := zero_lt_one.trans_le hL
  have hv : 0 ≤ energyDiscount L k := (by positivity : 0 ≤ 1/L^5).trans (discount_bounds hL k).1
  exact add_nonneg (mul_nonneg hv he.output.1)
    (Finset.sum_nonneg fun j hj => he.output.2 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

theorem first_mass_limit (hL : 2 ≤ L) (hM : (M:ℝ)+1 ≤ L) (hp : P ∈ Icc 1 (L^20)) (hC : 0 ≤ C)
    (he : ∀ k N, FirstEstimates w σ L P f C k N (F k N))
    (hsub : ∀ k N N', F k (N-N') = F k N - F k N')
    (hin : ∀ i, Summable (fun j => firstPrice w σ L P f (ξ j) (N' i j - N j)))
    (ht : Tendsto (fun i => ∑' j, firstPrice w σ L P f (ξ j) (N' i j - N j)) l (𝓝 0)) :
    let X := fun j => F (ξ j) (N j)
    let X' := fun i j => F (ξ j) (N' i j)
    (∀ i, Summable (fun j => firstMass w σ L P f (ξ j) (X' i j - X j))) ∧
      Tendsto (fun i => ∑' j, firstMass w σ L P f (ξ j) (X' i j - X j)) l (𝓝 0) := by
  intro X X'
  have hc (i : I) (j : ℤ) :
      FirstEstimates w σ L P f C (ξ j) (N' i j - N j) (X' i j - X j) := by
    dsimp only [X,X']
    rw [← hsub]
    exact he _ _
  have hb (i : I) := first_sum w σ hL hM hp hC (hc i) (hin i)
  have hlim := ht.const_mul (cost M C 1)
  rw [mul_zero] at hlim
  exact ⟨fun i => (hb i).1,squeeze_zero
    (fun i => tsum_nonneg fun j => first_mass_nonneg w σ (one_le_two.trans hL) _ (hc i j))
    (fun i => (hb i).2) hlim⟩

variable [IsProbabilityMeasure (density φ)]

theorem ev_cont_first (hL : 2 ≤ L) (hM : (M:ℝ)+1 ≤ L) (hp : P ∈ Icc 1 (L^20))
    (hC : 0 ≤ C) (hf : 0 < f)
    (he : ∀ k N, FirstEstimates w σ L P f C k N (F k N))
    (hsub : ∀ k N N', F k (N-N') = F k N - F k N')
    (hz : ∀ k N, 7/2 < |k| → extend (F k N) (-(L^40)) = 0)
    (htr : ∀ n k N, SmoothTrace w (firstTraceCost w σ n) n (extend (F k N) (-(L^40))))
    (hin : ∀ i, Summable (fun j => firstPrice w σ L P f (ξ j) (N' i j - N j)))
    (ht : Tendsto (fun i => ∑' j, firstPrice w σ L P f (ξ j) (N' i j - N j)) l (𝓝 0)) :
    let X := fun j => F (ξ j) (N j)
    let X' := fun i j => F (ξ j) (N' i j)
    (∀ i, Summable (fun j => firstMass w σ L P f (ξ j) (X' i j - X j))) ∧
      Tendsto (fun i => ∑' j, firstMass w σ L P f (ξ j) (X' i j - X j)) l (𝓝 0) ∧
      ∀ m : ℕ, ∃ (x : ℤ → Jet (domain ε) m) (x' : I → ℤ → Jet (domain ε) m),
        (∀ j, w.embed m (x j) = w.embed M (extend (X j) (-(L^40)))) ∧
        (∀ i j, w.embed m (x' i j) = w.embed M (extend (X' i j) (-(L^40)))) ∧
        ∀ r : ℕ, (∀ i, Summable (fun j => (1+|ξ j|)^r * ‖x' i j - x j‖)) ∧
          Tendsto (fun i => ∑' j, (1+|ξ j|)^r * ‖x' i j - x j‖) l (𝓝 0) := by
  intro X X'
  obtain ⟨hs,hl⟩ := first_mass_limit w σ ξ hL hM hp hC he hsub hin ht
  refine ⟨hs,hl,fun m => ?_⟩
  have hx : ∀ j, SmoothTrace w (firstTraceCost w σ m) m (extend (X j) (-(L^40))) :=
    fun j => htr _ _ _
  have hx' : ∀ i j, SmoothTrace w (firstTraceCost w σ m) m (extend (X' i j) (-(L^40))) :=
    fun i j => htr _ _ _
  unfold SmoothTrace at hx hx'
  choose x hx _ using hx
  choose x' hx' _ using hx'
  refine ⟨x,x',hx,hx',fun r => ?_⟩
  have hc (i : I) (j : ℤ) :
      FirstEstimates w σ L P f C (ξ j) (N' i j - N j) (X' i j - X j) := by
    dsimp only [X,X']
    rw [← hsub]
    exact he _ _
  have hz' (i : I) (j : ℤ) (hj : 7/2 < |ξ j|) : extend (X' i j - X j) (-(L^40)) = 0 := by
    dsimp only [X,X']
    rw [← hsub]
    exact hz _ _ hj
  have ht' (i : I) (j : ℤ) :
      SmoothTrace w (firstTraceCost w σ m) m (extend (X' i j - X j) (-(L^40))) := by
    dsimp only [X,X']
    rw [← hsub]
    exact htr _ _ _
  have hd (i : I) (j : ℤ) :
      w.embed m (x' i j - x j) = w.embed M (extend (X' i j - X j) (-(L^40))) := by
    rw [map_sub,hx',hx,extend_sub,Pi.sub_apply,map_sub]
  have hb (i : I) := first_trace_sum w σ (one_le_two.trans hL) hf (zero_lt_one.trans_le hp.1)
    (hc i) (hs i) (hz' i) m (ht' i) (x := fun j => x' i j - x j) (hd i) r
  have hlim := hl.const_mul ((9/2)^r * (firstTraceCost w σ m * (1/L^78)) * L^5)
  rw [mul_zero] at hlim
  exact ⟨fun i => (hb i).1,squeeze_zero (fun _ => tsum_nonneg fun _ => by positivity)
    (fun i => (hb i).2) hlim⟩

end GsqgSingular.WeightedStep

