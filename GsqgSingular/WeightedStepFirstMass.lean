/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepFirst

@[expose] public section

/-!
# Untruncated linear estimates at the first strip

Here the radius divisor varies from one to the twentieth power of the
large parameter. The argument uses counting measure on all labels, and
never introduces a bound involving the number of points per period.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Band (density Scales)
open scoped Topology

variable {α ε R L P C f k : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

def firstPrice (L P f k : ℝ) (N : Course ε M (-(L^40))) : ℝ :=
  let ρ := firstRadius f P (L^40)
  let W := firstJetWeight (jetRatio α L) (1/L^78)
  price M L P 0 k (L^78 * graphEnergy (energyMap w σ M) ρ (fun _ => 1/L^78) k N) 0
    (fun j => L^78 * graphJets ρ W k N j)

def firstMass (L P f k : ℝ) (X : Course ε M (-(L^40))) : ℝ :=
  graphIntegrand (energyMap w σ M) L (firstRadius f P (L^40)) (fun _ => 1/L^78)
    (firstJetWeight (jetRatio α L) (1/L^78)) k X

theorem first_start (hL : 0 < L) (hf : 0 < f) (hp : 0 < P)
    (k : ℝ) (X : Course ε M (-(L^40))) :
    ‖w.embed M (extend X (-(L^40)))‖ ≤ 1/L^78 *
      graphEnergy (energyMap w σ M) (firstRadius f P (L^40)) (fun _ => 1/L^78) k X := by
  let ρ := firstRadius f P (L^40)
  let v := fun _ : ℝ => 1/L^78
  have ht := left_mem_Icc.mpr (first_time L)
  have hρ : ContinuousOn ρ (Icc (-(L^40)) 0) := (firstRadius_continuous _ _ _).continuousOn
  have hρ₀ : 0 ≤ ρ (-(L^40)) :=
    le_trans (by unfold baseRadius; positivity) (firstRadius_bounds hf hp (by positivity) ht).1
  have h := (energy_control (energyMap w σ M) (abs_nonneg k) ht hρ
    (v := v) (fun _ _ _ _ _ => le_rfl) (by unfold v; positivity) X).2
  have he : graphEnergy (energyMap w σ M) ρ v |k| X = graphEnergy (energyMap w σ M) ρ v k X := by
    simp only [graphEnergy,pathSup,abs_abs]
  rw [he,sqrt_energyMap,mul_comm _ (v (-(L^40)))] at h
  refine le_trans ?_ h
  exact le_mul_of_one_le_left (norm_nonneg _)
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hρ₀ (abs_nonneg k)))
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))

variable {ξ : ℤ → ℝ} {N X : ℤ → Course ε M (-(L^40))}

theorem first_sum (hL : 2 ≤ L) (hM : (M:ℝ)+1 ≤ L) (hp : P ∈ Icc 1 (L^20))
    (hC : 0 ≤ C) (he : ∀ j, FirstEstimates w σ L P f C (ξ j) (N j) (X j))
    (hin : Summable (fun j => firstPrice w σ L P f (ξ j) (N j))) :
    Summable (fun j => firstMass w σ L P f (ξ j) (X j)) ∧
      (∑' j, firstMass w σ L P f (ξ j) (X j)) ≤
        cost M C 1 * ∑' j, firstPrice w σ L P f (ξ j) (N j) := by
  let ρ := firstRadius f P (L^40)
  let v := fun _ : ℝ => 1/L^78
  let W := firstJetWeight (jetRatio α L) (1/L^78)
  have hS : L^40 ≤ 1*L^41 := by
    rw [one_mul]
    exact pow_le_pow_right₀ (one_le_two.trans hL) (by decide)
  exact lattice_step (s := Set.univ) (u := -(L^40)) (ξ := ξ) (F := X) (D := 0)
    (g := fun j => L^78*graphEnergy (energyMap w σ M) ρ v (ξ j) (N j))
    (b := fun _ => 0) (A := fun j i => L^78*graphJets ρ W (ξ j) (N j) i)
    (ι := energyMap w σ M) (ρ := ρ) (v := v) (w := W)
    (first_time L) hL hM hp hS hC le_rfl (fun j => (he j).source)
    hin (fun _ hj => (hj (Set.mem_univ _)).elim) (fun j _ => he j)

variable [IsProbabilityMeasure (density φ)]

theorem first_trace_sum (hL : 1 ≤ L) (hf : 0 < f) (hp : 0 < P)
    (he : ∀ j, FirstEstimates w σ L P f C (ξ j) (N j) (X j))
    (hs : Summable (fun j => firstMass w σ L P f (ξ j) (X j)))
    (hz : ∀ j, 7/2 < |ξ j| → extend (X j) (-(L^40)) = 0)
    (m : ℕ) (htr : ∀ j, SmoothTrace w (firstTraceCost w σ m) m (extend (X j) (-(L^40))))
    {x : ℤ → Jet (domain ε) m}
    (hx : ∀ j, w.embed m (x j) = w.embed M (extend (X j) (-(L^40)))) (r : ℕ) :
    Summable (fun j => (1+|ξ j|)^r * ‖x j‖) ∧
    (∑' j, (1+|ξ j|)^r * ‖x j‖) ≤ ((9/2)^r * (firstTraceCost w σ m * (1/L^78)) * L^5) *
      ∑' j, firstMass w σ L P f (ξ j) (X j) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hT := zero_lt_one.trans_le (firstTraceCost_one w σ m)
  refine trace_sum (F := X) (ξ := ξ) (a := r) (T := firstTraceCost w σ m * (1/L^78))
    (ι := energyMap w σ M) (ρ := firstRadius f P (L^40)) (v := fun _ => 1/L^78)
    (w := firstJetWeight (jetRatio α L) (1/L^78)) (t := fun j => ‖x j‖)
    hL (by positivity) hs (fun j => (he j).output) (fun _ => norm_nonneg _) ?_ ?_
  · intro j hj
    apply norm_eq_zero.mpr
    apply w.embed_injective m
    rw [hx,hz j hj,map_zero,map_zero]
  · intro j _
    obtain ⟨z,hz,hb⟩ := htr j
    rw [w.embed_injective m ((hx j).trans hz.symm)]
    exact hb.trans ((mul_le_mul_of_nonneg_left
      (first_start w σ hL₀ hf hp (ξ j) (X j)) hT.le).trans_eq (mul_assoc _ _ _).symm)

theorem first_lattice (M : ℕ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {P f : ℝ}, P ∈ Icc 1 (L^20) →
      ∀ hf : Tuned (density φ) (α-1) R (1/L^40) f,
      ∃ F : ℝ → Course ε M (-(L^40)) → Course ε M (-(L^40)),
        (∀ k N, FirstEstimates w σ L P f C k N (F k N)) ∧
        (∀ k N, IsResponse w (Schedule.frozen (-(L^40)) 0 f 0
          (hf.pos σ w.bump.profile).le le_rfl) k N (F k N)) ∧
        (∀ k N N', F k (N-N') = F k N - F k N') ∧
        (∀ k N, F (-k) (barPath N) = barPath (F k N)) ∧
        (∀ k N, EvenPotential N → OddCoefficient (F k N)) ∧
        (∀ N, F 0 N = 0) ∧
        (∀ k N, 7/2 < |k| → extend (F k N) (-(L^40)) = 0) ∧
        (∀ n k N, SmoothTrace w (firstTraceCost w σ n) n (extend (F k N) (-(L^40)))) ∧
        (∀ (ξ : ℤ → ℝ) (N : ℤ → Course ε M (-(L^40))),
          Summable (fun j => firstPrice w σ L P f (ξ j) (N j)) →
          let X := fun j => F (ξ j) (N j)
          Summable (fun j => firstMass w σ L P f (ξ j) (X j)) ∧
          (∑' j, firstMass w σ L P f (ξ j) (X j)) ≤
            cost M C 1 * ∑' j, firstPrice w σ L P f (ξ j) (N j)) := by
  obtain ⟨C,hC,h⟩ := first_jet w σ M
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 2,eventually_ge_atTop ((M:ℝ)+1)] with L hl hL hM
  intro P f hp hf
  obtain ⟨F,he,hpde,hsub,hb,ho,h₀,hz,htr⟩ := hl hp hf
  refine ⟨F,he,hpde,hsub,hb,ho,h₀,hz,htr,fun ξ N hin => ?_⟩
  exact first_sum w σ hL hM hp hC.le (fun j => he (ξ j) (N j)) hin

end GsqgSingular.WeightedStep

