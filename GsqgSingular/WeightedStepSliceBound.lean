/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSliceApply

@[expose] public section

/-!
# Physical mixed derivatives from the moving norm

Only the weight of the requested vertical component occurs on the
right. The same estimate holds on the constantly extended part.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Horizontal (value value_le)
open Horizontal.Capped (Grid phase)
open Band (density Scales)

variable {α ε R K s u L P f H Q S k : ℝ} {φ : ℝ → ℝ} {M a b b₀ c : ℕ}
    {ρ v : ℝ → ℝ} {W : ℕ → ℝ → ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Jet (domain ε) M →L[ℝ] V}

theorem jet_at_time (X : Course ε M u) (t : Icc u 0)
    (hρ : ContinuousOn ρ (Icc u 0)) (hw : Monotone (W b)) (hw₀ : 0 < W b u) (k : ℝ) :
    0 ≤ graphJets ρ W k X b ∧
    Real.exp (ρ t*|k|) * horizontal M k b * ‖component (domain ε) M b (X t)‖ ≤
      graphJets ρ W k X b * W b t := by
  have h := jet_control (w := W) (j := b) (abs_nonneg k) t.property hρ
    (hw.monotoneOn _) hw₀ X
  simpa only [jetNorm,extend_on X t.property,graphJets,pathSup,horizontal,abs_abs] using h

theorem mixed_atom (X : Course ε M u) (t : Icc u 0)
    (hL : 1 ≤ L) (hρ : ContinuousOn ρ (Icc u 0)) (hr : 0 ≤ ρ t)
    (hw : ∀ j, Monotone (W j)) (hw₀ : ∀ j r, 0 < W j r)
    (hV : 0 ≤ graphEnergy ι ρ v k X) (hab : a+b ≤ M) (y : ℝ) :
    |k|^a * ‖value b (X t) y‖ ≤ W b t * graphIntegrand ι L ρ v W k X := by
  have hL₀ := zero_lt_one.trans_le hL
  have ha : a ≤ M-b := by omega
  have hk : |k|^a ≤ horizontal M k b :=
    (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) a).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg k)) ha)
  have hx (j : ℕ) := jet_at_time X t hρ (hw j) (hw₀ j u) k
  have hs : graphJets ρ W k X b ≤ graphIntegrand ι L ρ v W k X := by
    have hd : 0 ≤ energyDiscount L k := (by positivity : 0 ≤ 1/L^5).trans (discount_bounds hL k).1
    exact (Finset.single_le_sum (f := graphJets ρ W k X)
      (fun j _ => (hx j).1) (Finset.mem_range.mpr (show b < M+1 by omega))).trans
      (le_add_of_nonneg_left (mul_nonneg hd hV))
  have ht : |k|^a ≤ Real.exp (ρ t*|k|) * horizontal M k b :=
    hk.trans (le_mul_of_one_le_left (horizontal_nonneg _ _ _)
      (Real.one_le_exp (mul_nonneg hr (abs_nonneg k))))
  rw [mul_comm (W b t)]
  exact (mul_le_mul ht (value_le b (X t) y) (norm_nonneg _) (by
      exact mul_nonneg (Real.exp_pos _).le (horizontal_nonneg _ _ _))).trans
    ((hx b).2.trans (mul_le_mul_of_nonneg_right hs (hw₀ _ _).le))

variable {G : Grid} {X : ℤ → Course ε M u}

theorem CutAt.from_integrand (t : Icc u 0) (h : CutAt G K (atClock X t))
    (hL : 1 ≤ L) (hρ : ContinuousOn ρ (Icc u 0)) (hr : 0 ≤ ρ t)
    (hw : ∀ j, Monotone (W j)) (hw₀ : ∀ j r, 0 < W j r)
    (hV : ∀ j, 0 ≤ graphEnergy ι ρ v (G.freq j) (X j))
    (hs : Summable (fun j => graphIntegrand ι L ρ v W (G.freq j) (X j)))
    (hab : a+b ≤ M) (x y : ℝ) :
    ‖mixedSlice G (atClock X t) a b x y‖ ≤
      W b t * ∑' j, graphIntegrand ι L ρ v W (G.freq j) (X j) := by
  have hb (j : ℤ) := mixed_atom (X j) t hL hρ hr hw hw₀ (hV j) hab y
  have hn (j : ℤ) : 0 ≤ W b t * graphIntegrand ι L ρ v W (G.freq j) (X j) :=
    le_trans (by positivity) (hb j)
  rw [h.mixed_sum,← tsum_mul_left]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
    ((hs.mul_left (W b t)).sum_le_tsum _ (fun j _ => hn j)))
  intro j _
  rw [norm_mul,phase_factor]
  exact hb j

variable (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    (G : Grid) (K : ℝ) (F : Family ε M s) (N : ℤ → Course ε M s)

theorem partial_moving (b₀ c : ℕ) (hL : 1 ≤ L) (hQ : 0 < Q) (hH : 0 ≤ H)
    (hf : 0 < f) (hp : 0 < P) (hS : 0 < S) (hI : -(Q^2) ≤ -S)
    (hab : a+b ≤ M) (t : Icc (-(Q^2)) 0) (x : ℝ) {y : ℝ} (hy : y ∈ domain ε) :
    let Y := latticePath G K F N (-(Q^2))
    |partialSlice G (atClock Y t) a b x y| ≤ movingJ α L Q H S c b t *
      ∑' j, movingMass w σ L P f Q S H b₀ c (G.freq j) (Y j) := by
  intro Y
  have h : CutAt G K (atClock Y t) := lattice_cut G K F N _ t
  have hρ := (movingRadius_continuous f P Q S).continuousOn
    (s := Icc (-(Q^2)) 0)
  have hr : 0 ≤ movingRadius f P Q S t := le_trans (by unfold baseRadius; positivity)
    (movingRadius_bounds hf hp hQ hS hI t.property).1
  obtain ⟨_,_,hj,hj₀⟩ := moving_weights α S b₀ c hL hQ hH
  unfold partialSlice
  rw [h.real_iterated w.width w.thin a (by omega : b ≤ M) x hy]
  refine (Complex.abs_re_le_norm _).trans ?_
  exact h.from_integrand t hL hρ hr hj hj₀
    (fun j => (moving_nonnegative w σ hL hQ hH P f S b₀ c (G.freq j) (Y j)).1)
    (mass_summable w σ G K F N L P f Q S H b₀ c) hab x y

end GsqgSingular.WeightedStep

