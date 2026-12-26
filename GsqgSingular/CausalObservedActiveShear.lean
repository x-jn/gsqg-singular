/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedActiveAxis
public import GsqgSingular.CausalObservedSample
public import GsqgSingular.Endpoint
public import GsqgSingular.Shift
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Terminal shear of the actual active scalar

All convergence on smooth slices comes from continuous dependence on
the initial data in the smooth topology. The direction comes from a
column of the physical flow derivative. No gradient is taken at the
terminal time.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Shear

open MovingFrame Scales FrameChain TorusFlow SmoothStability
open Turn (sample size modulus exponent)

variable {α b c C D a τ t K κ δ S : ℝ} {n i : ℕ}
  {Y : ℕ → ℕ → Stage b} {N : ℕ → ℕ} {M : ℝ → Mat} {w : ℝ → Point}
  {f : Smooth} {g : ℕ → Smooth} {θ : ℕ → Path} {u : ℕ → Velocity} {χ : Path} {v : Velocity}

theorem modulus_zero (b : ℝ) : Tendsto (fun t => modulus (T b-t)) (𝓝[<] (T b)) (𝓝 0) := by
  have hx : Tendsto (fun t => Real.log (T b-t)⁻¹) (𝓝[<] (T b)) atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [near_time (b := b) (Real.exp_pos (-x))] with t ht
    have h := Real.log_le_log (sub_pos.mpr ht.1.2) ht.2
    rw [Real.log_exp] at h
    rw [Real.log_inv]
    linarith
  have hs := (Real.tendsto_sqrt_atTop.comp hx).const_mul_atTop Turn.exponent_pos
  refine (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp hs)).congr fun t => ?_
  simp only [Function.comp_def,modulus,neg_mul,Real.exp_neg]

theorem norm_tendsto {E : Type} [NormedAddCommGroup E] {P : ℝ → E} {U : E} {B : ℝ}
    (h : ∀ᶠ t in 𝓝[<] (T b), ‖P t-U‖ ≤ B*modulus (T b-t)) :
    Tendsto P (𝓝[<] (T b)) (𝓝 U) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : Tendsto (fun t => B*modulus (T b-t)) (𝓝[<] (T b)) (𝓝 0) := by
    simpa only [mul_zero] using (modulus_zero b).const_mul B
  filter_upwards [h,he.eventually (gt_mem_nhds hε)] with t ht hs
  rw [dist_eq_norm]
  exact ht.trans_lt hs

theorem gradient_continuous (ha : 1 < α) (hu : α ≤ 2) (t : Icc 0 S) :
    Continuous (fun f : domain α S => fderiv ℝ (SmoothStability.velocity f t) 0) :=
  (active_family ha hu S).deriv.continuous.comp
    ((continuous_id.prodMk (continuous_const (y := t))).prodMk (continuous_const (y := (0:Point))))

theorem gradient_tendsto (ha : 1 < α) (hu : α ≤ 2)
    (h : ∀ n, Solves α (g n).val (T b) (θ n) (u n))
    (hg : Tendsto g atTop (𝓝 f))
    (hf : ∀ S, 0 < S → S < T b → Solves α f.val S χ v)
    (t : ℝ) (ht : t ∈ Ico 0 (T b)) :
    Tendsto (fun n => fderiv ℝ (u n t) 0) atTop (𝓝 (fderiv ℝ (v t) 0)) := by
  obtain ⟨S,hs,hS⟩ := exists_between ht.2
  have hs₀ := ht.1.trans_lt hs
  let z : Icc 0 S := ⟨t,ht.1,hs.le⟩
  let f' : domain α S := ⟨f,χ,v,hf S hs₀ hS⟩
  have h' (n : ℕ) := Lifetime.restrict (h n) hs₀ hS.le
  let g' : ℕ → domain α S := fun n => ⟨g n,θ n,u n,h' n⟩
  have hg' : Tendsto g' atTop (𝓝 f') := tendsto_subtype_rng.mpr hg
  have he : SmoothStability.velocity f' t = v t :=
    (Stability.unique_closed ha hu (solves f') (hf S hs₀ hS)).2 z.property
  rw [← he]
  refine ((gradient_continuous ha hu z).continuousAt.tendsto.comp hg').congr fun n => ?_
  exact congrArg (fun W : Point → Point => fderiv ℝ W 0)
    ((Stability.unique_closed ha hu (solves (g' n)) (h' n)).2 z.property)

/-- The two limits and the same two-sided scale at the same sample
times. The rates refer to the sup norm and the induced operator norm. -/
def Terminal (b : ℝ) (e : ℝ → Point) (v : Velocity) : Prop :=
  ∃ q : Point, dot q q = 1 ∧ Tendsto e (𝓝[<] (T b)) (𝓝 q) ∧
    Tendsto (fun t => normalized (fderiv ℝ (v t) 0)) (𝓝[<] (T b)) (𝓝 (model q)) ∧
    ∃ l U : ℝ, 0 < l ∧ 0 < U ∧
      (∀ᶠ t in 𝓝[<] (T b), 0 < curl (fderiv ℝ (v t) 0) ∧
        ‖e t-q‖ ≤ U*modulus (T b-t) ∧
        ‖normalized (fderiv ℝ (v t) 0)-model q‖ ≤ U*modulus (T b-t)) ∧
      Tendsto (sample b) atTop (𝓝[<] (T b)) ∧
      ∀ᶠ i in atTop, l*modulus (T b-sample b i) ≤ ‖e (sample b i)-q‖ ∧
        l*modulus (T b-sample b i) ≤ ‖normalized (fderiv ℝ (v (sample b i)) 0)-model q‖

theorem actual (hα : 1 < α) (hu : α < 2) (hb : 8 ≤ b)
    (hD : 0 < D) (hK : 0 < K) (hk : 0 < κ) (ha : 0 < a) (hC : 0 < C)
    (hN : Tendsto N atTop atTop)
    (hm : ∀ n, ∀ j ≤ N n, (Y n j).admissible c C τ j)
    (hs : ∀ n, ∀ t ∈ Icc 0 (T b), Increments b α a D (N n) (Y n) t)
    (hstep : ∀ n, Turn.Steps b K κ (N n) (Y n))
    (h : ∀ n, Solves α (g n).val (T b) (θ n) (u n))
    (hg : Tendsto g atTop (𝓝 f))
    (h₀ : ∀ n r, r ∈ Icc 0 (T b) → u n r 0 = 0)
    (hM : ∀ n r, r ∈ Icc 0 (T b) → (Y n (N n)).M r = fderiv ℝ (u n r) 0)
    (hf : ∀ S, 0 < S → S < T b → Solves α f.val S χ v) :
    Terminal b (Turn.activeDirection f (b := b) (α := α)
      (fun S hp ht => ⟨χ,v,hf S hp ht⟩)) v := by
  have hb₀ : 0 < b := by linarith
  let M (t : ℝ) := fderiv ℝ (v t) 0
  have hgrad (t : ℝ) (ht : t ∈ Ico 0 (T b)) :
      Tendsto (fun n => (Y n (N n)).M t) atTop (𝓝 (M t)) :=
    (gradient_tendsto hα hu.le h hg hf t ht).congr (fun n => (hM n _ ⟨ht.1,ht.2.le⟩).symm)
  have hz := curl_lower hb (zero_lt_one.trans hα) hu ha hC hN hm hs hgrad
  obtain ⟨w,he,hc,hw,hunit,hd⟩ := Turn.active_limit hα hu.le
    (fun S hp ht => ⟨χ,v,hf S hp ht⟩) hg h h₀ hM hN hb hK hstep hm
  have hupper := upper_rate hb hD hK ha hC hN hm hs hgrad hw hstep hunit hd hz
  have hlower := lower_rate hb hD hK hk ha hC hN hm hs hgrad hw hstep hunit hc hz
  have h₁ := Turn.rate_eventually hb₀ hK.le hC.le hd
  have h₂ := Turn.lower_rate hN hb hK hk hC hstep hm (fun _ => rfl) hw
  let A := 4*K*Real.exp (exponent^2)+2*C
  let B := coefficient D K a C
  have hA : 0 < A := by unfold A; positivity
  refine ⟨w (T b),hunit _ (right_mem_Icc.mpr (T_pos b).le),?_,
    norm_tendsto (hupper.mono fun _ ht => ht.2),κ/16/Real.exp (20*exponent),max A B,
    by positivity,hA.trans_le (le_max_left _ _),?_,Turn.sample_tendsto hb₀,?_⟩
  · refine (norm_tendsto h₁).congr' ?_
    filter_upwards [near_time (b := b) zero_lt_one] with t ht
    exact he ht.1
  · filter_upwards [near_time (b := b) zero_lt_one,hupper,h₁] with t ht hu h₁
    rw [← he ht.1]
    have hp : 0 ≤ modulus (T b-t) := (Real.exp_pos _).le
    exact ⟨hu.1,h₁.trans (mul_le_mul_of_nonneg_right (le_max_left A B) hp),
      hu.2.trans (mul_le_mul_of_nonneg_right (le_max_right A B) hp)⟩
  filter_upwards [Turn.sample_mem hb₀,hlower,h₂] with i ht hl h₂
  have ht' : sample b i ∈ Ico 0 (T b) := ⟨ht.1,sub_lt_self _ (window_pos _ _ _)⟩
  rw [← he ht']
  exact ⟨(mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (by linarith : κ/16 ≤ κ/2) (Real.exp_pos _).le) (Real.exp_pos _).le).trans h₂,hl⟩

end GsqgSingular.Causal.Observed.Shear
