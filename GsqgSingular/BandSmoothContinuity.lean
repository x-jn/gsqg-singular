/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothApproximation

@[expose] public section

/-!
# Joint continuity of all vertical derivatives

Bound the next two derivatives locally in the parameter, then
approximate a derivative at a specified point by a nearby secant.
At an endpoint the same argument uses a secant from the interior.
-/

noncomputable section
open Set MeasureTheory Filter Real Metric
open scoped Topology InnerProductSpace ContDiff
namespace GsqgSingular.Band.Smooth

variable {ε y r : ℝ} {φ : ℝ → ℝ} {P : Type*} [TopologicalSpace P]

theorem nearby_pair (hε : 0 < ε) (hy : y ∈ I ε) (hr : 0 < r) :
    ∃ a ∈ I ε, ∃ b ∈ I ε, a < b ∧ ∀ z ∈ Ioo a b, dist y z < r := by
  have h := lt_min hε hr
  have h₁ := min_le_left ε r
  have h₂ := min_le_right ε r
  rcases le_total y 1 with hl|hl
  · refine ⟨y,hy,y+min ε r,⟨by linarith [hy.1],by linarith⟩,by linarith,?_⟩
    intro z hz
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hz.1,hz.2]
  refine ⟨y-min ε r,⟨by linarith,by linarith [hy.2]⟩,y,hy,by linarith,?_⟩
  intro z hz
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hz.1,hz.2]

theorem eval_deriv {F : P → ℝ → ℝ} {b : P → ℝ}
    (hε : 0 < ε) (hd : ∀ p, Differentiable ℝ (F p))
    (hd' : ∀ p, Differentiable ℝ (deriv (F p))) (hb : Continuous b)
    (hh : ∀ p z, ‖deriv (deriv (F p)) z‖ ≤ b p)
    (hc : ∀ z ∈ I ε, Continuous (fun p => F p z)) (hy : y ∈ I ε) :
    Continuous (fun p => deriv (F p) y) := by
  rw [continuous_iff_continuousAt]
  intro p
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  have hr' : 0 < r/3 := by positivity
  obtain ⟨δ,hδ,h₀⟩ := spatial_modulus hd' hb hh p hr'
  obtain ⟨a,ha,v,hv,hav,hclose⟩ := nearby_pair hε hy hδ
  let g := fun u => (F u v - F u a)/(v-a)
  have hg : Continuous g := ((hc v hv).sub (hc a ha)).div_const _
  have hsec : ∀ᶠ u in 𝓝 p, dist (deriv (F u) y) (g u) < r/3 := by
    filter_upwards [h₀] with u hu
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (F u) hav (hd u).continuous.continuousOn
      (hd u).differentiableOn
    unfold g
    rw [← he]
    exact hu y z (hclose z hz)
  filter_upwards [hsec,Metric.tendsto_nhds.mp (hg.continuousAt (x := p)) _ hr'] with u hu hu'
  exact compare_close hu hsec.self_of_nhds hu'

theorem joint_eval {F : P → ℝ → ℝ} {b : P → ℝ}
    (hd : ∀ p, Differentiable ℝ (F p)) (hb : Continuous b)
    (h : ∀ p z, ‖deriv (F p) z‖ ≤ b p)
    (hc : ∀ z ∈ I ε, Continuous (fun p => F p z)) :
    Continuous (fun w : P × I ε => F w.1 w.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  have hr' : 0 < r/2 := by positivity
  obtain ⟨δ,hδ,h₀⟩ := spatial_modulus hd hb h p.1 hr'
  have h₁ : Continuous (fun w : P × I ε => (w.2 : ℝ)) :=
    continuous_subtypeVal.comp continuous_snd
  have h₂ : Continuous (fun w : P × I ε => F w.1 p.2) :=
    (hc _ p.2.property).comp continuous_fst
  filter_upwards [(continuous_fst.continuousAt (x := p)).eventually h₀,
    Metric.tendsto_nhds.mp (h₁.continuousAt (x := p)) _ hδ,
    Metric.tendsto_nhds.mp (h₂.continuousAt (x := p)) _ hr'] with w hw hw₁ hw₂
  exact (dist_triangle _ (F w.1 p.2) _).trans_lt
    ((add_lt_add (hw _ _ hw₁) hw₂).trans_eq (add_halves r))

theorem derivatives_joint {G : P → Space (density φ)} {F : P → ℝ → ℝ}
    (h : Bump ε φ) (hε : 0 < ε) (hG : Continuous G)
    (he : ∀ p, F p =ᵐ[density φ] G p) (hd : ∀ p, ContDiff ℝ ∞ (F p))
    (b : ℕ → P → ℝ) (hb : ∀ n, Continuous (b n))
    (hh : ∀ n p z, ‖iteratedDeriv n (F p) z‖ ≤ b n p) (n : ℕ) :
    Continuous (fun w : P × I ε => iteratedDeriv n (F w.1) w.2) := by
  have hd' (i : ℕ) (p : P) : Differentiable ℝ (iteratedDeriv i (F p)) :=
    (hd p).differentiable_iteratedDeriv i (by simp)
  have hb' (i : ℕ) (p : P) (z : ℝ) :
      ‖deriv (iteratedDeriv i (F p)) z‖ ≤ b (i+1) p := by
    rw [← iteratedDeriv_succ]
    exact hh _ _ _
  refine joint_eval (hd' n) (hb (n+1)) (hb' n) ?_
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact fun _ hz => point_eval h hε hG he (fun p => (hd p).differentiable (by simp))
      (hb 1) (by simpa only [iteratedDeriv_zero] using hb' 0) hz
  | succ n ih =>
    intro z hz
    simp_rw [iteratedDeriv_succ (n := n)]
    refine eval_deriv hε (hd' n) ?_ (hb (n+2)) ?_ ih hz
    · intro p
      rw [← iteratedDeriv_succ]
      exact hd' _ _
    intro p y
    rw [← iteratedDeriv_succ]
    exact hb' _ _ _

end GsqgSingular.Band.Smooth
