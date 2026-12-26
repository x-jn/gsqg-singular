/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedModulus

@[expose] public section

/-!
# Deformation rates in all fixed directions

The error after following the first column is exactly the second
coordinate times the image of one fixed vector. This gives a common
sequence of observation times for every direction.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame Scales FrameExistence

variable {b D : ℝ} {F : ℝ → Mat} {p q z : Point}

def rescaled (A : Mat) : Mat := (FrameExistence.length (A (1,0)))⁻¹ • A

theorem rescaled_first (A : Mat) : rescaled A (1,0) = axis (A (1,0)) := rfl

theorem rank_error (A : Mat) (q : Point) (D : ℝ) (z : Point) :
    (rescaled A - rankOne q D) z =
      (z.1 + D*z.2) • (axis (A (1,0)) - q) + z.2 • rescaled A (line D) := by
  have he : rescaled A z =
      (z.1 + D*z.2) • axis (A (1,0)) + z.2 • rescaled A (line D) := by
    rw [← rescaled_first,← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp [line]
    ring
  change rescaled A z - rankOne q D z = _
  rw [he,rankOne_apply,_root_.smul_sub]
  abel

theorem rank_bound (A : Mat) (q : Point) (D : ℝ) (z : Point) :
    |z.1 + D*z.2| * ‖axis (A (1,0)) - q‖ ≤
      ‖(rescaled A-rankOne q D) z‖ + (|z.2|+1)*‖rescaled A (line D)‖ ∧
    ‖(rescaled A-rankOne q D) z‖ ≤ |z.1 + D*z.2| * ‖axis (A (1,0))-q‖
      + (|z.2|+1)*‖rescaled A (line D)‖ := by
  let x := (z.1 + D*z.2) • (axis (A (1,0))-q)
  let y := z.2 • rescaled A (line D)
  have hx : ‖x‖ = |z.1 + D*z.2| * ‖axis (A (1,0))-q‖ := by unfold x; rw [norm_smul,Real.norm_eq_abs]
  have hy : ‖y‖ ≤ (|z.2|+1)*‖rescaled A (line D)‖ := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  rw [rank_error,← hx]
  have ht := norm_sub_le (x+y) y
  rw [add_sub_cancel_right] at ht
  exact ⟨ht.trans (add_le_add le_rfl hy),(norm_add_le x y).trans (add_le_add le_rfl hy)⟩

theorem norm_length (p : Point) : ‖p‖ ≤ FrameExistence.length p := by
  by_cases h : p = 0
  · simp [h,FrameExistence.length,dot]
  rw [← length_axis h,norm_smul,Real.norm_eq_abs,abs_of_pos (length_pos h),length_axis h]
  exact mul_le_of_le_one_right (length_pos h).le (FirstStretch.unit_norm (axis_unit h))

theorem line_negligible (h : Compression b F q D)
    (hg : Tendsto (fun t => FrameExistence.length (F t (1,0))) (𝓝[<] (T b)) atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] (T b), ‖rescaled (F t) (line D)‖ ≤ ε*modulus (T b-t) := by
  filter_upwards [h.2.2.2.2.1 0,hg.eventually_ge_atTop 1,
    time_negligible b (show 0 < ε/32 by positivity)] with t ht hu hv
  simp only [zero_add,pow_one,pow_zero,mul_one] at ht
  change ‖(FrameExistence.length (F t (1,0)))⁻¹ • F t (line D)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hu))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hu)).trans
    ((norm_length _).trans (ht.trans (by linarith only [hv])))

theorem sharp_directions (hb : 0 < b)
    (h : Sharp b (fun t => ‖axis (F t (1,0))-q‖)) (hc : Compression b F q D)
    (hg : Tendsto (fun t => FrameExistence.length (F t (1,0))) (𝓝[<] (T b)) atTop)
    (hz : ¬∃ a : ℝ, z = a • line D) :
    Sharp b (fun t => ‖(rescaled (F t)-rankOne q D) z‖) := by
  have hp : 0 < |z.1+D*z.2| := by
    apply abs_pos.mpr
    intro he
    apply hz
    refine ⟨z.2,?_⟩
    ext <;> simp [line]
    linarith only [he]
  exact sharp_transfer hb h hp hp (show 0 < |z.2|+1 by positivity) (line_negligible hc hg)
    (fun t => rank_bound (F t) q D z)

theorem sharp_matrix (hb : 0 < b)
    (h : Sharp b (fun t => ‖axis (F t (1,0))-q‖)) (hc : Compression b F q D)
    (hg : Tendsto (fun t => FrameExistence.length (F t (1,0))) (𝓝[<] (T b)) atTop) :
    Sharp b (fun t => ‖rescaled (F t)-rankOne q D‖) := by
  refine sharp_transfer hb h zero_lt_one (show 0 < 1+|D| by positivity) two_pos
    (line_negligible hc hg) ?_
  intro t
  let A := rescaled (F t)-rankOne q D
  have he : A (1,0) = axis (F t (1,0))-q := by
    change rescaled (F t) (1,0) - rankOne q D (1,0) = _
    rw [rescaled_first,rankOne_apply,mul_zero,add_zero,one_smul]
  have h₁ := rank_bound (F t) q D (0,1) |>.2
  simp only [mul_one,zero_add,abs_one] at h₁
  constructor
  · rw [one_mul,← he]
    have hp : ‖((1,0):Point)‖ ≤ 1 := FirstStretch.unit_norm (by norm_num [dot])
    exact ((A.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hp)).trans
      (le_add_of_nonneg_right (by positivity))
  apply (norm_columns A).trans
  rw [he]
  exact (add_le_add le_rfl h₁).trans_eq (by ring)

end GsqgSingular.Causal.Observed.Turn

end

/-!
# Tangent observables for the actual flow

All lower angular estimates in this module use one sequence of times,
independent of the approximating solutions and of the tangent vector.
The constants and the index from which an estimate holds can depend
on the tangent vector.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame FrameExistence Scales TorusFlow FrameChain SmoothStability
open Shear (model normalized curl)

variable {b c C A K κ U D : ℝ} {F M : ℝ → Mat} {q : Point}

def Tangent (b : ℝ) (F M : ℝ → Mat) : Prop :=
  let g := fun t => FrameExistence.length (F t (1,0))
  let e := fun t => axis (F t (1,0))
  ∃ (q : Point) (D : ℝ), dot q q = 1 ∧
    Tendsto e (𝓝[<] (T b)) (𝓝 q) ∧
    Tendsto (fun t => normalized (M t)) (𝓝[<] (T b)) (𝓝 (model q)) ∧
    Tendsto (fun t => rescaled (F t)) (𝓝[<] (T b)) (𝓝 (rankOne q D)) ∧
    Compression b F q D ∧ Distortion b (product F D) ∧
    Tendsto (fun t => Real.log (FrameExistence.length (F t (line D)))/Real.log (g t))
      (𝓝[<] (T b)) (𝓝 (-1)) ∧
    Sharp b (fun t => ‖e t-q‖) ∧
    Sharp b (fun t => ‖normalized (M t)-model q‖) ∧
    Sharp b (fun t => ‖axis (F t (line D))+q‖) ∧
    Sharp b (fun t => ‖rescaled (F t)-rankOne q D‖) ∧
    ∀ z : Point, (¬∃ a : ℝ, z = a • line D) →
      Tendsto (fun t => FrameExistence.length (F t z)/g t)
        (𝓝[<] (T b)) (𝓝 |z.1+D*z.2|) ∧
      Tendsto (fun t => FrameExistence.length (F t z)) (𝓝[<] (T b)) atTop ∧
      Sharp b (fun t => ‖(rescaled (F t)-rankOne q D) z‖)

theorem tangent (hb : 0 < b) (hk : 0 < κ) (hq : dot q q = 1)
    (he : Tendsto (fun t => axis (F t (1,0))) (𝓝[<] (T b)) (𝓝 q))
    (hm : Tendsto (fun t => normalized (M t)) (𝓝[<] (T b)) (𝓝 (model q)))
    (hF : Tendsto (fun t => rescaled (F t)) (𝓝[<] (T b)) (𝓝 (rankOne q D)))
    (hc : Compression b F q D) (hd : Distortion b (product F D))
    (hg : Tendsto (fun t => FrameExistence.length (F t (1,0))) (𝓝[<] (T b)) atTop)
    (h : Sharp b (fun t => ‖axis (F t (1,0))-q‖))
    (hn : Sharp b (fun t => ‖normalized (M t)-model q‖))
    (hprior : Prior b C (fun t => FrameExistence.length (F t (1,0))))
    (hZ : ZIntervals b A κ K (fun t => curl (M t)))
    (hr : ∀ᶠ s in 𝓝[<] (T b), (F s).det = 1 ∧
      (∀ x, HasDerivAt (fun t => F t x) (M s (F s x)) s) ∧
      0 < curl (M s) ∧ ‖axis (F s (1,0)) - q‖ ≤ U*modulus (T b-s) ∧
      ‖normalized (M s) - model q‖ ≤ U*modulus (T b-s)) : Tangent b F M := by
  have hF' : Tendsto (fun t => (FrameExistence.length (F t (1,0)))⁻¹ • F t)
      (𝓝[<] (T b)) (𝓝 (rankOne q D)) := hF
  refine ⟨q,D,hq,he,hm,hF,hc,hd,hc.log_ratio hg,h,hn,?_,sharp_matrix hb h hc hg,?_⟩
  · have hl := sample_lag hb hk hprior hZ (compression_late hq hc hr)
    refine sharp_line hb (show 0 < Real.exp (-C)^2*κ/4 by positivity)
      h hc (hr.mono fun _ ht => ht.1) ?_
    filter_upwards [hl,(sample_tendsto hb).eventually hr] with i hi ht
    have hw := (FlowJacobian.det_eq _).symm.trans ht.1
    have he : (FrameExistence.length (F (sample b i) (1,0)))^2 =
        dot (F (sample b i) (1,0)) (F (sample b i) (1,0)) :=
      Real.sq_sqrt (FrameExistence.dot_pos (wedge_ne hw)).le
    simp only [excessAt,he] at hi
    exact hi
  intro z hz
  have h₁ := other_directions hg hF' hq hz
  exact ⟨h₁.1,h₁.2,sharp_directions hb h hc hg hz⟩

variable {α τ c₀ : ℝ} {d : WaveBounds}

theorem recovered_tangent (hα : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hτ' : τ ≤ Stretch.window d.hi)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) :
    ∀ᶠ b : ℝ in atTop, ∀ {X : ℕ → Type} [∀ n, TopologicalSpace (X n)] {E : ℕ → Type}
      {init : ∀ n, (X n → Wave) → E n → Prop}
      {step : ∀ n, ℕ → (X n → Stage b) → (X n → Wave) → E n → Prop}
      {N : ℕ → ℕ} {o : ∀ n, ℕ → Output (X n) (E n) b} {x : ∀ n, X n}
      {g : ℕ → Smooth} {θ : ℕ → Path} {u : ℕ → Velocity} {f : Smooth} {χ : Path} {v : Velocity},
      laws d α b c C τ c₀ → Tendsto N atTop atTop →
      (∀ n, chain (init n) (step n) d α c C τ c₀ (N n) (o n)) →
      (∀ n, Solves α (g n).val (T b) (θ n) (u n)) →
      Tendsto g atTop (𝓝 f) →
      (∀ n r, r ∈ Icc 0 (T b) → u n r 0 = 0) →
      (∀ n r, r ∈ Icc 0 (T b) → ((o n (N n)).y (x n)).M r = fderiv ℝ (u n r) 0) →
      ∀ (hm : Maximal α (center f.val) χ v) (hl : lifetime α (center f.val) = ENNReal.ofReal (T b)),
        let hv := Shear.regular_of_lifetime hm hl
        Tangent b (flowMatrix v hv) (fun t => fderiv ℝ (v t) 0) ∧ StretchOrders b (Turn.length v hv) ∧
          Shear.Terminal b (Shear.direction v hv) v ∧ StripLimit.PhysicalOrders (T b) v ∧
          Fast b (fun t => fderiv ℝ (v t) 0) (Turn.length v hv) := by
  have ha := zero_lt_one.trans hα
  obtain ⟨K,κ,_,_,hsteps⟩ := steps hd hc hC ha hu hτ hτ' hc₀ hc₀'
  filter_upwards [hsteps,eventually_ge_atTop 42,
    Shear.increments hd hc hC ha hu hτ hτ' hc₀ hc₀',
    recovered_limits hα hu hd hc hC hτ hτ' hc₀ hc₀']
    with b hs hb hi hraw X inst E init step N o x g θ u f χ v hlaws hN ho h hg h₀ hM hm hl
  let hv := Shear.regular_of_lifetime hm hl
  let Y := fun n i => (o n i).y (x n)
  have hreg := Shear.remove_mean hm hl
  have hcol := length_tendsto (y := fun n => Y n (N n)) hα hu.le hreg hg h h₀ hM hv
  have hpos := zero_lt_one.trans_le hC
  have hsteps' := fun n => hs (ho n) (x n)
  have hadm (n i) (hij : i ≤ N n) : (Y n i).admissible c C τ i := ((ho n).2.1 i hij).2 (x n)
  have hp := sample_prior (Y := Y) hb hpos hτ hN hsteps'
    (fun n => (ho n).growth_at hlaws (x n)) hadm
    (fun t ht => (hcol t ht).1) (fun t ht => (hcol t ht).2)
  have hgrad (t : ℝ) (ht : t ∈ Ico 0 (T b)) :
      Tendsto (fun n => (Y n (N n)).M t) atTop (𝓝 (fderiv ℝ (v t) 0)) :=
    (Shear.gradient_tendsto hα hu.le h hg hreg t ht).congr (fun n => (hM n _ ⟨ht.1,ht.2.le⟩).symm)
  have hZ := center_intervals (Y := Y) (Z := fun t => Shear.curl (fderiv ℝ (v t) 0))
    (by linarith) ha hc hpos hτ (half_pos (half_pos hd.1)) (Shear.bound_pos hd)
    hN (fun n => (ho n).growth_at hlaws (x n)) hadm (fun n => hi (ho n) (x n))
    (fun t ht => Shear.continuous_curl.continuousAt.tendsto.comp (hgrad t ht))
  obtain ⟨hr,hstretch,hdir,horder,hfast⟩ := hraw (x := x) hlaws hN ho h hg h₀ hM hm hl
  obtain ⟨q,D,hq,he,hgrad',hcol',_,hcompr,hdist⟩ := hr
  refine ⟨?_,hstretch,hdir,horder,hfast⟩
  obtain ⟨q',_,he',_,l,U,hl',hU,hr,_,hlo⟩ := hdir
  have heq : q' = q := tendsto_nhds_unique he' he
  subst q'
  have hz := velocity_fixed hα hu.le hreg hg h h₀
  have he₀ : Shear.direction v hv = fun t => axis (flowMatrix v hv t (1,0)) :=
    funext (direction_eq _ _)
  rw [he₀] at he hr hlo
  refine tangent (F := flowMatrix v hv) (by linarith)
    (Shear.factor_pos α (half_pos (half_pos hd.1)) C)
    hq he hgrad' hcol' hcompr hdist hstretch.1
    ⟨l,U,hl',hU,hr.mono (fun _ h => h.2.1),hlo.mono fun _ h => h.1⟩
    ⟨l,U,hl',hU,hr.mono (fun _ h => h.2.2),hlo.mono fun _ h => h.2⟩ hp hZ (U := U) ?_
  filter_upwards [hr,Ioo_mem_nhdsLT (T_pos b)] with t ht ht₀
  exact ⟨matrix_det hv hreg ⟨ht₀.1.le,ht₀.2⟩,matrix_derivative hα hu.le hv hreg hz ht₀,ht⟩

end GsqgSingular.Causal.Observed.Turn
