/- Jianuo Xu. CC BY 4.0.
   The rescaled-interval estimate adapts GsqgSingular.FlowUniform
   and Xu, Gsqg/FlowContinuity.lean at
   5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.CausalObservedTraceInverse
public import GsqgSingular.CausalObservedAway
public import GsqgSingular.FlowUniform
public import GsqgSingular.CausalObservedResult

@[expose] public section

/-!
# The limiting homeomorphism

The derivative estimate for an off-centre ball is needed only near
the terminal face. On all earlier times we have a single global
Lipschitz estimate on a shorter closed slab. Joining the two bounds
gives a two-sided estimate for pairs of labels with terminal images
near the same noncentral point.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real
namespace GsqgSingular.Causal.Observed.EndMap

open TorusFlow GsqgSingular.Quotient StrictPeak

local instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

variable {α P S M s t K b : ℝ} {f z : Field} {χ : Path} {v : Velocity}
  {A B : ℝ → ℝ} {X Y : ℝ → Point} (o : Outcome α P f χ v z M A B)

theorem comparison (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S)
    (hX : Trajectory S v X) (hY : Trajectory S v Y)
    (hK : ∀ r ∈ Icc 0 S, dist (v r (X r)) (v r (Y r)) ≤ K * dist (X r) (Y r)) :
    dist (X t) (Y t) ≤ dist (X s) (Y s) * Real.exp (|t-s| * K) := by
  let τ (r : ℝ) := s + (t-s)*r
  let F (r : ℝ) := X (τ r) - Y (τ r)
  let D (r : ℝ) := (t-s) • (v (τ r) (X (τ r)) - v (τ r) (Y (τ r)))
  have hm : MapsTo τ (Icc 0 1) (Icc 0 S) := FlowSmooth.rescale_mem hs ht
  have hc : ContinuousOn F (Icc 0 1) := by
    have hτ : ContinuousOn τ (Icc 0 1) :=
      continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    exact ((HasDerivWithinAt.continuousOn hX).comp hτ hm).sub
      ((HasDerivWithinAt.continuousOn hY).comp hτ hm)
  have hd (r : ℝ) (hr : r ∈ Ico 0 1) : HasDerivWithinAt F (D r) (Ici r) r := by
    have ht' := hm (Ico_subset_Icc_self hr)
    have hτ : HasDerivWithinAt τ (t-s) (Icc 0 1) r := by
      simpa only [mul_one] using!
        ((hasDerivWithinAt_id r (Icc 0 1)).const_mul (t-s)).const_add s
    exact (((hX _ ht').sub (hY _ ht')).scomp r hτ hm).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hr)
  have hb (r : ℝ) (hr : r ∈ Ico 0 1) :
      ‖D r‖ ≤ |t-s| * K * ‖F r‖ + 0 := by
    unfold D F
    rw [norm_smul,Real.norm_eq_abs,← dist_eq_norm,← dist_eq_norm,add_zero,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK _ (hm (Ico_subset_Icc_self hr))) (abs_nonneg _)
  have H := norm_le_gronwallBound_of_norm_deriv_right_le hc hd le_rfl hb 1
    (right_mem_Icc.mpr zero_le_one)
  rw [gronwallBound_ε0] at H
  simpa only [F,τ,mul_zero,add_zero,sub_zero,mul_one,add_sub_cancel,← dist_eq_norm] using H

theorem label_bounds {x y : Point} (hK : 0 < K)
    (hb : ∀ t ∈ Ico 0 P,
      dist (v t (run o t x)) (v t (run o t y)) ≤ K * dist (run o t x) (run o t y)) :
    dist (exitMap o x) (exitMap o y) ≤ dist x y * Real.exp (P*K) ∧
    dist x y ≤ dist (exitMap o x) (exitMap o y) * Real.exp (P*K) := by
  have h : ∀ᶠ t in 𝓝[<] P, dist (run o t x) (run o t y) ≤ dist x y * Real.exp (P*K) ∧
      dist x y ≤ dist (run o t x) (run o t y) * Real.exp (P*K) := by
    filter_upwards [Ioo_mem_nhdsLT o.blowup.2.1] with t ht
    let k := of_solves (solved o ht)
    let X := tracePath k (TorusFlow.start k) x
    let Y := tracePath k (TorusFlow.start k) y
    have hX : Trajectory t v X := trace_solves k (TorusFlow.start k) x
    have hY : Trajectory t v Y := trace_solves k (TorusFlow.start k) y
    have hL (s) (hs : s ∈ Icc 0 t) :
        dist (v s (X s)) (v s (Y s)) ≤ K * dist (X s) (Y s) := by
      have hh := hb s ⟨hs.1,hs.2.trans_lt ht.2⟩
      rw [run_eq o ht hs,run_eq o ht hs] at hh
      exact hh
    have h₀ := left_mem_Icc.mpr ht.1.le
    have h₁ := right_mem_Icc.mpr ht.1.le
    have hf := comparison h₀ h₁ hX hY hL
    have hr := comparison h₁ h₀ hX hY hL
    have hX₀ : X 0 = x := trace_start k (TorusFlow.start k) x
    have hY₀ : Y 0 = y := trace_start k (TorusFlow.start k) y
    rw [hX₀,hY₀,sub_zero,abs_of_pos ht.1] at hf
    rw [hX₀,hY₀,zero_sub,abs_neg,abs_of_pos ht.1] at hr
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2.le hK.le)
    rw [run_eq o ht h₁,run_eq o ht h₁]
    exact ⟨hf.trans (mul_le_mul_of_nonneg_left he dist_nonneg),
      hr.trans (mul_le_mul_of_nonneg_left he dist_nonneg)⟩
  have hd := (run_tendsto o x).dist (run_tendsto o y)
  exact ⟨le_of_tendsto hd (h.mono fun _ h => h.1),
    ge_of_tendsto (hd.mul tendsto_const_nhds) (h.mono fun _ h => h.2)⟩

theorem exit_bounds (ha : Away P v) (w : Point) (hw : w ∉ range lattice) :
    ∃ r > 0, ∃ L > 0, ∀ x, exitMap o x ∈ closedBall w r →
      ∀ y, exitMap o y ∈ closedBall w r →
        dist (exitMap o x) (exitMap o y) ≤ dist x y * L ∧
        dist x y ≤ dist (exitMap o x) (exitMap o y) * L := by
  obtain ⟨r,hr,K,hK,h⟩ := ha w hw
  have ht : Tendsto id (𝓝[<] P) (𝓝 P) := nhdsWithin_le_nhds
  have hm : Tendsto (fun t => M*(P-t)) (𝓝[<] P) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul ((tendsto_const_nhds (x := P)).sub ht)
  have htime : ∀ᶠ s in 𝓝[<] P, s ∈ Ioo 0 P := Ioo_mem_nhdsLT o.blowup.2.1
  obtain ⟨s,hs,hs'⟩ := (htime.and (hm.eventually (gt_mem_nhds (half_pos hr)))).exists
  change M*(P-s) < r/2 at hs'
  obtain ⟨K₀,h₀⟩ := uniform_lipschitz (of_solves (solved o hs))
  let K' := max (K₀:ℝ) K
  have hK' : 0 < K' := hK.trans_le (le_max_right _ _)
  have hM : 0 ≤ M := (norm_nonneg _).trans (o.velocity.2.2.2.2.1 s
    (Ioo_subset_Icc_self hs) 0)
  refine ⟨r/2,half_pos hr,Real.exp (P*K'),Real.exp_pos _,?_⟩
  intro x hx y hy
  apply label_bounds o hK'
  intro t ht
  rcases le_total t s with hts|hst
  · exact ((h₀ t ⟨ht.1,hts⟩).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have near (u) (hu : exitMap o u ∈ closedBall w (r/2)) : run o t u ∈ closedBall w r := by
    apply mem_closedBall.mpr
    refine (dist_triangle _ (exitMap o u) _).trans ?_
    rw [dist_comm (run o t u)]
    linarith only [exit_dist o ht u,mul_le_mul_of_nonneg_left (sub_le_sub_left hst P) hM,
      hs',mem_closedBall.mp hu]
  exact (h _ ht _ (near x hx) _ (near y hy)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

theorem exit_injective (ha : Away P v) : Function.Injective (exitMap o) := by
  intro x y he
  by_cases hx : exitMap o x ∈ range lattice
  · obtain ⟨n,hn⟩ := hx
    have hf (p : Point) (hp : exitMap o p = lattice n) : p = lattice n := by
      apply sub_eq_zero.mp
      have h := exit_lattice o (p-lattice n) n
      rw [sub_add_cancel,hp] at h
      exact exit_fiber o (add_right_cancel (h.symm.trans (zero_add _).symm))
    exact (hf x hn.symm).trans (hf y (he.symm.trans hn.symm)).symm
  obtain ⟨r,hr,L,_,h⟩ := exit_bounds o ha (exitMap o x) hx
  have h₁ := mem_closedBall_self (x := exitMap o x) hr.le
  have hb := (h x h₁ y (by rwa [← he])).2
  rw [he,dist_self,zero_mul] at hb
  exact dist_le_zero.mp hb

theorem angular_injective (ha : Away P v) : Function.Injective (angular o) := by
  intro x y
  obtain ⟨a,rfl⟩ := project_quotient.surjective x
  obtain ⟨b,rfl⟩ := project_quotient.surjective y
  rw [angular_project,angular_project,project_eq_iff,project_eq_iff]
  rintro ⟨n,hn⟩
  refine ⟨n,?_⟩
  have he := exit_lattice o b n
  have he' : exitMap o (b + lattice n) = exitMap o a := he.trans (by rw [hn]; abel)
  have hb := exit_injective o ha he'
  rw [← hb,add_sub_cancel_left]

def home (ha : Away P v) : Torus ≃ₜ Torus :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (angular o) ⟨angular_injective o ha,angular_surjective o⟩)
    (angular_continuous o)

theorem home_apply (ha : Away P v) (x : Torus) : home o ha x = angular o x := rfl

theorem home_inverse (ha : Away P v) (x : Torus) : angular o ((home o ha).symm x) = x :=
  (home o ha).apply_symm_apply x

theorem home_transport (ha : Away P v) (x : Torus) :
    descend z x = descend f ((home o ha).symm x) := by
  have he := angular_transport o ((home o ha).symm x)
  rwa [home_inverse o ha] at he

theorem angular_tendsto :
    TendstoUniformly (fun t => descend (Quotient.project ∘ run o t)) (angular o) (𝓝[<] P) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp (run_uniform o) ε hε] with t ht
  intro x
  change dist (Quotient.project (exitMap o (rep x))) (Quotient.project (run o t (rep x))) < ε
  have hn (p : Point) : ‖Quotient.project p‖ ≤ ‖p‖ := by
    rw [Prod.norm_def,Prod.norm_def]
    exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm
  rw [dist_eq_norm,← map_sub]
  exact (hn _).trans_lt ((dist_eq_norm _ _).symm.trans_lt (ht (rep x)))

theorem near_lift (w x : Torus) :
    ∃ y : Point, Quotient.project y = x ∧ dist y (rep w) = dist x w := by
  refine ⟨rep (x-w) + rep w,?_,?_⟩
  · rw [map_add,project_rep,project_rep,sub_add_cancel]
  rw [dist_eq_norm,add_sub_cancel_right,representative_norm,dist_eq_norm]

theorem angular_bounds (ha : Away P v) (w : Torus) (hw : w ≠ 0) :
    ∃ U ∈ 𝓝 w, ∃ L > 0, ∀ x ∈ U, ∀ y ∈ U,
      dist (angular o x) (angular o y) ≤ dist x y * L ∧
      dist x y ≤ dist (angular o x) (angular o y) * L := by
  let a := rep w
  let d := exitMap o a
  have hd : d ∉ range lattice := by
    intro h
    apply hw
    apply (angular_fiber o w).mp
    have hc := angular_project o (rep w)
    rw [project_rep] at hc
    exact hc.trans ((project_zero_iff _).mpr h)
  obtain ⟨r,hr,L,hL,hb⟩ := exit_bounds o ha d hd
  have hnear := (exit_continuous o).continuousAt.preimage_mem_nhds
    (closedBall_mem_nhds (exitMap o a) (lt_min hr (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨s,hs,hs'⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  let U := closedBall w (min s (1/2))
  refine ⟨U,closedBall_mem_nhds _ (lt_min hs (by norm_num)),L,hL,?_⟩
  intro x hx y hy
  obtain ⟨p,rfl,hp⟩ := near_lift w x
  obtain ⟨q,rfl,hq⟩ := near_lift w y
  have h₁ : dist p a ≤ min s (1/2) := hp.le.trans (mem_closedBall.mp hx)
  have h₂ : dist q a ≤ min s (1/2) := hq.le.trans (mem_closedBall.mp hy)
  have h₃ : dist (exitMap o p) d ≤ min r (1/2) :=
    hs' (mem_closedBall.mpr (h₁.trans (min_le_left _ _)))
  have h₄ : dist (exitMap o q) d ≤ min r (1/2) :=
    hs' (mem_closedBall.mpr (h₂.trans (min_le_left _ _)))
  have hd' (x y z : Point) {c : ℝ} (hx : dist x z ≤ min c (1/2)) (hy : dist y z ≤ min c (1/2)) :
      dist (Quotient.project x) (Quotient.project y) = dist x y := by
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    apply tiny_chart
    rw [← dist_eq_norm]
    linarith only [dist_triangle_right x y z,hx.trans (min_le_right _ _),hy.trans (min_le_right _ _)]
  rw [angular_project,angular_project,hd' _ _ _ h₁ h₂,hd' _ _ _ h₃ h₄]
  exact hb p (mem_closedBall.mpr (h₃.trans (min_le_left _ _)))
    q (mem_closedBall.mpr (h₄.trans (min_le_left _ _)))

end GsqgSingular.Causal.Observed.EndMap

namespace GsqgSingular.Causal.Observed.Diagonal

open EndMap GsqgSingular.Quotient

local instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

variable {α P M b : ℝ} {f z : Field} {χ : Path} {v : Velocity} {A B : ℝ → ℝ}

/-- All map and inverse conclusions for the same trajectory as the
rotation and time thresholds. The true torus metric is used. -/
theorem History.completion (h : History α b P f χ v z M A B)
    (ha : 1 < α) (hu : α ≤ 2) :
    ∃ Φ : Torus ≃ₜ Torus,
      TendstoUniformly (fun t => descend (Quotient.project ∘ run h.1 t)) Φ (𝓝[<] P) ∧
      MeasurePreserving Φ ∧ Function.Odd Φ ∧ Φ 0 = 0 ∧
      (∀ x, descend z x = descend f (Φ.symm x)) ∧
      (∀ w : Torus, w ≠ 0 → ∃ U ∈ 𝓝 w, ∃ L > 0, ∀ x ∈ U, ∀ y ∈ U,
        dist (Φ x) (Φ y) ≤ dist x y * L ∧ dist x y ≤ dist (Φ x) (Φ y) * L) ∧
      ∀ γ C : ℝ, 0 < γ → 0 ≤ C →
        ¬ ∀ᶠ y in 𝓝 (0:Torus), dist (Φ.symm y) (Φ.symm 0) ≤ C * dist y 0 ^ γ := by
  have hl := h.2.2.2.2.2.1
  exact ⟨home h.1 hl,angular_tendsto h.1,angular_preserving h.1,angular_odd h.1,
    angular_zero h.1,home_transport h.1 hl,angular_bounds h.1 hl,
    inverse_not_holder h.1 ha hu _ (Eventually.of_forall (home_inverse h.1 hl))⟩

end GsqgSingular.Causal.Observed.Diagonal
