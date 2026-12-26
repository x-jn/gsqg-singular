/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedPointwise

@[expose] public section

/-!
# Uniform modulus of the velocity on the closed slab

At spatial distance d, remove a core of radius d². Outside this core
a derivative bound suffices. Across the core use just the global
one-half Hölder estimate. Combining this with the lower circulation
estimate identifies the order of the logarithm of the modulus loss.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap

open Scales StrictPeak
local instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

variable {α b P M r A D B : ℝ} {F G : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}
  {i : ℕ} {V : Point → Point} {x y : Point}

theorem LocalCost.projected (h : LocalCost b A D i V) (hA : 0 < A)
    (hx : 4 * tube b i ≤ ‖Quotient.project x‖) :
    ‖fderiv ℝ V x‖ ≤ control b A D i := by
  apply norm_fderiv_le_of_lip' ℝ (control_pos b hA D i).le
  filter_upwards [closedBall_mem_nhds x (tube_pos b i)] with y hy
  simpa only [dist_eq_norm] using h x hx y hy x (mem_closedBall_self (tube_pos b i).le)

theorem LocalCost.far (h : LocalCost b A D i V) (hA : 0 < A)
    (hd : Differentiable ℝ V)
    (hx : dist x y + 4 * tube b i ≤ ‖Quotient.project x‖) :
    dist (V x) (V y) ≤ control b A D i * dist x y := by
  have hg (z) (hz : z ∈ closedBall x (dist x y)) : ‖fderiv ℝ V z‖ ≤ control b A D i := by
    apply h.projected hA
    have h₁ := (project_shorter z x).trans (mem_closedBall.mp hz)
    have h₂ := norm_sub_norm_le (Quotient.project x) (Quotient.project z)
    rw [dist_comm,dist_eq_norm] at h₁
    linarith only [hx,h₁,h₂]
  have hh := (convex_closedBall x (dist x y)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) hg (mem_closedBall_self dist_nonneg) (show y ∈ closedBall x (dist x y)
      from mem_closedBall.mpr (dist_comm y x).le)
  rw [dist_comm (V x),dist_comm x]
  simpa only [dist_eq_norm] using hh

theorem LocalCost.near (h : LocalCost b A D i V) (hA : 0 < A)
    (hd : Differentiable ℝ V) (hp : Periodic V) (hB : 0 ≤ B)
    (hh : ∀ x, dist (V x) (V 0) ≤ B * ‖x‖ ^ ((1:ℝ)/2))
    (hr : 0 < r) (hr' : 4 * tube b i ≤ r^2) (hx : ‖Quotient.project x‖ ≤ 3*r) :
    dist (V x) (V 0) ≤ (3 * control b A D i + B) * r := by
  let z := Quotient.rep (Quotient.project x)
  have hproj : Quotient.project z = Quotient.project x := Quotient.project_rep _
  have hz : ‖z‖ = ‖Quotient.project x‖ := representative_norm _
  have hcost := control_pos b hA D i
  have hsmall (y : Point) (hy : ‖y‖ ≤ r^2) : dist (V y) (V 0) ≤ B*r := by
    refine (hh y).trans (mul_le_mul_of_nonneg_left ?_ hB)
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hy).trans_eq (Real.sqrt_sq hr.le)
  rw [← Quotient.periodic_on_fibres hp hproj]
  rcases le_or_gt ‖z‖ (r^2) with hz'|hz'
  · exact (hsmall z hz').trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hr.le)
  let a := r^2 / ‖z‖
  have hzn := (sq_pos_of_pos hr).trans hz'
  have ha : 0 < a := div_pos (sq_pos_of_pos hr) hzn
  have ha' : a ≤ 1 := (div_le_one hzn).mpr hz'.le
  have he : ‖a • z‖ = r^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact div_mul_cancel₀ _ hzn.ne'
  have hl : dist z (a • z) = ‖z‖ - r^2 := by
    rw [dist_eq_norm,show z - a • z = (1-a) • z by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ha'),sub_mul,one_mul]
    rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  have hm := h.far hA hd (x := z) (y := a • z) (by rw [hl,hproj,hz]; linarith only [hr'])
  refine (dist_triangle _ (V (a • z)) _).trans ((add_le_add hm (hsmall _ he.le)).trans ?_)
  rw [hl,hz]
  linarith only [mul_le_mul_of_nonneg_left hx hcost.le,mul_nonneg hcost.le (sq_nonneg r)]


theorem LocalCost.global (h : LocalCost b A D i V) (hA : 0 < A)
    (hd : Differentiable ℝ V) (hp : Periodic V) (hB : 0 ≤ B)
    (hh : ∀ x, dist (V x) (V 0) ≤ B * ‖x‖ ^ ((1:ℝ)/2))
    (hr : 0 < dist x y) (hr' : 4 * tube b i ≤ dist x y ^ 2) (hr'' : dist x y ≤ 1) :
    dist (V x) (V y) ≤ (6*control b A D i + 2*B) * dist x y := by
  by_cases hx : dist x y + 4 * tube b i ≤ ‖Quotient.project x‖
  · exact (h.far hA hd hx).trans (mul_le_mul_of_nonneg_right
      (by linarith [control_pos b hA D i]) hr.le)
  have h₂ : ‖Quotient.project x‖ ≤ 2 * dist x y := by
    linarith only [hx,hr',pow_two (dist x y),mul_le_of_le_one_right hr.le hr'']
  have hx' := h.near hA hd hp hB hh hr hr' (x := x) (by linarith only [h₂,hr])
  have hy' : ‖Quotient.project y‖ ≤ 3 * dist x y := by
    have hs := norm_sub_norm_le (Quotient.project y) (Quotient.project x)
    have hl := project_shorter y x
    rw [dist_comm y x,dist_eq_norm] at hl
    linarith only [h₂,hs,hl]
  have hy := h.near hA hd hp hB hh hr hr' hy'
  refine (dist_triangle _ (V 0) _).trans ?_
  rw [dist_comm (V 0)]
  linarith only [hx',hy]

theorem spatial_crossing (hb : 0 < b) (hr : 0 < r) (n : ℕ) (h : r^2 < 4 * tube b n) :
    ∃ i : ℕ, n ≤ i ∧ 4 * tube b (i+1) ≤ r^2 ∧ r^2 < 4 * tube b i := by
  have he : ∃ i, 4 * tube b (i+1) ≤ r^2 := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tube_limit hb).eventually
      (gt_mem_nhds (show 0 < r^2 / 4 by positivity)))
    exact ⟨N,by linarith only [show tube b (N+1) < r^2 / 4 from hN _ (Nat.le_succ _)]⟩
  let i := Nat.find he
  have hs := Nat.find_spec he
  change 4 * tube b (i+1) ≤ r^2 at hs
  refine ⟨i,?_,hs,?_⟩
  · by_contra! hl
    have hm := tube_anti hb (show i+1 ≤ n from hl)
    linarith only [hm,hs,h]
  cases hi : i with
  | zero =>
    have hm := tube_anti hb (Nat.zero_le n)
    linarith only [hm,h]
  | succ k =>
    exact lt_of_not_ge (Nat.find_min he (show k < i by omega))

theorem control_at_radius (hb : 0 < b) (hA : 0 < A) (hD : 0 < D)
    (hr : 0 < r) (hr' : r ≤ Real.exp (-8)) (h : r^2 < 4 * tube b i) :
    control b A D (i+1) ≤ A * Real.exp (16*D * (Real.log (-Real.log r))^2) := by
  have hx := Real.log_le_log hr hr'
  rw [Real.log_exp] at hx
  have h₀ : 8 ≤ -Real.log r := by linarith
  have h₁ : 0 < -Real.log r := by linarith
  have h₂ : Real.log 8 ≤ Real.log (-Real.log r) := Real.log_le_log (by norm_num) h₀
  have h₃ := Real.log_le_log (sq_pos_of_pos hr) h.le
  rw [Real.log_pow,Real.log_mul (by norm_num) (tube_pos b i).ne',tube,Real.log_exp,
    Nat.cast_ofNat] at h₃
  have ht : L b i ^ (9/10:ℝ) ≤ 8 * (-Real.log r) := by
    linarith only [h₃,hx,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hs := Real.log_le_log (Real.rpow_pos_of_pos (L_pos b i) _) ht
  rw [Real.log_rpow (L_pos _ _),Real.log_mul (by norm_num) h₁.ne'] at hs
  have hj : Real.log (L b (i+1+1)) ≤ 4 * Real.log (-Real.log r) := by
    rw [log_L_succ,log_L_succ]
    linarith only [hs,h₂,log_L_pos hb i]
  rw [control,Real.rpow_def_of_pos (Q_pos _ _),log_Q]
  apply mul_le_mul_of_nonneg_left _ hA.le
  apply Real.exp_le_exp.mpr
  have hw := pow_le_pow_left₀ (log_L_pos hb (i+1+1)).le hj 2
  linarith only [mul_le_mul_of_nonneg_right hw hD.le]


theorem global_modulus (hb : 0 < b) (o : Outcome α P f χ v z M F G) (he : Envelope b P v) :
    ∃ C > 0, ∃ D > 0, ∃ δ > 0, ∀ t ∈ Icc 0 P, ∀ x y : Point, dist x y < δ →
      dist (v t x) (v t y) ≤ C * gauge D (dist x y) := by
  obtain ⟨A,hA,D,hD,h⟩ := he
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  let B := |G (1/2)|
  let δ := min (Real.exp (-8)) (tube b n)
  have hB : 0 ≤ B := abs_nonneg _
  have hδ : 0 < δ := lt_min (Real.exp_pos _) (tube_pos b n)
  refine ⟨6*A + 2*B,by positivity,16*D,by positivity,δ,hδ,?_⟩
  intro t ht x y hxy
  by_cases hne : x = y
  · rw [hne,dist_self,dist_self,gauge,zero_mul,mul_zero]
  have hr := dist_pos.mpr hne
  have hr' := (lt_min_iff.mp hxy).1.le
  have hr'' := hr'.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hr₁ : dist x y ^ 2 < 4 * tube b n := by
    linarith only [pow_two (dist x y),mul_le_of_le_one_right hr.le hr'',
      (lt_min_iff.mp hxy).2,tube_pos b n]
  obtain ⟨i,hi,hlo,hhi⟩ := spatial_crossing hb hr n hr₁
  have hu := control_at_radius hb hA hD hr hr' hhi
  have hs (s) (hs : s ∈ Ico 0 P) :
      dist (v s x) (v s y) ≤ (6*A + 2*B) * gauge (16*D) (dist x y) := by
    have hs' := Ico_subset_Icc_self hs
    have hh (z : Point) : dist (v s z) (v s 0) ≤ B * ‖z‖^((1:ℝ)/2) := by
      have hw := o.velocity.2.2.2.2.2.1 (1/2) ⟨by norm_num,by norm_num⟩ s hs' z 0
      rw [dist_zero_right] at hw
      exact hw.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.rpow_nonneg (norm_nonneg _) _))
    have hq := (hn (i+1) (by omega) s hs).global hA
      ((velocity_regular o hs).differentiable one_ne_zero) (o.velocity.2.1 s hs') hB hh hr hlo hr''
    let E := Real.exp (16*D * (Real.log (-Real.log (dist x y)))^2)
    have hE : 1 ≤ E := Real.one_le_exp (by positivity)
    refine hq.trans ?_
    rw [gauge,mul_comm (dist x y),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hr.le
    change _ ≤ (6*A + 2*B) * E
    change control b A D (i+1) ≤ A*E at hu
    linarith only [hu,le_mul_of_one_le_right hB hE]
  rcases ht.2.eq_or_lt with rfl|ht'
  · have hv := o.velocity.2.2.2.2.2.2.1
    exact le_of_tendsto ((hv.tendsto_at x).dist (hv.tendsto_at y))
      ((show ∀ᶠ s in 𝓝[<] t, s ∈ Ico 0 t from Ico_mem_nhdsLT o.blowup.2.1).mono hs)
  exact hs t ⟨ht.1,ht'⟩

end GsqgSingular.Causal.Observed.EndMap

namespace GsqgSingular.Causal.Observed.Diagonal

open EndMap

variable {α b P M : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}

/-- Uniform upper modulus and a sequence of increments with one
endpoint fixed at the singular point. -/
theorem History.spatial_modulus (h : History α b P f χ v z M A B) (hb : 0 < b) :
    (∃ C > 0, ∃ D > 0, ∃ δ > 0, ∀ t ∈ Icc 0 P, ∀ x y : Point, dist x y < δ →
      dist (v t x) (v t y) ≤ C * EndMap.gauge D (dist x y)) ∧
    ∀ C : ℝ, 0 < C → ∃ᶠ x : Point in 𝓝[≠] 0,
      C * EndMap.gauge (2500/729) ‖x‖ < dist (v P x) (v P 0) :=
  ⟨global_modulus hb h.1 h.2.2.2.2.2.2.1,fun _ hC => h.large_increments hb hC⟩

end GsqgSingular.Causal.Observed.Diagonal
