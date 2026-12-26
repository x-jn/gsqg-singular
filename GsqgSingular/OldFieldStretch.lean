/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldPersistence
public import GsqgSingular.TimeChange

@[expose] public section

/-!
# A physical lower bound on the stretching of nearby trajectories

The product of the two components is used only inside a small box near
the stagnation point. Its derivative has no diagonal contribution for
a traceless linear field. The nonlinear remainder is controlled by
joint continuity of the spatial derivative of the actual velocity.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Real
namespace GsqgSingular.OldField
open MovingFrame Stretch TorusFlow

variable {S T m η a b c : ℝ} {x v : Point} {M : Mat} {u : Velocity}

theorem product_bound (hb : 0 < b) (hm : 0 ≤ m) (hbc : m ≤ b*c) (X Y : ℝ) :
    Real.sqrt m * (X*Y) ≤ (b*Y^2+c*X^2)/2 := by
  apply le_of_mul_le_mul_left _ hb
  have hh := sq_nonneg (b*Y-Real.sqrt m*X)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hm] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hbc (sq_nonneg X)]

theorem product_error (hη : 0 ≤ η) (he : ‖v‖ ≤ η*‖x‖) :
    |v.1*x.2| ≤ η*(x.1^2+x.2^2) ∧ |x.1*v.2| ≤ η*(x.1^2+x.2^2) := by
  have h₂ : ‖x‖^2 ≤ x.1^2+x.2^2 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases le_total |x.1| |x.2| with h|h
    · rw [max_eq_right h,sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [max_eq_left h,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hu : ‖v‖*‖x‖ ≤ η*(x.1^2+x.2^2) := by
    refine (mul_le_mul_of_nonneg_right he (norm_nonneg x)).trans ?_
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left h₂ hη
  rw [abs_mul,abs_mul,mul_comm |x.1|]
  exact ⟨(mul_le_mul (norm_fst_le v) (norm_snd_le x) (abs_nonneg _) (norm_nonneg _)).trans hu,
    (mul_le_mul (norm_snd_le v) (norm_fst_le x) (abs_nonneg _) (norm_nonneg _)).trans hu⟩

theorem product_velocity (ht : traceless M) (hm : 0 ≤ m)
    (hbc : m ≤ (entries M).b*(entries M).c)
    (hη : 0 < η) (hb : 4*η ≤ (entries M).b) (hc : 4*η ≤ (entries M).c)
    (he : ‖v-M x‖ ≤ η*‖x‖) :
    Real.sqrt m * (x.1*x.2) ≤ v.1*x.2+x.1*v.2 := by
  have hx : x.1 • (1,0) + x.2 • ((0,1) : Point) = x := by ext <;> simp
  have heq : M x = x.1 • M (1,0) + x.2 • M (0,1) := by
    rw [← map_smul,← map_smul,← map_add,hx]
  have hdiag : (M x).1*x.2+x.1*(M x).2 = (entries M).b*x.2^2+(entries M).c*x.1^2 := by
    have h₀ : (M (1,0)).1 + (M (0,1)).2 = 0 := ht
    rw [heq]
    simp only [entries,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination x.1*x.2*h₀
  have h₁ := product_bound ((by positivity : 0 < 4*η).trans_le hb) hm hbc x.1 x.2
  obtain ⟨hu,hv⟩ := product_error hη.le he
  simp only [Prod.fst_sub,Prod.snd_sub] at hu hv
  linarith only [h₁,hdiag,(abs_le.mp hu).1,(abs_le.mp hv).1,
    mul_le_mul_of_nonneg_right hb (sq_nonneg x.2),
    mul_le_mul_of_nonneg_right hc (sq_nonneg x.1)]

theorem product_growth {Y : ℝ → Point} (hS : 0 < S) (h : Trajectory S u Y)
    (hV : ∀ t ∈ Icc 0 S, a*((Y t).1*(Y t).2) ≤
      (u t (Y t)).1*(Y t).2+(Y t).1*(u t (Y t)).2) :
    ∀ t ∈ Icc 0 S, Real.exp (a*t)*((Y 0).1*(Y 0).2) ≤ (Y t).1*(Y t).2 := by
  let F := fun t => Real.exp (-(a*t))*((Y t).1*(Y t).2)
  let G := fun t => Real.exp (-(a*t))*((u t (Y t)).1*(Y t).2+(Y t).1*(u t (Y t)).2 -
    a*((Y t).1*(Y t).2))
  have hD (t) (ht : t ∈ Icc 0 S) : HasDerivWithinAt F (G t) (Icc 0 S) t := by
    refine ((((hasDerivWithinAt_id t (Icc 0 S)).const_mul a).neg.exp).mul
      ((hasFDerivAt_fst.comp_hasDerivWithinAt t (h t ht)).mul
        (hasFDerivAt_snd.comp_hasDerivWithinAt t (h t ht)))).congr_deriv ?_
    change Real.exp (-(a*t)) * (-(a*1))*((Y t).1*(Y t).2) + Real.exp (-(a*t)) *
      ((u t (Y t)).1*(Y t).2 + (Y t).1*(u t (Y t)).2) = G t
    unfold G
    ring
  have hG (t) (ht : t ∈ Icc 0 S) : 0 ≤ G t :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hV t ht))
  intro t ht
  have hle := TimeChange.line_bound hD hG (left_mem_Icc.mpr hS.le) ht ht.1
  simp only [F,zero_mul,mul_zero,Real.exp_zero,inv_one,one_mul,sub_nonneg,Real.exp_neg] at hle
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mp hle

theorem near_linear (h : TorusFlow.Regular S u)
    (h₀ : ∀ t ∈ Icc 0 S, u t 0 = 0) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc 0 S, t ≤ r → ∀ x : Point, ‖x‖ ≤ r →
      ‖u t x - fderiv ℝ (u 0) 0 x‖ ≤ η*‖x‖ := by
  let A := fderiv ℝ (u 0) 0
  have hm : ((0:ℝ),(0:Point)) ∈ Slab S := ⟨left_mem_Icc.mpr h.positive.le,trivial⟩
  obtain ⟨ρ,hρ,hD⟩ := Metric.continuousWithinAt_iff.mp (h.derivative _ hm) _ hη
  refine ⟨ρ/2,half_pos hρ,?_⟩
  intro t ht ht' x hx
  have hf (z) (_ : z ∈ closedBall (0:Point) (ρ/2)) :
      DifferentiableAt ℝ (u t - ⇑A) z := (h.differentiable t ht z).sub A.differentiableAt
  have hM (z) (hz : z ∈ closedBall (0:Point) (ρ/2)) :
      ‖fderiv ℝ (u t - ⇑A) z‖ ≤ η := by
    rw [fderiv_sub (h.differentiable t ht z) A.differentiableAt,A.hasFDerivAt.fderiv]
    have hlt : dist (t,z) ((0:ℝ),(0:Point)) < ρ := by
      rw [Prod.dist_eq,dist_zero_right,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (max_le ht' (mem_closedBall_zero_iff.mp hz)).trans_lt (half_lt_self hρ)
    have hd := hD ⟨ht,trivial⟩ hlt
    rw [dist_eq_norm_sub] at hd
    exact hd.le
  have hle := (convex_closedBall (0:Point) (ρ/2)).norm_image_sub_le_of_norm_fderiv_le
    hf hM (mem_closedBall_self (half_pos hρ).le) (mem_closedBall_zero_iff.mpr hx)
  simpa only [Pi.sub_apply,h₀ _ ht,map_zero,sub_zero] using hle

theorem growth_interval (h : TorusFlow.Regular S u)
    (h₀ : ∀ t ∈ Icc 0 S, u t 0 = 0) (hm : 0 ≤ m)
    (ht : traceless (fderiv ℝ (u 0) 0))
    (hb : 0 < (entries (fderiv ℝ (u 0) 0)).b)
    (hc : 0 < (entries (fderiv ℝ (u 0) 0)).c)
    (hbc : m ≤ (entries (fderiv ℝ (u 0) 0)).b*(entries (fderiv ℝ (u 0) 0)).c) :
    ∃ T ∈ Ioc 0 S, ∃ r : ℝ, 0 < r ∧ ∀ Y, Trajectory T u Y → ‖Y 0‖ ≤ r →
      ∀ t ∈ Icc 0 T, Real.exp (Real.sqrt m*t)*((Y 0).1*(Y 0).2) ≤ (Y t).1*(Y t).2 := by
  let A := entries (fderiv ℝ (u 0) 0)
  let η := min A.b A.c / 4
  have hη : 0 < η := div_pos (lt_min hb hc) (by norm_num)
  have hηb : 4*η ≤ A.b := by unfold η; linarith only [min_le_left A.b A.c]
  have hηc : 4*η ≤ A.c := by unfold η; linarith only [min_le_right A.b A.c]
  obtain ⟨r,hr,hV⟩ := near_linear h h₀ hη
  obtain ⟨K,hK⟩ := compact_bound h.continuous h.periodic
  let T := min S (r/(2*((K:ℝ)+1)))
  have hT : 0 < T := lt_min h.positive (by positivity)
  have hS : T ≤ S := min_le_left _ _
  have hsub : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hS
  refine ⟨T,⟨hT,hS⟩,r/2,half_pos hr,?_⟩
  intro Y hY hy
  apply product_growth hT hY
  intro t hm'
  have hk : t*(2*((K:ℝ)+1)) ≤ r :=
    (le_div_iff₀ (by positivity)).mp (hm'.2.trans (min_le_right _ _))
  have hnn := mul_nonneg hm'.1 K.coe_nonneg
  have hg := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Y) (f' := fun s => u s (Y s)) hY (fun s hs => hK _ (hsub hs) _)
    (left_mem_Icc.mpr hT.le) hm'
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hm'.1] at hg
  have hy' : ‖Y t‖ ≤ r := by
    linarith only [hk,hg,hy,hm'.1,norm_sub_norm_le (Y t) (Y 0)]
  exact product_velocity ht hm hbc hη hηb hηc
    (hV t (hsub hm') (by linarith only [hk,hnn,hr]) _ hy')

end GsqgSingular.OldField
end
