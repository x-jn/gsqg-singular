/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowPaths
public import GsqgSingular.OldFlowPhysical
public import GsqgSingular.PVKernel

@[expose] public section

/-!
# Realizing path budgets from forces and jumps

Both the exact normalized cost and the cost of changing the velocity
are computed before estimating positions. A uniform velocity correction
is charged only for the elapsed physical time.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter MovingFrame TorusFlow

variable {S a b m c : ℝ} {k d : ℝ → ℝ} {x y : Point} {U V : Velocity}
    {X F : ℝ → Point}

theorem normE_eq_radius (x : Point) : normE x = PV.radius x := rfl

theorem normE_add (x y : Point) : normE (x+y) ≤ normE x + normE y := by
  have h : dot x y ≤ normE x * normE y := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (normE_nonneg _) (normE_nonneg _))
    rw [mul_pow,normE_sq,normE_sq,dot]
    nlinarith only [sq_nonneg (x.1*y.2-x.2*y.1)]
  refine le_of_sq_le_sq ?_ (add_nonneg (normE_nonneg _) (normE_nonneg _))
  rw [normE_sq,add_sq,normE_sq,normE_sq,Prod.fst_add,Prod.snd_add]
  unfold dot at h
  linarith only [h]

theorem Reach.jump_exact (hk : 0 < k a) :
    Reach U k a x a y (normE (y-x)/k a) :=
  .jump (div_nonneg (normE_nonneg _) hk.le) (mul_div_cancel₀ _ hk.ne').ge

theorem Reach.arc_exact (ha : a ≤ b) (hx : AbsolutelyContinuousOnInterval X a b)
    (hk : ∀ t ∈ Icc a b, 0 < k t)
    (hf : IntervalIntegrable (fun t => normE (F t)/k t) volume a b)
    (hd : ∀ᵐ t, t ∈ Icc a b → HasDerivAt X (U t (X t) + F t) t) :
    Reach U k a (X a) b (X b) (∫ t in a..b, normE (F t)/k t) :=
  .arc (X := X) (d := fun t => normE (F t)/k t) (F := F) ⟨ha,hx,hf,
    .of_forall fun _ ht => div_nonneg (normE_nonneg _) (hk _ ht).le,
    .of_forall fun _ ht => (mul_div_cancel₀ _ (hk _ ht).ne').ge,hd⟩

theorem Piece.change_velocity (h : Piece V k a b X F d) (hc : 0 ≤ c)
    (hf : ∀ r ∈ Icc a b, normE (V r (X r)-U r (X r)) ≤ k r*c) :
    Piece U k a b X (fun r => F r + (V r (X r)-U r (X r))) (fun r => d r + c) := by
  have hi : IntervalIntegrable (fun _ => c) volume a b := intervalIntegrable_const
  refine ⟨h.time,h.path,h.density.add hi,h.nonneg.mono fun _ hr ht => add_nonneg (hr ht) hc,
    ?_,?_⟩
  · filter_upwards [h.force] with r h' hr
    rw [mul_add]
    exact (normE_add _ _).trans (add_le_add (h' hr) (hf _ hr))
  · filter_upwards [h.deriv] with r h' hr
    exact (h' hr).congr_deriv (by abel)

theorem Reach.change_velocity (h : Reach V k a x b y m) (hc : 0 ≤ c)
    (hf : ∀ r ∈ Icc a b, ∀ z, normE (V r z-U r z) ≤ k r*c) :
    Reach U k a x b y (m + (b-a)*c) := by
  induction h with
  | @arc a b X F d p =>
    have hi : IntervalIntegrable (fun _ => c) volume a b := intervalIntegrable_const
    have hp := Reach.arc (p.change_velocity hc (fun r hr => hf r hr _))
    rw [intervalIntegral.integral_add p.density hi,intervalIntegral.integral_const,
      smul_eq_mul] at hp
    exact hp
  | jump hm he =>
    rw [sub_self,zero_mul,add_zero]
    exact .jump hm he
  | @trans a b r x y z m n p q ih₁ ih₂ =>
    have hp := ih₁ (fun _ hr => hf _ (Icc_subset_Icc_right q.time hr))
    have hq := ih₂ (fun _ hr => hf _ (Icc_subset_Icc_left p.time hr))
    rw [show m+n+(r-a)*c = m+(b-a)*c + (n+(r-b)*c) by ring]
    exact .trans hp hq

theorem Reach.trajectory (h : Regular S V) (hx : Trajectory S V X)
    (ha : a ∈ Icc 0 S) (hb : b ∈ Icc a S) (hc : 0 ≤ c)
    (hf : ∀ r ∈ Icc a b, normE (V r (X r)-U r (X r)) ≤ k r*c) :
    Reach U k a (X a) b (X b) ((b-a)*c) := by
  have ht : Icc a b ⊆ Icc 0 S := Icc_subset_Icc ha.1 hb.2
  have h₀ := ac_sub (trajectory_ac h hx) ha (ht (right_mem_Icc.mpr hb.1))
  have p : Piece U k a b X (fun r => V r (X r)-U r (X r)) (fun _ => c) :=
    ⟨hb.1,h₀,intervalIntegrable_const,.of_forall fun _ _ => hc,.of_forall hf,
      (trajectory_ae hx ht).mono fun _ h' hr => (h' hr).congr_deriv (by abel)⟩
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using Reach.arc p

theorem Reach.flow (h : Regular S V) (t : Icc 0 S) (hc : 0 ≤ c)
    (hf : ∀ r ∈ Icc 0 t.val, ∀ z, PV.radius (V r z-U r z) ≤ k r*c) (x : Point) :
    Reach U k 0 x t (TorusFlow.flow h ⟨0,left_mem_Icc.mpr h.positive.le⟩ t x) (t.val*c) := by
  let t₀ : Icc 0 S := ⟨0,left_mem_Icc.mpr h.positive.le⟩
  have hr := Reach.trajectory h (trace_solves h t₀ x) t₀.property t.property hc
    (k := k) (U := U) (fun r ht => hf r ht _)
  rw [trace_start] at hr
  change Reach U k 0 x t (tracePath h t₀ x t) ((t.val-0)*c) at hr
  rw [sub_zero] at hr
  exact hr

end GsqgSingular.OldFlow
end
