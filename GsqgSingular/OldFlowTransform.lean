/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowPaths
public import GsqgSingular.OldFlowAxes

@[expose] public section

/-!
# Exact transport of additive path budgets between the three coordinate systems

The linear maps act on the external force and on every jump as well as on
the position. The scalar measure of the cost stays unchanged.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter MovingFrame

variable {U V : Velocity} {k j : ℝ → ℝ} {a b T m w t : ℝ}
    {x y p : Point} {X : ℝ → Point} {M : ℝ → Mat}

theorem Reach.transform (h : Reach U k a x b y m) (ha : 0 ≤ a) (hb : b ≤ T)
    (L : ℝ → Mat)
    (hL : ∀ t ∈ Icc 0 T, ∀ z : Point, ∀ d : ℝ, 0 ≤ d →
      normE z ≤ k t*d → normE (L t z) ≤ j t*d)
    (hC : ∀ u v, u ≤ v → Icc u v ⊆ Icc 0 T → ∀ Z : ℝ → Point,
      AbsolutelyContinuousOnInterval Z u v →
      AbsolutelyContinuousOnInterval (fun r => L r (Z r)) u v)
    (hD : ∀ t ∈ Ioo 0 T, ∀ Z : ℝ → Point, ∀ q : Point, HasDerivAt Z (U t (Z t) + q) t →
      HasDerivAt (fun r => L r (Z r)) (V t (L t (Z t)) + L t q) t) :
    Reach V j a (L a x) b (L b y) m := by
  induction h with
  | @arc u v X F d p =>
    have hs := Icc_subset_Icc ha hb
    apply Reach.arc (X := fun r => L r (X r)) (F := fun r => L r (F r)) (d := d)
    refine ⟨p.time,hC _ _ p.time hs _ p.path,p.density,p.nonneg,?_,?_⟩
    · filter_upwards [p.force,p.nonneg] with r hf hn hr
      exact hL _ (hs hr) _ _ (hn hr) (hf hr)
    · filter_upwards [p.deriv,ae_interior 0 T] with r hd hi hr
      exact hD _ (hi (hs hr)) _ _ (hd hr)
  | @jump u x y m hm he =>
    exact .jump hm (by rw [← map_sub]; exact hL _ ⟨ha,hb⟩ _ _ hm he)
  | trans p q hl hr =>
    exact .trans (hl ha (q.time.trans hb)) (hr (ha.trans p.time) hb)

variable (F : Frame T M)

/-- Velocity in the rotating and contracting frame attached to the older strips. -/
def moving (w : ℝ) (U : Velocity) : Velocity :=
  fun t z => F.drift t z + F.residual w U t z

theorem moving_deriv (hw : 0 < w) (ht : t ∈ Ioo 0 T)
    (hz : HasDerivAt X (U t (X t) + p) t) :
    HasDerivAt (fun r => F.B w r (X r))
      (moving F w U t (F.B w t (X t)) + F.B w t p) t := by
  have he := Ioo_subset_Icc_self ht
  have hn := Icc_mem_nhds ht.1 ht.2
  let Y := fun r => F.B w r (X r)
  have hy : DifferentiableWithinAt ℝ Y (Icc 0 T) t :=
    (F.B_diff hw he).clm_apply hz.differentiableAt.differentiableWithinAt
  have hd := (F.A_deriv w he).clm_apply hy.hasDerivWithinAt
  have hx : HasDerivWithinAt X
      (F.dA w t (Y t) + F.A w t (derivWithin Y (Icc 0 T) t)) (Icc 0 T) t :=
    hd.congr_of_mem (fun r hr => (F.A_B hw hr _).symm) he
  have hm : F.dA w t (Y t) + F.A w t (moving F w U t (Y t) + F.B w t p) =
      U t (X t) + p := by
    rw [map_add,← add_assoc,moving,F.velocity_residual hw he U,F.A_B hw he p,
      show F.A w t (Y t) = X t from F.A_B hw he _]
  have heq := add_left_cancel (((hx.hasDerivAt hn).unique hz).trans hm.symm)
  apply (hy.hasDerivWithinAt.hasDerivAt hn).congr_deriv
  exact (F.B_A hw he _).symm.trans ((congrArg (F.B w t) heq).trans (F.B_A hw he _))

theorem normE_B (hw : 0 < w) (ht : t ∈ Icc 0 T) (p : Point) :
    normE (F.B w t p) = normE p / F.δ w t := by
  rw [Frame.B,mat_smul,normE_smul,normE_transpose (F.unit _ ht),
    abs_of_pos (inv_pos.mpr (F.δ_pos hw ht)),div_eq_inv_mul]

theorem Reach.moving (h : Reach U k a x b y m) (ha : 0 ≤ a) (hb : b ≤ T)
    (hw : 0 < w) (hm : ContinuousOn M (Icc 0 T)) :
    Reach (OldFlow.moving F w U) (fun r => k r / F.δ w r)
      a (F.B w a x) b (F.B w b y) m := by
  apply h.transform ha hb (F.B w)
  · intro t ht z d _ hd
    rw [normE_B F hw ht,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hd (F.δ_pos hw ht).le
  · intro u v huv ht Z hz
    have hg := frame_g_ac F huv ht (hm.mono ht)
    have he := frame_e_ac F huv ht (hm.mono ht)
    have hδ : AbsolutelyContinuousOnInterval (fun r => (F.δ w r)⁻¹) u v := by
      simp only [Frame.δ,inv_div]
      simpa only [div_eq_inv_mul] using hg.const_mul w⁻¹
    exact ac_scale hδ (ac_transpose he hz)
  · exact fun _ ht _ _ hz => moving_deriv F hw ht hz

/-- Before the rapid growth window the second change of coordinates divides
both components by the square of the old stretching. -/
def normalized (V : Velocity) : Velocity := fun t z =>
  (F.g t ^ 2)⁻¹ • V t (F.g t ^ 2 • z) - (2*chi (M t) (F.e t)) • z

theorem normalized_deriv (ht : t ∈ Ioo 0 T)
    (hz : HasDerivAt X (V t (X t) + p) t) :
    HasDerivAt (fun r => (F.g r ^ 2)⁻¹ • X r)
      (normalized F V t ((F.g t ^ 2)⁻¹ • X t) + (F.g t ^ 2)⁻¹ • p) t := by
  have he := Ioo_subset_Icc_self ht
  have hg := (F.positive _ he).ne'
  have hd := (F.dg _ he).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  apply (((hd.fun_pow 2).inv (pow_ne_zero _ hg)).fun_smul hz).congr_deriv
  rw [normalized,smul_inv_smul₀ (pow_ne_zero _ hg)]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,Pi.inv_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] <;> field_simp <;> ring

theorem Reach.normalized (h : Reach V k a x b y m) (ha : 0 ≤ a) (hb : b ≤ T)
    (hm : ContinuousOn M (Icc 0 T)) :
    Reach (OldFlow.normalized F V) (fun r => k r / F.g r ^ 2)
      a ((F.g a ^ 2)⁻¹ • x) b ((F.g b ^ 2)⁻¹ • y) m := by
  apply h.transform ha hb (fun r => (F.g r ^ 2)⁻¹ • ContinuousLinearMap.id ℝ Point)
  · intro t _ z d _ hd
    rw [mat_smul,ContinuousLinearMap.id_apply,normE_smul,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),div_mul_eq_mul_div,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (sq_nonneg _))
  · intro u v huv ht Z hz
    have hg := ac_square (frame_g_ac F huv ht (hm.mono ht))
    have hi : AbsolutelyContinuousOnInterval (fun r => (F.g r ^ 2)⁻¹) u v :=
      ac_smooth (f := fun y : ℝ => y⁻¹) hg (fun r hr => contDiffAt_id.inv
        (pow_ne_zero _ (F.positive r (ht (by rwa [uIcc_of_le huv] at hr))).ne'))
    exact ac_scale hi hz
  · exact fun _ ht _ _ hz => normalized_deriv F ht hz

end GsqgSingular.OldFlow
end
