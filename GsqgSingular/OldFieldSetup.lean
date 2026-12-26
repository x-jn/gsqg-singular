/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingFrame
public import GsqgSingular.PVCommutator
public import GsqgSingular.CausalExterior

@[expose] public section

/-!
# Scaling the physical exterior field

The spatial map below agrees definitionally with the residual in a moving
frame at any fixed time. The derivative estimate allows a linear term of
arbitrary size to be removed in orders two and higher.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace GsqgSingular.OldField
open Synthesis MovingFrame PV PV.Convolution

variable {α δ d A : ℝ} {e : Point} {U V : Point → Point} {M : Mat} {f : Field}

theorem mat_smul_apply (a : ℝ) (L : Mat) (z : Point) : (a • L) z = a • L z := rfl

theorem radius_rotation (he : dot e e = 1) (z : Point) :
    radius (rotation e z) = radius z := by
  rw [radius,radius,rotation_apply]
  congr 1
  simp only [sqLen]
  unfold dot at he
  linear_combination (z.1^2 + z.2^2) * he

theorem radius_transpose (he : dot e e = 1) (z : Point) :
    radius (transpose e z) = radius z := by
  rw [← radius_rotation he (transpose e z),rotation_transpose he]

theorem norm_rotation (he : dot e e = 1) : ‖rotation e‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  exact (norm_le_radius _).trans ((radius_rotation he z).le.trans (radius_le_twice z))

theorem norm_transpose (he : dot e e = 1) : ‖transpose e‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  exact (norm_le_radius _).trans ((radius_transpose he z).le.trans (radius_le_twice z))

/-- The residual after subtracting the physical linear part. -/
def scaled (δ : ℝ) (e : Point) (M : Mat) (U : Point → Point) (z : Point) : Point :=
  (δ⁻¹ • transpose e) (U ((δ • rotation e) z) - M ((δ • rotation e) z))

theorem scaled_frame {T : ℝ} {N : ℝ → Mat} (F : Frame T N)
    (w : ℝ) (u : Velocity) (t : ℝ) :
    scaled (F.δ w t) (F.e t) (N t) (u t) = F.residual w u t := rfl

theorem scaled_smooth (hc : ContDiff ℝ ∞ U) (δ : ℝ) (e : Point) (M : Mat) :
    ContDiff ℝ ∞ (scaled δ e M U) :=
  (δ⁻¹ • transpose e).contDiff.comp ((hc.sub M.contDiff).comp (δ • rotation e).contDiff)

theorem scaled_fderiv (hδ : 0 < δ) (hc : ContDiff ℝ ∞ U) (e : Point) (M : Mat) (z : Point) :
    fderiv ℝ (scaled δ e M U) z =
      (transpose e).comp ((fderiv ℝ U ((δ • rotation e) z) - M).comp (rotation e)) := by
  let L := δ • rotation e
  let B := δ⁻¹ • transpose e
  have h := B.hasFDerivAt.comp z
    ((((hc.differentiable (by simp)) (L z)).hasFDerivAt.sub M.hasFDerivAt).comp z L.hasFDerivAt)
  change fderiv ℝ (B ∘ ((U - ⇑M) ∘ L)) z = _
  rw [h.fderiv]
  apply ContinuousLinearMap.ext
  intro y
  simp only [B,L,ContinuousLinearMap.comp_apply,mat_smul_apply,
    map_smul,smul_inv_smul₀ hδ.ne']

theorem scaled_split (δ : ℝ) (e : Point) (M : Mat) (U V : Point → Point) :
    scaled δ e M (U + V) = scaled δ e M U + scaled δ e 0 V := by
  funext z
  simp only [scaled,Pi.add_apply,show ∀ x : Point, (0 : Mat) x = 0 from fun _ => rfl,sub_zero]
  rw [← map_add]
  congr 1
  abel

private theorem linear_vanish (M : Mat) {n : ℕ} (hn : 2 ≤ n) (x : Point) :
    iteratedFDeriv ℝ n M x = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  apply norm_eq_zero.mp
  change ‖iteratedFDeriv ℝ (m+1+1) M x‖ = 0
  have h : fderiv ℝ M = fun _ => M := funext fun y => M.fderiv
  rw [← norm_iteratedFDeriv_fderiv,h,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]

theorem scaled_iterated (hδ : 0 < δ) (he : dot e e = 1) (hc : ContDiff ℝ ∞ U)
    {n : ℕ} (hn : 2 ≤ n ∨ M = 0) (z : Point) :
    ‖iteratedFDeriv ℝ n (scaled δ e M U) z‖ ≤
      2^(n+1) * (δ^((n : ℝ)-1) * ‖iteratedFDeriv ℝ n U ((δ • rotation e) z)‖) := by
  let L := δ • rotation e
  let B := δ⁻¹ • transpose e
  have hL : ‖L‖ ≤ δ * 2 := by
    rw [show L = δ • rotation e from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (norm_rotation he) hδ.le
  have hB : ‖B‖ ≤ δ⁻¹ * 2 := by
    rw [show B = δ⁻¹ • transpose e from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hδ)]
    exact mul_le_mul_of_nonneg_left (norm_transpose he) (inv_pos.mpr hδ).le
  have hU : ContDiff ℝ ∞ (U - ⇑M) := hc.sub M.contDiff
  have hz : iteratedFDeriv ℝ n (U - ⇑M) (L z) = iteratedFDeriv ℝ n U (L z) := by
    rcases hn with hn | rfl
    · rw [iteratedFDeriv_sub_apply (hc.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt
        (M.contDiff.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt,linear_vanish M hn,sub_zero]
    · simp
  refine (B.norm_iteratedFDeriv_comp_left (hU.comp L.contDiff).contDiffAt
    (by simp)).trans ?_
  rw [L.iteratedFDeriv_comp_right hU z (by simp),hz]
  have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n U (L z)) (fun _ => L)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  refine (mul_le_mul hB (h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hL n) (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.rpow_sub hδ,Real.rpow_natCast,Real.rpow_one,mul_pow,pow_succ]
  unfold L
  ring

/-- Smooth, odd, divergence-free vector fields. -/
structure Solenoidal (U : Point → Point) : Prop where
  smooth : ContDiff ℝ ∞ U
  odd : ∀ x, U (-x) = - U x
  trace : ∀ x, traceless (fderiv ℝ U x)

theorem Solenoidal.zero_at_origin (h : Solenoidal U) : U 0 = 0 := by
  have h₀ := h.odd 0
  rw [neg_zero] at h₀
  exact neg_eq_self.mp h₀.symm

theorem Solenoidal.of_div (hc : ContDiff ℝ ∞ U) (ho : ∀ x, U (-x) = -U x)
    (hd : FourierDeriv.divergence U = 0) : Solenoidal U := by
  refine ⟨hc,ho,fun x => ?_⟩
  have h := (hc.differentiable (by simp) x).hasFDerivAt
  have hz := congrFun hd x
  unfold FourierDeriv.divergence at hz
  rw [h.fst.fderiv,h.snd.fderiv] at hz
  exact hz

theorem Solenoidal.add (h : Solenoidal U) (g : Solenoidal V) : Solenoidal (U + V) := by
  refine ⟨h.smooth.add g.smooth,fun x => by simp [h.odd,g.odd,add_comm],fun x => ?_⟩
  rw [fderiv_add (h.smooth.differentiable (by simp) x) (g.smooth.differentiable (by simp) x)]
  have hu := h.trace x
  have hv := g.trace x
  simp only [traceless,show ∀ (L N : Mat) (x : Point), (L+N) x = L x + N x from fun _ _ _ => rfl,Prod.fst_add,Prod.snd_add] at *
  linarith only [hu,hv]

theorem Solenoidal.sum {S : Finset ℕ} {g : ℕ → Point → Point}
    (h : ∀ j ∈ S, Solenoidal (g j)) : Solenoidal (∑ j ∈ S, g j) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨contDiff_const,fun x => by simp,fun x => by simp [traceless]⟩
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j S)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem Solenoidal.residual (h : Solenoidal U) (hm : traceless M) (hδ : 0 < δ)
    (e : Point) : Solenoidal (scaled δ e M U) := by
  refine ⟨scaled_smooth h.smooth δ e M,fun z => ?_,fun z => ?_⟩
  · simp only [scaled,map_neg,h.odd,map_sub]
    abel
  · rw [scaled_fderiv hδ h.smooth]
    let L := fderiv ℝ U ((δ • rotation e) z)
    have hl : traceless L := h.trace _
    have hh : traceless (L - M) := by
      simp only [traceless,show ∀ (L N : Mat) (x : Point), (L-N) x = L x - N x from fun _ _ _ => rfl,Prod.fst_sub,Prod.snd_sub] at *
      linarith only [hl,hm]
    change (transpose e ((L-M) (rotation e (1,0)))).1 +
      (transpose e ((L-M) (rotation e (0,1)))).2 = 0
    rw [conjugation hh,conjugation hh]
    simp

theorem solenoidal_velocity (ha : 1 < α) (hb : α < 2)
    (hf : SmoothPeriodic f) (he : ∀ x, f (-x) = f x) : Solenoidal (velocity α f) :=
  Solenoidal.of_div (velocity_smooth hb.le hf) (velocity_odd ha hb hf he)
    (FourierDeriv.divergence_free ((velocity_smooth hb.le hf).of_le (by simp))
      (velocity_periodic α f) (velocity_law hb.le hf))

theorem solenoidal_exterior (ha : 1 < α) (hd : 0 < d) (he : dot e e = 1)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ A) (ho : ∀ x, f (-x) = f x) :
    Solenoidal (exteriorVelocity α d (transpose e) f) :=
  Solenoidal.of_div (exterior_smooth ha hd (radius_transpose he) hf hb)
    (exterior_symmetry _ _ _ ho) (exterior_incompressible ha hd (radius_transpose he) hf hb)

end GsqgSingular.OldField
end
