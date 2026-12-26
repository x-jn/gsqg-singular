/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldLateFlux

@[expose] public section

/-!
# Differential of the prepared old forcing

In physical variables the derivative multiplies the perturbation
by minus the first velocity component times the inverse clock rate.
The graph estimates hold after both changes of norm.
-/


noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

open Real Set Filter
open scoped ENNReal Topology ContDiff
namespace GsqgSingular.PreparedOld.Late
open Horizontal Horizontal.VerticalJet
open StripTimes (q q_pos epsilon nextScale)
open PacketBudget (boxSize cap)
open PeriodicYoung (target)
open YoungStrip.Late (Family price)

variable {α C₀ C H ε l lo A : ℝ} {m : ℕ}
open LateGraph (Moving Observation)
open scoped GsqgSingular.LateGraph.Moving
open YoungStrip.Late (plain eval_field)

variable {P : Moving} {u v : Graph P ε C H l m}
    {g : Graph P ε C H l m → Graph P ε C H l m}

theorem Control.derivative (h : Control P ε C H l m g)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (O : Observation (domain ε) m F) (hg : AnalyticAt ℂ g u)
    (hu : ‖plain P.W ε C H l m u‖ < 1/32) :
    HasFDerivAt g (fderiv ℂ g u) u ∧ ‖fderiv ℂ g u‖ ≤ epsilon l ^ 2 ∧
      ∀ v, P.Y O (fderiv ℂ g u v) ≤ epsilon l ^ 2 * (P.Z O).mass v := by
  obtain ⟨D,hD,hd,_,hs,hg'⟩ := h.2
  have hdiff := hg.differentiableAt.hasFDerivAt
  have hh : ‖fderiv ℂ g u‖ ≤ D := by
    refine hdiff.le_of_lip' hD ?_
    filter_upwards [(plain P.W ε C H l m).continuous.norm.continuousAt.eventually
      (gt_mem_nhds hu)] with w hw
    exact hg' w u hw.le hu.le
  refine ⟨hdiff,hh.trans hd,fun v => (P.Y_upper O _).trans ?_⟩
  have hv := ((fderiv ℂ g u).le_of_opNorm_le hh v).trans
    (mul_le_mul_of_nonneg_left (P.Z_compare O v).2 hD)
  refine (mul_le_mul_of_nonneg_left hv (P.yCost_pos _).le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs ((P.Z O).mass_nonneg _)

theorem line_eval (hr : Capped.Hermitian u) (hs : Capped.Hermitian v)
    (r : ℝ) (t : P.Time) (x : ℝ) (y : domain ε) :
    Form.atPoint P ε C H l m x t y (u + (r:ℂ) • v) =
      ((Capped.field u t (x,y) + r * Capped.field v t (x,y) : ℝ) : ℂ) := by
  rw [map_add,map_smul,smul_eq_mul,Form.atPoint,eval_field hr,eval_field hs,
    Complex.ofReal_add,Complex.ofReal_mul]

theorem line_real (hr : Capped.Hermitian u) (hs : Capped.Hermitian v) (r : ℝ) :
    Capped.Hermitian (u + (r:ℂ) • v) := by
  refine (YoungStrip.Late.hermitian_iff _).mpr fun t y j =>
    YoungStrip.atom_conj _ t y (fun x => ?_) j
  have h := line_eval hr hs r t x y
  unfold Form.atPoint at h
  rw [h,Complex.conj_ofReal]

theorem line_value (hr : Capped.Hermitian u) (hs : Capped.Hermitian v)
    (r : ℝ) (t : P.Time) (x : ℝ) (y : domain ε) :
    Capped.field (u + (r:ℂ) • v) t (x,y) =
      Capped.field u t (x,y) + r * Capped.field v t (x,y) := by
  apply Complex.ofReal_injective
  rw [← eval_field (line_real hr hs r)]
  exact line_eval hr hs r t x y

theorem Represents.derivative {R : P.Time → Input α C₀ l} {L U : P.Time → ℝ}
    (h : Represents P ε C H l m R L U g) (hg : AnalyticAt ℂ g u)
    (hu : ‖plain P.W ε C H l m u‖ < 1/32)
    (hr : Capped.Hermitian u) (hs : Capped.Hermitian v)
    (hΞ : 0 < cutoff α C C₀ l) (t : P.Time) (ht : 0 < L t) (x : ℝ) (y : domain ε) :
    Form.atPoint P ε C H l m x t y (fderiv ℂ g u v) =
      ((U t * (-(speed C H (L t) (R t) (x/L t,y.val + Capped.field u t (x,y))).1 *
        Capped.field v t (x,y)) : ℝ) : ℂ) := by
  let J := Form.atPoint P ε C H l m x t y
  let a := fun r : ℂ => u + r • v
  have ha : a 0 = u := by simp [a]
  have da : HasDerivAt a v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add u)
  have hd : HasDerivAt (fun r : ℂ => J (g (a r))) (J (fderiv ℂ g u v)) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact J.hasFDerivAt.comp_hasDerivAt 0
      (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 da ha.symm)
  let φ := stream C H (L t) (R t)
  let b := fun r : ℝ => y.val + (Capped.field u t (x,y) + r * Capped.field v t (x,y))
  have hb : b 0 = y.val + Capped.field u t (x,y) := by simp [b]
  have db : HasDerivAt b (Capped.field v t (x,y)) 0 := by
    simpa only [one_mul] using ((((hasDerivAt_id' (0:ℝ)).mul_const
      (Capped.field v t (x,y))).const_add (Capped.field u t (x,y))).const_add y.val)
  have hφ : ContDiff ℝ ∞ φ := plane_smooth hΞ (div_pos ht (PacketBudget.cells_pos H l)) _ _
  have dp : HasDerivAt (fun s => φ (x/L t,s)) (pD true φ (x/L t,b 0)) (b 0) :=
    hasDerivAt_pD_one hφ (x/L t,b 0)
  have dφ : HasDerivAt (fun r => φ (x/L t,b r))
      (pD true φ (x/L t,b 0) * Capped.field v t (x,y)) 0 :=
    dp.comp 0 db
  have d := ((dφ.sub_const (φ (x/L t,0))).const_mul (U t)).ofReal_comp
  rw [hb] at d
  change J (fderiv ℂ g u v) =
    ((U t * (- -pD true φ (x/L t,y.val + Capped.field u t (x,y)) *
      Capped.field v t (x,y)) : ℝ) : ℂ)
  rw [neg_neg]
  refine hd.comp_ofReal.unique (d.congr_of_eventuallyEq ?_)
  have hc : Continuous fun r : ℝ => ‖plain P.W ε C H l m (a r)‖ := by
    unfold a
    fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (show ‖plain P.W ε C H l m (a ((0:ℝ):ℂ))‖ < 1/32 by simpa only
      [Complex.ofReal_zero,ha] using hu))] with r hs'
  exact (h (a r) hs'.le (line_real hr hs r) t x y).trans (by
    unfold a b φ
    rw [line_value hr hs])

/-- Identification of the differential with that of the original
stream function, with a pointwise relative error in the direction. -/
theorem graph_derivative (ha : 1 < α) (hu' : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ l : ℝ in atTop, ∀ {P : Moving} {ε : ℝ} {m : ℕ}
      {R : P.Time → Input α C₀ l} {L U : P.Time → ℝ}
      {g : Graph P ε C H l m → Graph P ε C H l m},
      Represents P ε C H l m R L U g → ε ≤ 1/10 →
      ∀ u v, AnalyticAt ℂ g u → ‖plain P.W ε C H l m u‖ < 1/32 →
      Capped.Hermitian u → Capped.Hermitian v →
      ∀ t : P.Time, 0 < L t → L t ≤ exp ((2*H+1)*l) →
      ∀ F : Point → Point, EqOn (Causal.Exterior.coord (R t) []) F
        (Causal.Exterior.box (boxSize α l)) →
      ∀ x : ℝ, |x / L t| ≤ boxSize α l → ∀ y : domain ε,
      ‖Form.atPoint P ε C H l m x t y (fderiv ℂ g u v) -
        ((U t * (-(F (x/L t,y.val + Capped.field u t (x,y))).1 *
          Capped.field v t (x,y)) : ℝ) : ℂ)‖ ≤
        |U t| * exp (-100000*PacketBudget.mass C l) * |Capped.field v t (x,y)| := by
  filter_upwards [field_approx ha hu' hH hC hC₀ 0,
    scale_choice ha hu' hH hC (zero_lt_one.trans_le (const_ge hC₀)) 0]
    with l he hc P ε m R L U g hg hε u v hd hu hr hs t ht hmax F hf x hx y
  let z : Point := (x/L t,y.val + Capped.field u t (x,y))
  have hx' : |z.1| ≤ boxSize α l := hx
  have hy : |z.2| ≤ 2 := in_chart hε hu.le hr t x y
  have hz : z ∈ Causal.Exterior.box (boxSize α l) :=
    Causal.Exterior.mem_box_iff.mpr ⟨by linarith [hc.1],by linarith [hc.1]⟩
  have hh := he (R t) (L t) ht hmax [] le_rfl z hx' hy
  rw [hf hz] at hh
  have hu₀ : |(speed C H (L t) (R t) z).1 - (F z).1| ≤
      exp (-100000*PacketBudget.mass C l) :=
    (Real.norm_eq_abs _).symm.le.trans ((norm_fst_le _).trans hh)
  rw [hg.derivative hd hu hr hs hc.2.2.1.pos t ht,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,← mul_sub,← sub_mul,neg_sub_neg,
    abs_mul,abs_mul,abs_sub_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu₀ (abs_nonneg _)) (abs_nonneg _)

end GsqgSingular.PreparedOld.Late
