/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowCentre
public import GsqgSingular.OldFlowMargins
public import GsqgSingular.LaterStretch

@[expose] public section

/-!
# Frame estimates needed in both the propagator and the path proof

The first case is deduced from the first strip scalar estimate. The
successor case uses the previous membership and the input of one
transition. All bounds are in physical time.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Stretch TimeChange StretchClock
set_option maxRecDepth 4096

variable {a T S H K f l c₀ β Q c C K₀ κ f₀ f₁ : ℝ}
  {M D A R : ℝ → Mat} {ν s : ℝ → ℝ}

structure FrameBounds (F : Frame T M) (G : Frame T D) (a l Q C f K : ℝ)
    (s ν : ℝ → ℝ) : Prop where
  entry : a ∈ Icc 0 T
  clock : LateClock a T l⁻¹ f K s ν
  old : ContinuousOn M (Icc 0 T)
  new : ContinuousOn D (Icc 0 T)
  ratio : ∀ v u, 0 ≤ v → v ≤ u → u ≤ T → F.g v ≤ 2*F.g u
  half : ∀ v ∈ Icc 0 T, F.g v / 2 ≤ G.g v
  height : ∀ v ∈ Icc 0 T, F.g v ≤ oldStretch C l
  size : ∀ v ∈ Icc 0 T, ‖M v‖ ≤ C*Q^3
  close : ∀ v ∈ Icc 0 a, ‖relative F G v-(1,0)‖ ≤ 1/2
  slope : ∀ v ∈ Icc a T, 0 < (relative F G v).1 ∧
    -((l⁻¹)^350) ≤ (relative F G v).2/(relative F G v).1
  speed : ∀ v ∈ Icc a T, 0 < ν v
  old_late : ∀ v ∈ Icc a T, 4*‖M v‖ ≤ ν v*(l⁻¹)^400
  speed_upper : ∀ v ∈ Icc 0 T, |ν v| ≤ 4*Q^3
  speed_lower : ∀ v ∈ Icc a T, 1/2 ≤ ν v

theorem FrameBounds.delta {F : Frame T M} {G : Frame T D} {x y r : ℝ}
    (h : FrameBounds F G a l Q C f K s ν)
    (hx : 0 < x) (hy : 0 < y) (hsep : 2*y/x ≤ separation l) (hr : r ∈ Icc 0 T) :
    G.δ y r / F.δ x r ≤ separation l := by
  have he := F.positive r hr
  have hg := G.positive r hr
  refine le_trans ?_ hsep
  unfold Frame.δ
  field_simp
  linarith only [h.half r hr]

theorem first_bounds (G : Frame (FirstStretch.time l) D)
    (h : FirstStretch.Solved G c C K₀ κ f₀ f₁)
    (hd : ContinuousOn D (Icc 0 (FirstStretch.time l)))
    (hl : 1 ≤ l) (hq : 1 ≤ Q) (hf : 0 < f) (hk₀ : 1 ≤ K) (hk : 1 ≤ K*f)
    {J₀ : ℝ} (hj : 0 ≤ J₀) :
    FrameBounds (FirstStretch.trivialFrame (FirstStretch.time l)) G 0 l Q J₀ f K
      (fun r => r-FirstStretch.time l) (fun _ => 1) := by
  obtain ⟨hx,hy⟩ := first_centre G h
  have ht := first_clock hl hf hk₀ hk
  have hl' := zero_lt_one.trans_le hl
  refine ⟨⟨le_rfl,ht.time⟩,ht,continuousOn_const,hd,fun _ _ _ _ _ => ?_,?_,?_,?_,hx,hy,
    fun _ _ => one_pos,?_,?_,fun _ _ => by norm_num⟩
  · change (1:ℝ) ≤ 2*1
    norm_num
  · intro v hv
    have hr := FirstStretch.solve_ratio G h le_rfl hv.1 hv.2
    rw [G.g_zero] at hr
    have hp := (G.positive v hv).le
    have hs := pow_le_one₀ (inv_nonneg.mpr hl'.le) (inv_le_one_of_one_le₀ hl) (n := 10)
    change (1:ℝ)/2 ≤ _
    linarith only [hr,mul_le_mul_of_nonneg_right hs hp]
  · intro _ _
    change 1 ≤ 2 * exp (J₀ * l^(4/5 : ℝ))
    linarith only [one_le_exp_iff.mpr (mul_nonneg hj (rpow_nonneg hl'.le (4/5 : ℝ)))]
  · intro _ _
    simp only [Pi.zero_apply,norm_zero]
    positivity
  · intro _ _
    simp only [Pi.zero_apply,norm_zero,mul_zero]
    positivity
  · intro _ _
    rw [abs_one]
    linarith only [one_le_pow₀ hq (n := 3)]

theorem first_bounds_eventually (hc : 0 < c) (hC : 0 < C) (hf₀ : 0 < f₀) (hf₁ : 0 < f₁)
    (hk₀ : 1 ≤ K) (hk : 1 ≤ K*f₀) {J₀ : ℝ} (hj : 0 ≤ J₀) :
    ∀ᶠ l : ℝ in atTop, ∀ Q f τ : ℝ, 1 ≤ Q → f ∈ Icc f₀ f₁ → ∀ A R : ℝ → Mat,
      FirstStretch.Data c C f τ l A R → ∀ G : Frame (FirstStretch.time l) (A+R),
        FrameBounds (FirstStretch.trivialFrame (FirstStretch.time l)) G 0 l Q J₀ f K
          (fun r => r-FirstStretch.time l) (fun _ => 1) := by
  obtain ⟨K',κ',_,_,hstretch⟩ := scalar_stretching hc hC hf₀ hf₁
  filter_upwards [eventually_ge_atTop 1,FirstStretch.error_small,
    hstretch 1 zero_lt_one le_rfl] with l hl he hs
  intro Q f τ hq hf A R d G
  exact first_bounds G (hs f (FirstStretch.start l) hf.1 hf.2 (Or.inl rfl) _ _ _ (d.problem he G))
    d.cont hl hq (hf₀.trans_le hf.1) hk₀
    (hk.trans (mul_le_mul_of_nonneg_left hf.1 (zero_le_one.trans hk₀))) hj

variable {α τ cA CA lo hi L P p : ℝ} {b : ℝ → ℝ} {F : Frame T M}

theorem clock_speed_lower (h : Ready a T S (Q*P) ν) (hQ : 1 ≤ Q) (hP : 1 ≤ P) :
    ∀ v ∈ Icc (entry a T S ν) T, 1/2 ≤ ν v := by
  intro v hv
  obtain ⟨hs,he⟩ := h.after hv
  have hn := (h.inv.speed _ hs).1
  rw [he] at hn
  linarith only [hn,one_le_mul_of_one_le_of_one_le hQ hP]

theorem old_late_size (h : Ready a T S (Q*P) ν)
    (d : StretchClock.Strip T Q L S β cA CA f ν A R)
    (ht : StretchClock.Sizes L Q C β) (hP : 1 ≤ P)
    (hm : ∀ r ∈ Icc 0 T, ‖M r‖ ≤ C*P) :
    ∀ v ∈ Icc (entry a T S ν) T, 4*‖M v‖ ≤ ν v * (L⁻¹)^400 := by
  intro v hv
  obtain ⟨hs,he⟩ := h.after hv
  have hd := (h.late d ht hP hm).budget _ hs
  have hn := (h.inv.speed _ hs).1
  rw [he] at hd hn
  have hpos : 0 < FirstStretch.error L := exp_pos _
  linarith only [hd,hpos,mul_le_mul_of_nonneg_right hn (show 0 ≤ (L⁻¹)^400 by positivity)]

theorem previous_height (h : LaterStretch.Member c C τ l P p F b)
    (hp : p ≤ 2) (hl : 0 < l) (he : L = l ^ (5/4:ℝ)) :
    ∀ v ∈ Icc 0 T, F.g v ≤ oldStretch C L := by
  intro v hv
  have ht := (F.positive T (right_mem_Icc.mpr (hv.1.trans hv.2))).le
  have hr := (h.ratio v T hv.1 hv.2 le_rfl).trans (mul_le_mul_of_nonneg_right hp ht)
  rw [oldStretch,he,← rpow_mul hl.le,show (5/4:ℝ)*(4/5) = 1 by norm_num,rpow_one]
  exact hr.trans (mul_le_mul_of_nonneg_left h.grow.2 (by norm_num))

/-- The numerical step and the already constructed physical clock are
the hypotheses of the existing frame-chain transition. -/
theorem successor_bounds
    (st : LaterStretch.Step α τ c₀ β cA CA lo hi f L Q l P p T c C K₀ κ)
    (old : LaterStretch.Member c C τ l P p F b)
    (d : LaterStretch.Input T Q L (FirstScale.duration c₀ f L) β cA CA f τ (Q*P)
      (TimeChange.speed α (Q*P) T F.g) A R)
    (h : Ready a T (FirstScale.duration c₀ f L) (Q*P) (TimeChange.speed α (Q*P) T F.g))
    (he : L = l^(5/4:ℝ)) (hk₀ : 1 ≤ K) (hk : 1 ≤ K*lo)
    (G : Frame T (EarlyStretch.update F (TimeChange.speed α (Q*P) T F.g) A R)) :
    let v := TimeChange.speed α (Q*P) T F.g
    FrameBounds F G (entry a T (FirstScale.duration c₀ f L) v) L Q C f K (clock T v) v := by
  intro v
  have hL : 1 ≤ L := by linarith only [st.base.large]
  have hν : ContinuousOn v (Icc 0 T) :=
    continuousOn_const.mul (((show ContinuousOn F.g (Icc 0 T) from
      fun z hz => (F.dg z hz).continuousWithinAt).div_const _).rpow_const
        (fun _ _ => Or.inr st.alpha.le))
  have hearly := h.early d.toStrip st.base (st.data old) st.alpha st.alpha_hi
    (st.past old) old.size
  have hlate := StretchClock.assemble h d.toStrip st.base (st.data old) st.alpha st.alpha_hi
    (st.past old) old.size st.common.unif st.threshold st.c₀_hi st.lo_pos st.frequency rfl G
  have hhalf := (EarlyStretch.transfer F G hearly h.inv hlate st.base.large st.base.scale
    st.prod.1 old.ratio).2
  have hd := (LaterStretch.input_cont F old.cont hν d.Acont).add d.Rcont
  have ht := late_clock h hν hL st.c₀_hi (st.lo_pos.trans_le st.frequency.1) hk₀
    (hk.trans (mul_le_mul_of_nonneg_left st.frequency.1 (zero_le_one.trans hk₀)))
  refine ⟨h.entry_mem,ht,old.cont,hd,st.past old,hhalf,
    previous_height old st.prod.2 (by linarith only [st.l_ge]) he,?_,
    early_centre G hearly,late_centre G h hlate,?_,
    old_late_size h d.toStrip st.base st.P_ge old.size,
    fun z hz => (global_speed F h.scale st.alpha st.alpha_hi (st.past old) hz).trans
      (mul_le_mul_of_nonneg_left st.P_le (by norm_num)),
    clock_speed_lower h (hL.trans st.base.scale) st.P_ge⟩
  · intro z hz
    have hq := hL.trans st.base.scale
    have hp := (le_mul_of_one_le_left (zero_le_one.trans st.P_ge) hq).trans st.P_le
    exact (old.size _ hz).trans (mul_le_mul_of_nonneg_left hp
      (zero_le_one.trans st.common.high))
  · intro z hz
    exact h.ext.pos z (Icc_subset_Icc_left h.entry_mem.1 hz)

end GsqgSingular.OldFlow
end
