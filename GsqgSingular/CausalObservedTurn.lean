/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedAxisChain
public import GsqgSingular.OldFieldSetup

@[expose] public section

/-!
# Sharp turns of the observed axes

Both sides of the turn estimate concern the same trial and the same
matrix differential. Thus the angle estimate survives recovery without
a further consistency argument.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame EarlyStretch FirstStretch LaterStretch TimeChange StripTimes
open OldField (norm_rotation norm_transpose)
variable {α β T Q P a t f hi lo K κ S τ c₀ c C cA CA l L p ε : ℝ}
  {M N A R : ℝ → Mat} {F : Frame T M} {b v : ℝ → ℝ} {u e : Point}

theorem unit_diff (hu : dot u u = 1) (hp : 0 < u.1) :
    ‖u - (1,0)‖ ≤ |u.2| := by
  have hx : |u.1| ≤ 1 := (norm_fst_le _).trans (unit_norm hu)
  have hh : u.1 ≤ 1 := (le_abs_self _).trans hx
  have h : |u.1 - 1| ≤ |u.2| := by
    rw [← sq_le_sq]
    unfold dot at hu
    linarith only [hu,mul_nonneg hp.le (sub_nonneg.mpr hh)]
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs] using
    (max_le h le_rfl)

theorem normalize (F : Frame T M) (G : Frame T N)
    (ht : t ∈ Icc 0 T) (hp : 0 < (Stretch.relative F G t).1) :
    let u := transpose (F.e t) (G.e t)
    0 < u.1 ∧ dot u u = 1 ∧
      (Stretch.relative F G t).2 / (Stretch.relative F G t).1 = u.2/u.1 ∧
      ‖G.e t-F.e t‖ ≤ 2*|u.2| ∧ |u.2| ≤ 2*‖G.e t-F.e t‖ := by
  intro u
  let a := (F.g t)⁻¹*G.g t
  have ha : 0 < a := mul_pos (inv_pos.mpr (F.positive _ ht)) (G.positive _ ht)
  have he : Stretch.relative F G t = a • u := by
    rw [Stretch.relative,map_smul,← mul_smul]
  rw [he,Prod.smul_fst,smul_eq_mul] at hp
  have hx := pos_of_mul_pos_right hp ha.le
  have hu : dot u u = 1 := (Stretch.transpose_dot (F.unit _ ht) _ _).trans (G.unit _ ht)
  have h₁ : rotation (F.e t) (1,0) = F.e t := by simp [rotation_apply]
  have h₂ : transpose (F.e t) (F.e t) = (1,0) := by
    simpa only [h₁] using transpose_rotation (F.unit _ ht) (1,0)
  refine ⟨hx,hu,?_,?_,?_⟩
  · rw [he,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ ha.ne']
  · have h := ((rotation (F.e t)).le_opNorm (u - (1,0))).trans
      (mul_le_mul (norm_rotation (F.unit _ ht)) (unit_diff hu hx) (norm_nonneg _) (by norm_num))
    rw [map_sub,show rotation (F.e t) u = G.e t from rotation_transpose (F.unit _ ht) _,h₁] at h
    exact h
  have h := (norm_snd_le _).trans (((transpose (F.e t)).le_opNorm (G.e t - F.e t)).trans
    (mul_le_mul_of_nonneg_right (norm_transpose (F.unit _ ht)) (norm_nonneg _)))
  rw [map_sub,h₂,Prod.snd_sub,sub_zero] at h
  exact h

theorem upper (F : Frame T M) (G : Frame T N) (ht : t ∈ Icc 0 T)
    (hp : 0 < (Stretch.relative F G t).1)
    (hz : |(Stretch.relative F G t).2/(Stretch.relative F G t).1| ≤ ε) :
    ‖G.e t-F.e t‖ ≤ 2*ε :=
  (normalize F G ht hp).2.2.2.1.trans
    (mul_le_mul_of_nonneg_left (relative_axis F G ht hp hz) (by norm_num))

theorem lower (F : Frame T M) (G : Frame T N) (ht : t ∈ Icc 0 T)
    (hp : 0 < (Stretch.relative F G t).1) (he : 0 < ε) (he' : ε ≤ 1)
    (hz : ε ≤ (Stretch.relative F G t).2/(Stretch.relative F G t).1) :
    ε/4 ≤ ‖G.e t-F.e t‖ := by
  let u := transpose (F.e t) (G.e t)
  obtain ⟨hx,hu,hs,_,hd⟩ := normalize F G ht hp
  rw [hs,le_div_iff₀ hx] at hz
  have h : ε/2 ≤ |u.2| := by
    rcases le_total (1/2) u.1 with h₁|h₁
    · exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h₁ he.le] :
        ε/2 ≤ ε*u.1) (hz.trans (le_abs_self _))
    apply le_trans (show ε/2 ≤ 1/2 by linarith)
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    change u.1*u.1 + u.2*u.2 = 1 at hu
    linarith only [hu,mul_le_mul h₁ h₁ hx.le (by norm_num)]
  exact le_trans (by linarith only [h] : ε/4 ≤ |u.2|/2)
    (by linarith only [hd])

theorem early (F : Frame T M) (G : Frame T N) (ht : t ∈ Icc 0 T)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) (hd : ‖Stretch.relative F G t - (1,0)‖ ≤ ε) :
    ‖G.e t - F.e t‖ ≤ 4*ε := by
  have hx := (early_length hd).1
  have hy : |(Stretch.relative F G t).2| ≤ ε := by simpa using (norm_snd_le _).trans hd
  have hp : 1/2 ≤ (Stretch.relative F G t).1 := by linarith
  have hz : 0 < (Stretch.relative F G t).1 := by linarith
  rw [show 4*ε = 2*(2*ε) by ring]
  apply upper F G ht hz
  rw [abs_div,abs_of_pos hz,div_le_iff₀ hz]
  linarith only [hy,mul_le_mul_of_nonneg_left hp he]

theorem early_log (F : Frame T M) (G : Frame T N) (ht : t ∈ Icc 0 T)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) (hd : ‖Stretch.relative F G t - (1,0)‖ ≤ ε) :
    |Real.log (G.g t) - Real.log (F.g t)| ≤ 2*ε := by
  let v := Stretch.length (Stretch.relative F G t).1 (Stretch.relative F G t).2
  have h₁ : 1-ε ≤ v := (early_length hd).2.1
  have h₂ : v ≤ 1+2*ε := (early_length hd).2.2
  have hp : 0 < v := by linarith
  have h₃ : v⁻¹ ≤ 1+2*ε := by
    apply (inv_le_iff_one_le_mul₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+2*ε by positivity)]
  have h₄ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₄
  have heq : G.g t = F.g t * v := Stretch.relative_length F G ht
  rw [heq,Real.log_mul (F.positive t ht).ne' hp.ne',add_sub_cancel_left]
  exact abs_le.mpr ⟨by linarith only [h₃,h₄],by linarith only [h₂,Real.log_le_sub_one_of_pos hp]⟩

def Bounds (K κ T L : ℝ) (x y : ℝ → Point) : Prop :=
  (∀ t ∈ Icc 0 T, ‖y t-x t‖ ≤ K*(L⁻¹)^39) ∧
  κ*(L⁻¹)^39 ≤ ‖y T-x T‖

set_option maxHeartbeats 1000000 in
theorem ready (hlo : 0 < lo) (hf : f ∈ Icc lo hi) (ha : 0 < α) (hu : α < 2)
    (hu' : Uniform cA CA K κ lo hi) (hl : Threshold cA CA K κ lo hi c₀ L)
    (hc₀ : c₀ ≤ 1) (r : StretchClock.Sizes L Q C β)
    (ho : LaterStretch.Member c C τ l P p F b)
    (hd : TimeChange.Data T P c C τ l L Q F b) (hp : p ≤ 2)
    (h : StretchClock.Ready a T (FirstScale.duration c₀ f L) (Q*P)
      (TimeChange.speed α (Q*P) T F.g))
    (d : Input T Q L (FirstScale.duration c₀ f L) β cA CA f τ (Q*P)
      (TimeChange.speed α (Q*P) T F.g) A R)
    (G : Frame T (update F (TimeChange.speed α (Q*P) T F.g) A R)) :
    Bounds (4*K) (κ/4) T L F.e G.e ∧
    ∀ t ∈ Icc 0 T, 2 * FirstScale.duration c₀ f L / (Q*P) ≤ T-t →
      ‖G.e t-F.e t‖ ≤ 8*(Q⁻¹)^480 ∧ |Real.log (G.g t)-Real.log (F.g t)| ≤ (L⁻¹)^39 := by
  have hv : ∀ r s, 0 ≤ r → r ≤ s → s ≤ T → F.g r ≤ 2*F.g s :=
    fun _ w h₁ h₂ h₃ => (ho.ratio _ _ h₁ h₂ h₃).trans
      (mul_le_mul_of_nonneg_right hp (F.positive w ⟨h₁.trans h₂,h₃⟩).le)
  have hm := StretchClock.assemble h d.toStrip r hd ha hu hv ho.size hu' hl hc₀ hlo hf rfl G
  have hL : 1 ≤ L := by linarith [r.large]
  have hLp := zero_lt_one.trans_le hL
  have hqq := hLp.trans_le r.scale
  constructor
  case right =>
    intro t ht he
    have hel := (h.elapsed (left_mem_Icc.mpr h.inv.origin)).2
    rw [neg_neg] at hel
    have he' := h.early d.toStrip r hd ha hu hv ho.size
    have hclose := he'.close G t ⟨ht.1,by
      unfold StretchClock.entry
      linarith only [hel,he]⟩
    obtain ⟨he₁,he₂⟩ := entry_budget (r.large.trans r.scale) hLp r.scale
    refine ⟨(early F G ht (by positivity) he₁ hclose).trans_eq (by ring),?_⟩
    refine (early_log F G ht (by positivity) he₁ hclose).trans ?_
    exact (by linarith only [he₂] : 2*(2*(Q⁻¹)^480) ≤ (L⁻¹)^400).trans
      (pow_le_pow_of_le_one (inv_pos.mpr hLp).le (inv_le_one_of_one_le₀ hL) (by norm_num))
  constructor
  · intro t ht
    rcases le_total t (StretchClock.entry a T (FirstScale.duration c₀ f L)
      (TimeChange.speed α (Q*P) T F.g)) with he|he
    · have hE := h.early d.toStrip r hd ha hu hv ho.size
      obtain ⟨he₁,he₂⟩ := entry_budget (r.large.trans r.scale) hLp r.scale
      refine (early F G ht (by positivity) he₁ (hE.close G t ⟨ht.1,he⟩)).trans ?_
      have hk : 1 ≤ K := hu'.Klarge
      have hv₁ := pow_le_pow_of_le_one (inv_pos.mpr hLp).le (inv_le_one_of_one_le₀ hL)
        (show 39 ≤ 400 by norm_num)
      linarith only [he₂,hv₁,mul_le_mul_of_nonneg_right hk
        (show 0 ≤ (L⁻¹)^39 by positivity),show 0 ≤ (L⁻¹)^39 by positivity]
    obtain ⟨hs,hb⟩ := h.after ⟨he,ht.2⟩
    have h₁ := Stretch.Late.positive hm _ hs
    have h₂ := Stretch.Late.abs_slope hm _ hs
    rw [hb] at h₁ h₂
    exact (upper F G ht h₁ h₂).trans_eq (by ring)
  have h₁ := Stretch.Late.positive hm 0 (right_mem_Icc.mpr h.inv.origin)
  have hw : 0 < Stretch.window hi := hu'.upos
  have h₂ := Stretch.Late.terminal hm 0 (right_mem_Icc.mpr (sub_le_self _ (by positivity)))
  rw [h.inv.finish] at h₁ h₂
  have hk := hu'.κpos
  rw [show κ/4*(L⁻¹)^39 = κ*(L⁻¹)^39/4 by ring]
  exact lower F G (right_mem_Icc.mpr h.ext.start) h₁ (by positivity)
    ((mul_le_of_le_one_left (by positivity) hu'.κle).trans
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL))) h₂

def Trans (α τ c₀ β cA CA lo hi c C K κ l : ℝ) : Prop :=
  let L := nextScale l
  let Q := q l
  ∀ f ∈ Icc lo hi, ∀ T P p : ℝ, 1 ≤ P → Q*P ≤ Q^3 →
  T ≤ L^40 → τ*l^40/P ≤ T → p ≤ 2 →
  ∀ {M : ℝ → Mat} (F : Frame T M) (b : ℝ → ℝ), LaterStretch.Member c C τ l P p F b →
  ∀ A R : ℝ → Mat,
    let ν := TimeChange.speed α (Q*P) T F.g
    Input T Q L (FirstScale.duration c₀ f L) β cA CA f τ (Q*P) ν A R →
    ∀ G : Frame T (update F ν A R), Bounds K κ T L F.e G.e ∧
      ∀ t ∈ Icc 0 T, 2 * FirstScale.duration c₀ f L / (Q*P) ≤ T-t →
        ‖G.e t-F.e t‖ ≤ 8*(Q⁻¹)^480 ∧ |Real.log (G.g t)-Real.log (F.g t)| ≤ (L⁻¹)^39

set_option maxHeartbeats 1000000 in
theorem later (hcA : 0 < cA) (hCA : 0 < CA) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hβ : 0 ≤ β) (hc : 0 < c) (hC : 1 ≤ C)
    (ha : 0 < α) (hu : α < 2) (hτ : 0 < τ) (hτ' : τ ≤ Stretch.window hi)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ᶠ l in atTop, Trans α τ c₀ β cA CA lo hi c C K κ l := by
  have hhi := hlo.trans_le hlh
  have hw : 0 < Stretch.window hi := by unfold Stretch.window; positivity
  obtain ⟨K,κ,hk⟩ := Stretch.choose_constants hcA hCA hw
    (show 0 < max 1 (1/lo) by positivity) (Real.exp_pos (-1))
  have hK := zero_lt_one.trans_le hk.Klarge
  have hκ := hk.κpos
  refine ⟨4*K,κ/4,by positivity,by positivity,?_⟩
  have hsize := StretchClock.sizes_eventually C hβ
  have he := st_t ha hu hc hC hlo hlh hτ hc₀
  have hq := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_q
  have ht : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 2,hsize,he,hq.eventually (gt_mem_nhds hlo),
    ht.eventually (large_scales hk hc₀)]
    with l hl r he hq' hth
  intro f hf T P p hp hq₁ hT hs hprod M F b old A R ν d
  have hd := old.data hp hq₁ hT hs (hprod.trans hl)
  obtain ⟨a,ha',_,_,_,_,_,hLate⟩ := (he f hf T P F b hd).joining
  have hat := (sub_nonneg.mpr hs).trans ha'.1.le
  have hH := mul_pos (q_pos l) (zero_lt_one.trans_le hp)
  have hS : 0 ≤ FirstScale.duration c₀ f (nextScale l) := le_trans (by positivity :
    0 ≤ τ*(nextScale l)^40) (StretchClock.duration_window (inv_pos.mp hth.small.pos)
      hth.duration (hlo.trans_le hf.1) hf.2 hτ.le hτ')
  have hQ : q l ^ (-(1/2):ℝ) ≤ f :=
    le_trans (show q l ^ (-(1/2):ℝ) < lo from hq').le hf.1
  have hr := StretchClock.ready F hLate hat hS hH ha hu (hlo.trans_le hf.1) hQ
  exact ready hlo hf ha hu hk hth hc₀' r old hd hprod hr d

theorem seed (hcA : 0 < cA) (hCA : 0 < CA) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ᶠ L : ℝ in atTop, ∀ f τ : ℝ, f ∈ Icc lo hi →
      ∀ B R : ℝ → Mat, FirstStretch.Data cA CA f τ L B R →
      ∀ G : Frame (time L) (B+R), Bounds K κ (time L) L (fun _ => (1,0)) G.e := by
  obtain ⟨K,κ,hK,hκ,hst⟩ := Stretch.scalar_stretching hcA hCA hlo (hlo.trans_le hlh)
  have hKp := zero_lt_one.trans_le hK
  refine ⟨4*K,(min κ 1)/4,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1, error_small, hst 1 zero_lt_one le_rfl]
    with L hL he hs
  intro f τ hf B R d G
  have h := hs f (FirstStretch.start L) hf.1 hf.2 (Or.inl rfl) _ _ _ (d.problem he G)
  have hLp := zero_lt_one.trans_le hL
  have ht₀ : 0 ≤ time L := by unfold time; positivity
  let F := trivialFrame (time L)
  have hp (t) (ht : t ∈ full L) : 0 < (Stretch.relative F G t).1 := by
    have h₁ := h.positive _ (FirstStretch.clock ht)
    rw [FirstStretch.x,sub_add_cancel] at h₁
    exact h₁
  constructor
  · intro t ht
    have h₂ := (h.slope _ (FirstStretch.clock ht)).2
    rw [FirstStretch.x,FirstStretch.y,sub_add_cancel] at h₂
    exact (upper F G ht (hp t ht) h₂).trans_eq (by ring)
  have hhi := hlo.trans_le hlh
  have hw : 0 < Stretch.window hi := by unfold Stretch.window; positivity
  have h₂ := h.last 0 (right_mem_Icc.mpr (sub_le_self _ (by positivity)))
  rw [FirstStretch.x,FirstStretch.y,zero_add] at h₂
  rw [show min κ 1/4*(L⁻¹)^39 = min κ 1*(L⁻¹)^39/4 by ring]
  have ht : time L ∈ Icc 0 (time L) := right_mem_Icc.mpr ht₀
  exact lower F G ht (hp _ ht) (by positivity)
    ((mul_le_of_le_one_left (by positivity) (min_le_right _ _)).trans
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL)))
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h₂)

end GsqgSingular.Causal.Observed.Turn
