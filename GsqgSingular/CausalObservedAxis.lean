/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.FrameChain

@[expose] public section

/-!
# A uniform direction for the shear

Work with the vertical component of a unit vector, without choosing a
branch for its angle. One transition costs at most a fixed multiple
of the summable tenth inverse power. The lower shear bound in the
early strip follows by testing both strip estimates at the joining time.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace GsqgSingular.Causal.Observed.Axis

open MovingFrame EarlyStretch FirstStretch LaterStretch TimeChange StripTimes

variable {α β T Q P a t f hi lo K κ S τ c₀ c C cA CA l L p : ℝ}
  {M N A R : ℝ → Mat} {F : Frame T M} {b v : ℝ → ℝ}

theorem vertical (F : Frame T M) (G : Frame T N) (ht : t ∈ Icc 0 T) :
    |(G.e t).2| ≤ |(F.e t).2| + |(transpose (F.e t) (G.e t)).2| := by
  let u := transpose (F.e t) (G.e t)
  have hu : dot u u = 1 := (Stretch.transpose_dot (F.unit _ ht) _ _).trans (G.unit _ ht)
  have h₁ : |u.1| ≤ 1 := (norm_fst_le _).trans (unit_norm hu)
  have h₂ : |(F.e t).1| ≤ 1 := (norm_fst_le _).trans (unit_norm (F.unit _ ht))
  have he : (G.e t).2 = (F.e t).2*u.1 + (F.e t).1*u.2 := by
    have h := congrArg Prod.snd (rotation_transpose (F.unit _ ht) (G.e t)).symm
    rw [rotation_apply] at h
    exact h.trans (add_comm _ _)
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) h₁)
    (mul_le_of_le_one_left (abs_nonneg _) h₂)

theorem early_axis (F : Frame T M) (G : Frame T N)
    (ht : t ∈ Icc 0 T) (hL : 16 ≤ L) (hQ : L ≤ Q)
    (hd : ‖Stretch.relative F G t - (1,0)‖ ≤ 2*(Q⁻¹)^480) :
    |(transpose (F.e t) (G.e t)).2| ≤ (L⁻¹)^10 := by
  obtain ⟨hs,hb⟩ := join_small hL hQ
  have hx := (early_length hd).1
  have hy : |(Stretch.relative F G t).2| ≤ 2*(Q⁻¹)^480 := by
    simpa using (norm_snd_le _).trans hd
  have hp : 1/2 ≤ (Stretch.relative F G t).1 := by linarith
  have hz : 0 < (Stretch.relative F G t).1 := by linarith
  apply relative_axis F G ht hz
  rw [abs_div,abs_of_pos hz,div_le_iff₀ hz]
  exact (hy.trans hs).trans ((by linarith only [show 0 ≤ (L⁻¹)^10 by positivity] :
    (L⁻¹)^10 / 16 ≤ (L⁻¹)^10 * (1/2)).trans
    (mul_le_mul_of_nonneg_left hp (by positivity)))

theorem early_upper (d : Input T Q L S β cA CA f τ (Q*P) v A R)
    (h : StretchClock.Ready a T S (Q*P) v) (hc : 0 < cA)
    (he : Q*(Q⁻¹)^500 ≤ cA/4) (ht : t ∈ Icc 0 T) :
    cA/2 ≤ (A t (0,1)).1 := by
  rcases le_total t (StretchClock.entry a T S v) with hs | hs
  · have h₀ := (d.upper _ h.entry_mem (h.after (left_mem_Icc.mpr h.entry_mem.2)).1).1
    have h₁ := (d.start _ h.entry_mem h.at_entry.le).b
    have h₂ := (d.start _ ht (h.before ⟨ht.1,hs⟩)).b
    change cA ≤ (A (StretchClock.entry a T S v) (0,1)).1 at h₀
    change |(A (StretchClock.entry a T S v) (0,1)).1 - β*1| ≤ _ at h₁
    change |(A t (0,1)).1 - β*1| ≤ _ at h₂
    linarith only [h₀,(abs_le.mp h₁).2,(abs_le.mp h₂).1,he]
  exact (half_le_self hc.le).trans (d.upper _ ht (h.after ⟨hs,ht.2⟩).1).1

/-- The first and later bounds use the same direction in physical coordinates. -/
def Control (cA CA β K L : ℝ) (A : ℝ → Mat) (x y : ℝ → Point) (t : ℝ) : Prop :=
  |(y t).2| ≤ |(x t).2| + 2*K*(L⁻¹)^10 ∧
  cA/2 ≤ (A t (0,1)).1 ∧ ‖A t‖ ≤ 2*(CA+2+β)

set_option maxHeartbeats 1000000 in
theorem ready (hcA : 0 < cA) (hCA : 0 < CA) (hlo : 0 < lo)
    (hf : f ∈ Icc lo hi) (ha : 0 < α) (hu : α < 2)
    (hu' : Uniform cA CA K κ lo hi) (hl : Threshold cA CA K κ lo hi c₀ L)
    (hc₀ : c₀ ≤ 1) (r : StretchClock.Sizes L Q C β)
    (herr : Q*(Q⁻¹)^500 ≤ cA/4)
    (ho : LaterStretch.Member c C τ l P p F b)
    (hd : TimeChange.Data T P c C τ l L Q F b) (hp : p ≤ 2)
    (h : StretchClock.Ready a T (FirstScale.duration c₀ f L) (Q*P)
      (TimeChange.speed α (Q*P) T F.g))
    (d : Input T Q L (FirstScale.duration c₀ f L) β cA CA f τ (Q*P)
      (TimeChange.speed α (Q*P) T F.g) A R)
    (G : Frame T (update F (TimeChange.speed α (Q*P) T F.g) A R)) (ht : t ∈ Icc 0 T) :
    Control cA CA β K L A F.e G.e t := by
  have hv : ∀ r s, 0 ≤ r → r ≤ s → s ≤ T → F.g r ≤ 2*F.g s :=
    fun _ w h₁ h₂ h₃ => (ho.ratio _ _ h₁ h₂ h₃).trans
      (mul_le_mul_of_nonneg_right hp (F.positive w ⟨h₁.trans h₂,h₃⟩).le)
  have hL : 1 ≤ L := by linarith [r.large]
  refine ⟨(vertical F G ht).trans (add_le_add le_rfl ?_),early_upper d h hcA herr ht,
    d.norm hcA hCA (hlo.trans_le hf.1) hL r.beta.1 (hL.trans r.scale) h.ext ht⟩
  rcases le_total t (StretchClock.entry a T (FirstScale.duration c₀ f L)
    (TimeChange.speed α (Q*P) T F.g)) with he|he
  · have hE := h.early d.toStrip r hd ha hu hv ho.size
    apply (early_axis F G ht r.large r.scale (hE.close G t ⟨ht.1,he⟩)).trans
    exact le_mul_of_one_le_left (by positivity) (by linarith [hu'.Klarge])
  have hm := StretchClock.assemble h d.toStrip r hd ha hu hv ho.size hu' hl hc₀ hlo hf rfl G
  obtain ⟨hs,hb⟩ := h.after ⟨he,ht.2⟩
  have h₁ := Stretch.Late.positive hm _ hs
  have h₂ := Stretch.Late.abs_slope hm _ hs
  rw [hb] at h₁ h₂
  exact (relative_axis F G ht h₁ h₂).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (inv_nonneg.mpr (zero_le_one.trans hL)) (inv_le_one_of_one_le₀ hL)
        (by norm_num)) (by linarith [hu'.Klarge]))

theorem early_error (hcA : 0 < cA) :
    ∀ᶠ Q : ℝ in atTop, Q*(Q⁻¹)^500 ≤ cA/4 := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_inv_atTop_zero.eventually (gt_mem_nhds (show 0 < cA/4 by positivity)))]
      with Q hQ he
  have hp := zero_lt_one.trans_le hQ
  calc
    _ ≤ Q*(Q⁻¹)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ hQ) (by norm_num)) hp.le
    _ = Q⁻¹ := by rw [sq,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    _ ≤ _ := he.le

def Trans (α τ c₀ β cA CA lo hi c C K l : ℝ) : Prop :=
  let L := nextScale l
  let Q := q l
  ∀ f ∈ Icc lo hi, ∀ T P p : ℝ, 1 ≤ P → Q*P ≤ Q^3 →
  T ≤ L^40 → τ*l^40/P ≤ T → p ≤ 2 →
  ∀ {M : ℝ → Mat} (F : Frame T M) (b : ℝ → ℝ), LaterStretch.Member c C τ l P p F b →
  ∀ A R : ℝ → Mat,
    let ν := TimeChange.speed α (Q*P) T F.g
    Input T Q L (FirstScale.duration c₀ f L) β cA CA f τ (Q*P) ν A R →
    ∀ G : Frame T (update F ν A R), ∀ t ∈ Icc 0 T, Control cA CA β K L A F.e G.e t

set_option maxHeartbeats 1000000 in
theorem later (hcA : 0 < cA) (hCA : 0 < CA) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hβ : 0 ≤ β) (hc : 0 < c) (hC : 1 ≤ C)
    (ha : 0 < α) (hu : α < 2) (hτ : 0 < τ) (hτ' : τ ≤ Stretch.window hi)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, Trans α τ c₀ β cA CA lo hi c C K l := by
  have hhi := hlo.trans_le hlh
  have hw : 0 < Stretch.window hi := by unfold Stretch.window; positivity
  obtain ⟨K,κ,hk⟩ := Stretch.choose_constants hcA hCA hw
    (show 0 < max 1 (1/lo) by positivity) (Real.exp_pos (-1))
  refine ⟨K,zero_lt_one.trans_le hk.Klarge,?_⟩
  have hsize := StretchClock.sizes_eventually C hβ
  have he := st_t ha hu hc hC hlo hlh hτ hc₀
  have hq := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_q
  have ht : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 2,hsize,he,hq.eventually (gt_mem_nhds hlo),
    ht.eventually (large_scales hk hc₀), tendsto_q.eventually (early_error hcA)]
    with l hl r he hq' hth herr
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
  exact fun G _ ht => ready hcA hCA hlo hf ha hu hk hth hc₀' r herr old hd hprod hr d G ht

theorem seed (hcA : 0 < cA) (hCA : 0 < CA) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hβ : 0 ≤ β) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℝ in atTop, ∀ f τ : ℝ, f ∈ Icc lo hi →
      ∀ B R : ℝ → Mat, FirstStretch.Data cA CA f τ L B R →
      ∀ G : Frame (time L) (B+R), ∀ t ∈ full L,
        Control cA CA β K L B (fun _ => (1,0)) G.e t := by
  obtain ⟨K,κ,hK,_,hst⟩ := Stretch.scalar_stretching hcA hCA hlo (hlo.trans_le hlh)
  have hKp := zero_lt_one.trans_le hK
  refine ⟨K,hKp,?_⟩
  filter_upwards [eventually_ge_atTop 1, error_small, hst 1 zero_lt_one le_rfl]
    with L hL he hs
  intro f τ hf B R d G t ht
  have h := hs f (FirstStretch.start L) hf.1 hf.2 (Or.inl rfl) _ _ _ (d.problem he G)
  refine ⟨?_,(half_le_self hcA.le).trans (d.B12 _ ht).1,?_⟩
  · simp only [abs_zero,zero_add]
    exact (solve_vertical G h ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (inv_nonneg.mpr (zero_le_one.trans hL)) (inv_le_one_of_one_le₀ hL)
      (by norm_num)) (by positivity))
  linarith only [(d.control hcA hCA (hlo.trans_le hf.1) hL he ht).2,hβ]

end GsqgSingular.Causal.Observed.Axis
