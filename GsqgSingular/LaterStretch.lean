/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/LaterStretch.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.PredictionRate
public import GsqgSingular.StretchClock
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

/-!
# Propagation of the matrix class in Lemma 6.8(a)

The previous interval controls the old frame. On the shorter interval
the transverse component of the new axis in the old frame is small. This
gives a sharp bound on the angular velocity of the new axis even before
removing the projection error from the reference shear.
-/
noncomputable section
namespace GsqgSingular.LaterStretch
open Filter Real Set MeasureTheory GsqgSingular.MovingFrame GsqgSingular.TimeChange
open GsqgSingular.EarlyStretch GsqgSingular.FirstStretch
open scoped NNReal Topology

set_option maxRecDepth 4096

variable {c C L H τ T p l P Q : ℝ} {N M : ℝ → Mat} {b : ℝ → ℝ}

def interval (T τ L H : ℝ) := Icc (T-τ*L^40/H) T

/-- Definition 6.7. Both growth and strain refer to the actual frame of
the same physical matrix N. -/
structure Member (c C τ L H p : ℝ) {T : ℝ} {N : ℝ → Mat}
    (G : Frame T N) (b : ℝ → ℝ) : Prop where
  cont : ContinuousOn N (Icc 0 T)
  trace : ∀ v ∈ Icc 0 T, traceless (N v)
  size : ∀ v ∈ Icc 0 T, ‖N v‖ ≤ C*H
  grow : Real.exp (c*L) ≤ G.g T ∧ G.g T ≤ Real.exp (C*L)
  ratio : ∀ v w, 0 ≤ v → v ≤ w → w ≤ T → G.g v ≤ p*G.g w
  chi : ∀ v ∈ interval T τ L H, c*(H*(L⁻¹)^39) ≤ MovingFrame.chi (N v) (G.e v) ∧
    MovingFrame.chi (N v) (G.e v) ≤ C*(H*(L⁻¹)^39)
  shear : ∀ v ∈ interval T τ L H, c*H ≤ MovingFrame.shear (N v) (G.e v) ∧
    MovingFrame.shear (N v) (G.e v) ≤ C*H
  close : ∀ v ∈ interval T τ L H, |MovingFrame.shear (N v) (G.e v)-b v| ≤ 2*error L
  regN : Regular N (interval T τ L H) (C*H^2*L)
  regb : Regular b (interval T τ L H) (C*H^2*(L⁻¹)^78)
  final : c*H ≤ ‖N T‖

theorem of_first {G : Frame (time L) N} (h : FirstStretch.Member c C τ L G b) :
    Member c C τ L 1 (1+(L⁻¹)^10) G b := by
  have hi : interval (time L) τ L 1 = terminal L τ := by
    unfold interval terminal time
    rw [div_one,sub_mul,one_mul]
  refine ⟨h.cont,h.trace,?_,h.grow,h.ratio,?_,?_,?_,?_,?_,?_⟩
  · simpa only [mul_one,full] using h.size
  · simpa only [hi,one_mul] using h.chi
  · simpa only [hi,mul_one] using h.shear
  · simpa only [hi] using h.close
  · simpa only [hi,one_pow,mul_one] using h.regN
  · simpa only [hi,one_pow,mul_one,FirstStretch.freq] using h.regb
  · simpa using h.final

variable {G : Frame T N} {F : Frame T M}

theorem Member.continuous_b (h : Member c C τ L H p G b) :
    ContinuousOn b (interval T τ L H) := by
  obtain ⟨_,hb⟩ := h.regb.1
  exact hb.continuousOn

theorem Member.data (h : Member c C τ l P p F b)
    (hP : 1 ≤ P) (hQ : Q*P ≤ Q^3) (hT : T ≤ L^40) (hs : τ*l^40/P ≤ T)
    (hp : p ≤ l) : TimeChange.Data T P c C τ l L Q F b := by
  refine ⟨hP,hQ,hT,hs,h.grow.2,?_,?_,h.shear,h.close,h.regb.1,?_⟩
  · intro u hu t ht
    exact (h.ratio _ _ hu.1 ht.1 ht.2).trans
      (mul_le_mul_of_nonneg_right hp (F.positive _ ⟨hu.1.trans ht.1,ht.2⟩).le)
  · intro t ht
    rw [mem_Icc,div_eq_mul_inv,div_eq_mul_inv,← inv_pow,mul_assoc,mul_assoc]
    exact h.chi _ ht
  · filter_upwards [h.regb.2] with t hd
    intro ht
    have he := hd ht
    refine ⟨deriv b t,?_,he.1.hasDerivAt.hasDerivWithinAt⟩
    rw [← Real.norm_eq_abs,div_eq_mul_inv,← inv_pow]; exact he.2

/-- Convert the old matrix derivative bound to a quantitative Lipschitz
constant. The dual scalar function depends on the pair of times, so no
common null set for a family of functionals is needed. -/
theorem regular_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {a b D x y : ℝ} (h : Regular f (Icc a b) D)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f x-f y‖ ≤ D*|x-y| := by
  obtain ⟨u,hu,he⟩ := exists_dual_vector'' ℝ (f x-f y)
  have hr : Regular (u ∘ f) (Icc a b) D := by
    obtain ⟨⟨k,hk⟩,hd⟩ := h
    refine ⟨⟨_,u.lipschitzWith.comp_lipschitzOnWith hk⟩,?_⟩
    filter_upwards [hd] with t ht
    intro hm
    obtain ⟨ha,hb⟩ := ht hm
    have hc := u.hasFDerivAt.comp_hasDerivAt t ha.hasDerivAt
    refine ⟨hc.differentiableAt,?_⟩
    rw [hc.deriv]
    exact (u.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hb)
  have h₁ := hr.bound hx hy
  change u (f x-f y) = ‖f x-f y‖ at he
  simp only [Function.comp_apply,← map_sub,he,abs_norm] at h₁
  exact h₁

variable {α f lo hi S c₀ cA CA K κ β a t w : ℝ} {A R : ℝ → Mat} {v : ℝ → ℝ}

def lateRange (τ L : ℝ) := Icc (-(2*τ*L^40)) 0
def pull (T : ℝ) (v : ℝ → ℝ) (A : ℝ → Mat) (s : ℝ) :=
  Stretch.entries (A (physical 0 T v s))

/-- The remainder of (S4) and the allowed projection error. Regularity
of the strip matrix is measured in rescaled time, regularity of R in
physical time. -/
structure Input (T Q L S β cA CA f τ H : ℝ) (v : ℝ → ℝ) (A R : ℝ → Mat) : Prop
    extends StretchClock.Strip T Q L S β cA CA f v A R where
  Acont : ContinuousOn A (Icc 0 T)
  Rcont : ContinuousOn R (Icc 0 T)
  Rtrace : ∀ z ∈ Icc 0 T, traceless (R z)
  Rlip : ∀ r ∈ interval T τ L H, ∀ z ∈ interval T τ L H,
    Box (R r-R z) (H^2*L*|r-z|)
  reg11 : Regular (fun s => (pull T v A s).a) (lateRange τ L) (CA*(L⁻¹)^78)
  reg12 : Regular (fun s => (pull T v A s).b) (lateRange τ L) (CA*(L⁻¹)^78)
  reg21 : Regular (fun s => (pull T v A s).c) (lateRange τ L) (CA*(L⁻¹)^78)
  reg22 : Regular (fun s => (pull T v A s).d) (lateRange τ L) (CA*(L⁻¹)^78)

theorem Input.time_diff (d : Input T Q L S β cA CA f τ H v A R)
    (h : Change 0 T v) (ht : t ∈ Icc 0 T) (hw : w ∈ Icc 0 T)
    (hst : TimeChange.clock T v t ∈ lateRange τ L) (hsw : TimeChange.clock T v w ∈ lateRange τ L) :
    Box (A t-A w) (CA*(L⁻¹)^78*|TimeChange.clock T v t-TimeChange.clock T v w|) := by
  have h₁ := d.reg11.bound hst hsw
  have h₂ := d.reg12.bound hst hsw
  have h₃ := d.reg21.bound hst hsw
  have h₄ := d.reg22.bound hst hsw
  simp only [pull,h.left ht,h.left hw] at h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem Input.late_entries (d : Input T Q L S β cA CA f τ H v A R)
    (hcA : 0 < cA) (hCA : 0 < CA) (hf : 0 < f) (hL : 1 ≤ L)
    (ht : t ∈ Icc 0 T) (hs : TimeChange.clock T v t ∈ Icc (-S) 0) :
    EntryControl (A t) L CA := by
  have hLp := zero_lt_one.trans_le hL
  have hi := inv_le_one_of_one_le₀ hL
  have he : (L⁻¹)^400 ≤ FirstStretch.freq L :=
    pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hw : 0 < Stretch.wave L⁻¹ f (TimeChange.clock T v t) := by unfold Stretch.wave; positivity
  have hm : Stretch.wave L⁻¹ f (TimeChange.clock T v t) ≤ FirstStretch.freq L := by
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs.2))
  have h₁ := mul_le_mul_of_nonneg_left hm hCA.le
  have hp : 0 ≤ FirstStretch.freq L := by unfold FirstStretch.freq; positivity
  have ha : |(Stretch.entries (A t)).a| ≤ (CA+2)*FirstStretch.freq L := by
    linarith only [d.diag _ ht hs,he,h₁,hp]
  have hb := d.upper _ ht hs
  have hc := d.lower _ ht hs
  refine ⟨ha,?_,?_,?_⟩
  · rw [abs_of_pos (hcA.trans_le hb.1)]
    linarith [hb.2]
  · exact abs_le.mpr (by
      constructor <;> linarith only [hc.1,hc.2,he,h₁,hp,mul_pos hcA hw,mul_nonneg hCA.le hp])
  · have htr : (Stretch.entries (A t)).a + (Stretch.entries (A t)).d = 0 := d.trace _ ht
    rw [show (Stretch.entries (A t)).d = -(Stretch.entries (A t)).a by linarith,abs_neg]
    exact ha

theorem Input.norm (d : Input T Q L S β cA CA f τ H v A R)
    (hcA : 0 < cA) (hCA : 0 < CA) (hf : 0 < f) (hL : 1 ≤ L)
    (hβ : 0 ≤ β) (hQ : 1 ≤ Q) (h : Change 0 T v) (ht : t ∈ Icc 0 T) :
    ‖A t‖ ≤ 2*(CA+2+β) := by
  rcases le_total (TimeChange.clock T v t) (-S) with hs|hs
  · have hq := zero_lt_one.trans_le hQ
    have he : Q*(Q⁻¹)^500 ≤ 1 := by
      have hi := pow_le_of_le_one (inv_pos.mpr hq).le (inv_le_one_of_one_le₀ hQ)
        (by norm_num : (500:ℕ) ≠ 0)
      exact (mul_le_mul_of_nonneg_left hi hq.le).trans_eq (mul_inv_cancel₀ hq.ne')
    have hb : Box (base β) β := by
      constructor <;> simp [Stretch.entries,base_apply,hβ,abs_of_nonneg hβ]
    have hu := ((d.start _ ht hs).mono he).add hb
    rw [sub_add_cancel] at hu
    linarith only [hu.opNorm,hCA]
  · have hu : TimeChange.clock T v t ≤ 0 :=
      (h.strict.monotoneOn ht (right_mem_Icc.mpr h.start) ht.2).trans_eq (clock_final _ _)
    linarith only [(d.late_entries hcA hCA hf hL ht ⟨hs,hu⟩).bound hL,hβ]
/-- The small second component of the new axis in the old frame. -/
theorem relative_axis (F : Frame T M) (G : Frame T N) (ht : t ∈ Icc 0 T)
    {Z : ℝ} (hp : 0 < (Stretch.relative F G t).1)
    (hz : |(Stretch.relative F G t).2 / (Stretch.relative F G t).1| ≤ Z) :
    |(transpose (F.e t) (G.e t)).2| ≤ Z := by
  let u := transpose (F.e t) (G.e t)
  let a := (F.g t)⁻¹*G.g t
  have ha : 0 < a := mul_pos (inv_pos.mpr (F.positive _ ht)) (G.positive _ ht)
  have he : Stretch.relative F G t = a • u := by
    rw [Stretch.relative,map_smul,← mul_smul]
  rw [he,Prod.smul_fst,smul_eq_mul] at hp
  rw [he,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ ha.ne'] at hz
  have hu : dot u u = 1 := (Stretch.transpose_dot (F.unit _ ht) _ _).trans (G.unit _ ht)
  have h₁ : 0 < u.1 := pos_of_mul_pos_right hp ha.le
  have h₂ : |u.1| ≤ 1 := (norm_fst_le u).trans (unit_norm hu)
  calc
    _ = |u.2/u.1| * |u.1| := by rw [← abs_mul,div_mul_cancel₀ _ h₁.ne']
    _ ≤ _ := (mul_le_of_le_one_right (abs_nonneg _) h₂).trans hz

theorem omega_update (F : Frame T M) (A R : ℝ → Mat) (v : ℝ → ℝ)
    (ht : t ∈ Icc 0 T) (u : ℝ × ℝ) :
    omega (update F v A R t) u = omega (M t) u +
      v t * omega (A t) (transpose (F.e t) u) + omega (R t) u := by
  have he : dot (J u) (rotation (F.e t) (A t (transpose (F.e t) u))) =
      omega (A t) (transpose (F.e t) u) := by
    rw [← Stretch.transpose_dot (F.unit _ ht),transpose_rotation (F.unit _ ht),
      Stretch.transposed_J]
    rfl
  rw [omega,update_action]
  rw [← he]
  simp only [omega,dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem omega_norm (N : Mat) {u : ℝ × ℝ} (hu : dot u u = 1) :
    |omega N u| ≤ 2*‖N‖ := by
  apply (dot_matrix N (J u) u).trans
  rw [J_norm]
  exact (mul_le_of_le_one_right (by positivity) (unit_norm hu)).trans
    (mul_le_of_le_one_right (by positivity) (unit_norm hu))

theorem axis_diff {D : ℝ} (G : Frame T N)
    (hs : interval T τ L H ⊆ Icc 0 T)
    (hω : ∀ t ∈ interval T τ L H, |omega (N t) (G.e t)| ≤ D)
    (ht : t ∈ interval T τ L H) (hw : w ∈ interval T τ L H) :
    ‖G.e t-G.e w‖ ≤ D*|t-w| := by
  rw [← Real.norm_eq_abs]
  apply (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (G.de _ (hs ht)).mono hs) _ hw ht
  intro z hz
  rw [norm_smul,Real.norm_eq_abs,J_norm]
  exact (mul_le_of_le_one_right (abs_nonneg _) (unit_norm (G.unit _ (hs hz)))).trans (hω z hz)

/-- A direct bound from the o.d.e. No differentiated angular parametrization
is required. -/
theorem new_axis_bound (F : Frame T M) (A R : ℝ → Mat) (v : ℝ → ℝ)
    (G : Frame T (update F v A R)) (hH : 0 < H) (ht : t ∈ Icc 0 T)
    (hM : ‖M t‖ ≤ H*(L⁻¹)^78) (hR : ‖R t‖ ≤ H*(L⁻¹)^78) (hv : |v t| ≤ H)
    (hA : EntryControl (A t) L CA)
    (hz : |(transpose (F.e t) (G.e t)).2| ≤ 2*K*(L⁻¹)^39) :
    |omega (update F v A R t) (G.e t)| ≤ (4+FirstStretch.speed CA K)*H*(L⁻¹)^78 := by
  have he := G.unit _ ht
  have hu := (Stretch.transpose_dot (F.unit _ ht) (G.e t) (G.e t)).trans he
  have hω := omega_bound hu hA.d hA.a hA.c hA.b hz
  rw [omega_update _ _ _ _ ht]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul]
  have h₁ := (omega_norm (M t) he).trans (mul_le_mul_of_nonneg_left hM (by norm_num))
  have h₂ := (omega_norm (R t) he).trans (mul_le_mul_of_nonneg_left hR (by norm_num))
  have h₃ := mul_le_mul hv hω (abs_nonneg _) hH.le
  unfold FirstStretch.speed
  unfold FirstStretch.freq at h₃
  linarith only [h₁,h₂,h₃]

/-- All quantitative information needed to differentiate the predictor. -/
structure Local (T H L τ CA : ℝ) (M A : ℝ → Mat)
    (R : ℝ → Mat) (v : ℝ → ℝ) : Prop where
  scale : 1 ≤ L
  height : 0 < H
  const : 0 < CA
  sub : interval T τ L H ⊆ Icc 0 T
  tinyM : ∀ t ∈ interval T τ L H, ‖M t‖ ≤ H*(L⁻¹)^78
  tinyR : ∀ t ∈ interval T τ L H, ‖R t‖ ≤ H*(L⁻¹)^78
  vel : ∀ t ∈ interval T τ L H, |v t| ≤ H
  dvel : ∀ t ∈ interval T τ L H, ∀ w ∈ interval T τ L H,
    |v t-v w| ≤ H^2*(L⁻¹)^78*|t-w|
  entry : ∀ t ∈ interval T τ L H, EntryControl (A t) L CA
  dA : ∀ t ∈ interval T τ L H, ∀ w ∈ interval T τ L H,
    ‖A t-A w‖ ≤ 2*CA*H*(L⁻¹)^78*|t-w|
  dM : ∀ t ∈ interval T τ L H, ∀ w ∈ interval T τ L H,
    ‖M t-M w‖ ≤ H^2*(L⁻¹)^78*|t-w|

theorem old_error (r : StretchClock.Sizes L Q C β) (hP : 1 ≤ P)
    (hC : 1 ≤ C) (hl : l ≤ L) : C*P ≤ Q*P*(L⁻¹)^78 ∧
    1 ≤ Q*P*(L⁻¹)^78 ∧ C*P^2*l ≤ (Q*P)^2*(L⁻¹)^78 := by
  have hL : 0 < L := by linarith [r.large]
  have hp := zero_lt_one.trans_le hP
  have h₁ : C*P ≤ Q*P*(L⁻¹)^78 := by
    calc
      _ ≤ L*P := mul_le_mul_of_nonneg_right r.old hp.le
      _ = L^79*P*(L⁻¹)^78 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (r.ge (by norm_num)) hp.le) (by positivity)
  have h₂ := hP.trans (le_mul_of_one_le_left hp.le hC)
  refine ⟨h₁,h₂.trans h₁,?_⟩
  have h₃ : l*P ≤ Q*P := mul_le_mul_of_nonneg_right (hl.trans r.scale) hp.le
  have hq := hL.trans_le r.scale
  linarith only [mul_le_mul h₃ h₁ (by linarith) (mul_nonneg hq.le hp.le)]

theorem speed_lip (F : Frame T M) (hα : 0 < α) (hα' : α < 2)
    (hs : interval T τ L H ⊆ Icc 0 T) (hH : 0 < H)
    (hv : ∀ t ∈ interval T τ L H, |TimeChange.speed α H T F.g t| ≤ H)
    (hχ : ∀ t ∈ interval T τ L H, |longitudinal F t| ≤ H*(L⁻¹)^78/2)
    (ht : t ∈ interval T τ L H) (hw : w ∈ interval T τ L H) :
    |TimeChange.speed α H T F.g t-TimeChange.speed α H T F.g w| ≤ H^2*(L⁻¹)^78*|t-w| := by
  have ht' := hs ht
  have hp := F.positive _ (right_mem_Icc.mpr (ht'.1.trans ht'.2))
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs (t-w)]
  apply (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (speed_derivative α H (χ := longitudinal F) hp (F.positive z (hs hz))
      (F.dg _ (hs hz))).mono hs) _ hw ht
  intro z hz
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hα]
  have h₁ : α * |longitudinal F z| ≤ H*(L⁻¹)^78 := by
     linarith only [mul_le_mul_of_nonneg_right hα'.le (abs_nonneg (longitudinal F z)), hχ z hz]
  exact (mul_le_mul h₁ (hv z hz) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem clock_lip (h : Change 0 T v) (hs : interval T τ L H ⊆ Icc 0 T)
    (hv : ∀ t ∈ interval T τ L H, |v t| ≤ H)
    (ht : t ∈ interval T τ L H) (hw : w ∈ interval T τ L H) :
    |TimeChange.clock T v t-TimeChange.clock T v w| ≤ H*|t-w| := by
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs (t-w)]
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (h.derivative z (hs hz)).mono hs)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hv z hz) hw ht

theorem local_bounds (h : StretchClock.Ready a T S (Q*P) (TimeChange.speed α (Q*P) T F.g))
    (ha : T-τ*l^40/P ≤ a)
    (d : Input T Q L S β cA CA f τ (Q*P) (TimeChange.speed α (Q*P) T F.g) A R)
    (r : StretchClock.Sizes L Q C β) (old : Member c C τ l P p F b)
    (hα : 0 < α) (hα' : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hcA : 0 < cA) (hCA : 0 < CA) (hf : 0 < f)
    (hl : 1 ≤ l) (hlL : l ≤ L) (hP : 1 ≤ P)
    (hτ : 0 ≤ τ) (htau : τ ≤ Stretch.window hi) (hd : τ*L^40 ≤ S) :
    Local T (Q*P) L τ CA M A R (TimeChange.speed α (Q*P) T F.g) := by
  have hL : 1 ≤ L := hl.trans hlL
  have hLp := zero_lt_one.trans_le hL
  have hPp := zero_lt_one.trans_le hP
  have hCp := zero_lt_one.trans_le hC
  have hlp := zero_lt_one.trans_le hl
  have hH := h.scale
  let I := interval T τ L (Q*P)
  let ν := TimeChange.speed α (Q*P) T F.g
  have hj := fun t (ht : t ∈ I) => h.terminal hLp hτ htau hd ht
  have hsub : I ⊆ Icc 0 T := fun t ht =>
    ⟨h.entry_mem.1.trans (hj t ht).1.1,ht.2⟩
  have hprev : I ⊆ interval T τ l P := fun t ht =>
    ⟨(ha.trans h.entry_old.1).trans (hj t ht).1.1,ht.2⟩
  have hv (t) (ht : t ∈ I) : |ν t| ≤ Q*P := by
    have hs := (hj t ht).2.2.2.2
    exact abs_le.mpr ⟨by change -(Q*P) ≤ TimeChange.speed α (Q*P) T F.g t; linarith [hs.1],hs.2⟩
  obtain ⟨hm,he,hder⟩ := old_error r hP hC hlL
  refine ⟨hL,hH,hCA,hsub,fun _ ht => (old.size _ (hsub ht)).trans hm,?_,hv,
    ?_,?_,?_,?_⟩
  · intro t ht
    have hr := (d.perturb t (hsub ht)).opNorm
    have hs : error L ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    linarith only [hr,hs,he]
  · intro v hv' w hw
    apply speed_lip F hα hα' hsub hH hv _ hv' hw
    intro t ht
    obtain ⟨h₁,h₂⟩ := old.chi _ (hprev ht)
    unfold longitudinal
    apply abs_le.mpr
    constructor
    · exact le_trans (show -(Q*P*(L⁻¹)^78/2) ≤ 0 by linarith only [he]) (le_trans (by positivity) h₁)
    · exact le_trans h₂ (by
        have hpow := pow_le_one₀ (inv_pos.mpr hlp).le (inv_le_one_of_one_le₀ hl) (n:=39)
        have h₃ : 2*(C*P) ≤ Q*P*(L⁻¹)^78 := by
          calc
            _ ≤ L*L*P := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (by linarith [r.large]) r.old hCp.le hLp.le) hPp.le
            _ = L^80*P*(L⁻¹)^78 := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (r.ge (by norm_num)) hPp.le) (by positivity)
        linarith only [h₃,mul_le_mul_of_nonneg_left hpow (show 0 ≤ C*P by positivity)])
  · intro t ht
    have h₁ := (h.after (hj t ht).1).1
    exact d.late_entries hcA hCA hf hL (hsub ht) h₁
  · intro t ht w hw
    have hh := d.time_diff h.ext (hsub ht) (hsub hw) (hj _ ht).2.2.1 (hj _ hw).2.2.1
    have hb := clock_lip h.ext hsub hv ht hw
    linarith only [hh.opNorm,mul_le_mul_of_nonneg_left hb (show 0 ≤ CA*(L⁻¹)^78 by positivity)]
  · intro t ht w hw
    exact (regular_bound old.regN (hprev ht) (hprev hw)).trans
      (mul_le_mul_of_nonneg_right hder (abs_nonneg _))
open GsqgSingular.PredictionRate

def size (CA β : ℝ) := 1+32*(CA+2+β)
def shearCost (CA β K : ℝ) :=
  4*bound CA + 8*size CA β*(4+FirstStretch.speed CA K)

theorem Local.prediction (h : Local T H L τ CA M A R v) (F : Frame T M)
    (ht : t ∈ interval T τ L H) (hw : w ∈ interval T τ L H) :
    ‖predicted F v A t - predicted F v A w‖ ≤ bound CA*H^2*(L⁻¹)^78*|t-w| := by
  have hp := h.height
  apply PredictionRate.diff F v A h.const.le hp.le h.sub _
    (fun _ hz => (h.vel _ hz).trans (by linarith)) h.dvel
    (fun _ hz => (h.entry _ hz).bound h.scale) h.dA h.dM ht hw
  intro r hr z hz
  apply axis_diff F h.sub _ hr hz
  intro x hx
  linarith only [omega_norm (M x) (F.unit _ (h.sub hx)),h.tinyM _ hx]

theorem Local.regular_update (h : Local T H L τ CA M A R v)
    (d : Input T Q L S β cA CA f τ H v A R) (F : Frame T M)
    (hC : bound CA+2 ≤ C) :
    Regular (update F v A R) (interval T τ L H) (C*H^2*L) := by
  have hL := zero_lt_one.trans_le h.scale
  have hb := bound_nonneg h.const.le
  have hCp : 0 < C := by linarith
  have he : (L⁻¹)^78 ≤ L := (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h.scale)).trans h.scale
  apply Regular.of_bound (by positivity)
  intro t ht w hw
  have hr := (d.Rlip t ht w hw).opNorm
  change ‖(predicted F v A t+R t) - (predicted F v A w+R w)‖ ≤ _
  rw [add_sub_add_comm]
  apply (norm_add_le _ _).trans
  have h₁ := mul_le_mul_of_nonneg_right hC (show 0 ≤ H^2*L*|t-w| by positivity)
  have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ bound CA*H^2*|t-w| by positivity)
  linarith only [hr,h.prediction F ht hw,h₁,h₂]

theorem Local.regular_shear (h : Local T H L τ CA M A R v)
    (F : Frame T M) (G : Frame T (update F v A R))
    (hn : ∀ t ∈ Icc 0 T, ‖predicted F v A t‖ ≤ size CA β*H)
    (hz : ∀ t ∈ interval T τ L H, |(transpose (F.e t) (G.e t)).2| ≤ 2*K*(L⁻¹)^39)
    (hC : shearCost CA β K ≤ C) (hβ : 0 ≤ β) (hc : 1 ≤ C) :
    Regular (b₀ (predicted F v A) G) (interval T τ L H) (C*H^2*(L⁻¹)^78) := by
  have hL := zero_lt_one.trans_le h.scale
  have hCA := h.const
  have hC' := zero_lt_one.trans_le hc
  have hH := h.height
  apply Regular.of_bound (by positivity)
  intro t ht w hw
  have h₁ := shear_lip (G.unit t (h.sub ht)) (G.unit w (h.sub hw))
    (box_of_norm (h.prediction F ht hw))
  have h₂ := axis_diff G h.sub (fun z hs => new_axis_bound F A R v G hH
    (h.sub hs) (h.tinyM _ hs) (h.tinyR _ hs) (h.vel _ hs) (h.entry _ hs) (hz _ hs)) ht hw
  have h₃ := mul_le_mul (hn w (h.sub hw)) h₂ (norm_nonneg _)
    (show 0 ≤ size CA β*H by unfold size; positivity)
  have h₄ := mul_le_mul_of_nonneg_right hC
    (show 0 ≤ H^2*(L⁻¹)^78*|t-w| by positivity)
  unfold shearCost at h₄
  rw [Real.norm_eq_abs,b₀,b₀]
  linarith only [h₁,h₃,h₄]

theorem input_cont (F : Frame T M) (hM : ContinuousOn M (Icc 0 T))
    (hc : ContinuousOn v (Icc 0 T)) (hA : ContinuousOn A (Icc 0 T)) :
    ContinuousOn (predicted F v A) (Icc 0 T) := by
  have he : ContinuousOn F.e (Icc 0 T) := fun r hr => (F.de _ hr).continuousWithinAt
  have h₁ := rotation.continuous.comp_continuousOn he
  have h₂ := transpose.continuous.comp_continuousOn he
  exact hM.add (hc.smul (h₁.clm_comp (hA.clm_comp h₂)))

theorem input_trace (F : Frame T M) (v : ℝ → ℝ)
    (ht : t ∈ Icc 0 T) (hA : traceless (A t)) :
    traceless (predicted F v A t) := by
  let e := F.e t
  have hc : traceless ((rotation e).comp ((A t).comp (transpose e))) := by
    unfold traceless
    simp only [ContinuousLinearMap.comp_apply,rotation_apply,transpose_apply,dot,J_apply]
    simp only [mul_one,mul_zero,add_zero,zero_add]
    rw [FlowJacobian.vector_components (A t),FlowJacobian.vector_components (A t) (e.2,e.1)]
    unfold traceless at hA
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      eq_neg_of_add_eq_zero_left hA]
    ring
  have hm := F.trace _ ht
  let U := (rotation e).comp ((A t).comp (transpose e))
  change (U (1,0)).1 + (U (0,1)).2 = 0 at hc
  change (M t (1,0)).1 + v t*(U (1,0)).1 + ((M t (0,1)).2+v t*(U (0,1)).2) = 0
  unfold traceless at hm
  linarith only [hm,congrArg (fun z : ℝ => v t*z) hc]

theorem exists_update (F : Frame T M)
    (d : Input T Q L S β cA CA f τ H v A R)
    (hM : ContinuousOn M (Icc 0 T)) (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) :
    Nonempty (Frame T (update F v A R)) := by
  have hc : ContinuousOn (update F v A R) (Icc 0 T) :=
    (input_cont F hM hv d.Acont).add d.Rcont
  have htr (t : ℝ) (ht : t ∈ Icc 0 T) : traceless (update F v A R t) := by
    have h₁ := input_trace F v ht (d.trace _ ht)
    have h₂ := d.Rtrace _ ht
    change (predicted F v A t (1,0)).1 + (R t (1,0)).1 +
      ((predicted F v A t (0,1)).2 + (R t (0,1)).2) = 0
    unfold traceless at h₁ h₂
    linarith
  obtain ⟨_,_,_,G,_⟩ := FrameExistence.exists_frame hT hc htr
  exact ⟨G⟩

/-- The constants are chosen before c₀, τ or a single strip datum.
The first two parameters are the old and new common class constants. -/
structure Common (c C cA CA lo hi β K κ : ℝ) : Prop where
  low : 0 < c
  low_le : c ≤ 1
  high : 1 ≤ C
  unif : Uniform cA CA K κ lo hi
  growth : c ≤ cA*κ*Stretch.window hi/4
  growth_hi : 1+(2*CA*(1+K)/(lo/2) + 3) ≤ C
  chi : c ≤ cA*κ/8
  chi_hi : 1+3*cA*κ/16+4*CA*K ≤ C
  shear : c ≤ cA/64
  shear_hi : 2*CA+cA*κ/8 ≤ C
  norm : size CA β+1 ≤ C
  matrix : bound CA+2 ≤ C
  rate : shearCost CA β K ≤ C

theorem choose_common (hcA : 0 < cA) (hCA : 0 < CA)
    (_hlo : 0 < lo) (hhi : 0 < hi) (β : ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁) (C₁ : ℝ) :
    ∃ c C K κ : ℝ, c ≤ c₁ ∧ C₁ ≤ C ∧ Common c C cA CA lo hi β K κ := by
  have hw : 0 < Stretch.window hi := by unfold Stretch.window; positivity
  obtain ⟨K,κ,h⟩ := Stretch.choose_constants hcA hCA hw
    (show 0 < max 1 (1/lo) by positivity) (Real.exp_pos (-1))
  have hk := h.κpos
  refine ⟨min c₁ (min 1 (min (cA*κ*Stretch.window hi/4) (min (cA*κ/8) (cA/64)))),
    max C₁ (max 1 (max (1+(2*CA*(1+K)/(lo/2)+3)) (max (1+3*cA*κ/16+4*CA*K)
      (max (2*CA+cA*κ/8) (max (size CA β+1) (max (bound CA+2) (shearCost CA β K))))))),
    K,κ,min_le_left _ _,le_max_left _ _,⟨by positivity,?_,?_,h,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals order

/-- Numerical and time assumptions for one transition. -/
structure Step (α τ c₀ β cA CA lo hi f L Q l P p T c C K κ : ℝ) : Prop where
  common : Common c C cA CA lo hi β K κ
  base : StretchClock.Sizes L Q C β
  threshold : Threshold cA CA K κ lo hi c₀ L
  lo_pos : 0 < lo
  alpha : 0 < α
  alpha_hi : α < 2
  tau : 0 < τ
  tau_hi : τ ≤ Stretch.window hi
  c₀_hi : c₀ ≤ 1
  frequency : f ∈ Icc lo hi
  l_ge : 2 ≤ l
  l_le : C*l ≤ L
  P_ge : 1 ≤ P
  P_le : Q*P ≤ Q^3
  time : T ≤ L^40
  window : τ*l^40/P ≤ T
  prod : p ∈ Icc 0 2

variable (s : Step α τ c₀ β cA CA lo hi f L Q l P p T c C K κ)

namespace Step
include s

theorem scale : l ≤ L :=
  (le_mul_of_one_le_left (by linarith [s.l_ge]) s.common.high).trans s.l_le

theorem cost : τ*L^40 ≤ FirstScale.duration c₀ f L :=
  StretchClock.duration_window (inv_pos.mp s.threshold.small.pos)
    s.threshold.duration (s.lo_pos.trans_le s.frequency.1) s.frequency.2 s.tau.le s.tau_hi

theorem T_pos : 0 ≤ T := by
  have hl : 0 < l := by linarith [s.l_ge]
  have hP := zero_lt_one.trans_le s.P_ge
  have hτ := s.tau
  exact le_trans (by positivity) s.window

theorem data (old : Member c C τ l P p F b) : TimeChange.Data T P c C τ l L Q F b :=
  old.data s.P_ge s.P_le s.time s.window (s.prod.2.trans s.l_ge)

theorem past (old : Member c C τ l P p F b) :
    ∀ u w, 0 ≤ u → u ≤ w → w ≤ T → F.g u ≤ 2*F.g w :=
  fun _ w hu huw hw => (old.ratio _ _ hu huw hw).trans
    (mul_le_mul_of_nonneg_right s.prod.2 (F.positive w ⟨hu.trans huw,hw⟩).le)

theorem predicted_norm
    (old : Member c C τ l P p F b)
    (d : Input T Q L S β cA CA f τ (Q*P) (TimeChange.speed α (Q*P) T F.g) A R)
    (h : StretchClock.Ready a T S (Q*P) (TimeChange.speed α (Q*P) T F.g))
    (ht : t ∈ Icc 0 T) :
    ‖predicted F (TimeChange.speed α (Q*P) T F.g) A t‖ ≤ size CA β*(Q*P) := by
  have hL : 1 ≤ L := by linarith [s.base.large]
  have hq := hL.trans s.base.scale
  have hp := zero_lt_one.trans_le s.P_ge
  apply norm_bound _ _ _ ht
  · exact (old.size _ ht).trans
      (mul_le_mul_of_nonneg_right (s.base.old.trans s.base.scale) hp.le)
  · exact StretchClock.global_speed F h.scale s.alpha s.alpha_hi (s.past old) ht
  · exact d.norm s.common.unif.cpos s.common.unif.Cpos
      (s.lo_pos.trans_le s.frequency.1) hL s.base.beta.1 hq h.ext ht


set_option maxHeartbeats 1600000 in
theorem member
    (old : Member c C τ l P p F b)
    (d : Input T Q L (FirstScale.duration c₀ f L) β cA CA f τ (Q*P)
      (TimeChange.speed α (Q*P) T F.g) A R)
    (h : StretchClock.Ready a T (FirstScale.duration c₀ f L) (Q*P)
      (TimeChange.speed α (Q*P) T F.g)) (ha : T-τ*l^40/P ≤ a)
    (G : Frame T (update F (TimeChange.speed α (Q*P) T F.g) A R)) :
    let B := predicted F (TimeChange.speed α (Q*P) T F.g) A
    Member c C τ L (Q*P) (p*(1+(L⁻¹)^10)) G (b₀ B G) ∧
    (∀ z ∈ Icc 0 T, F.g z/2 ≤ G.g z) ∧
    (∀ z ∈ Icc 0 T, 2 * FirstScale.duration c₀ f L / (Q*P) ≤ T - z →
      G.g z ≤ 2 * F.g z) ∧
    (∀ z ∈ interval T τ L (Q*P), ∀ w ∈ interval T τ L (Q*P),
      ‖B z-B w‖ ≤ bound CA*(Q*P)^2*(L⁻¹)^78*|z-w|) := by
  intro B
  let ν := TimeChange.speed α (Q*P) T F.g
  let I := interval T τ L (Q*P)
  have hL : 1 ≤ L := by linarith [s.base.large]
  have hl : 1 ≤ l := by linarith [s.l_ge]
  have hp := zero_lt_one.trans_le s.P_ge
  have hq := hL.trans s.base.scale
  have hH := h.scale
  have hLp := zero_lt_one.trans_le hL
  have hend : T ∈ I := right_mem_Icc.mpr (sub_le_self _ (div_nonneg
    (mul_nonneg s.tau.le (by positivity)) hH.le))
  have dh := s.data old
  have hentry := h.early d.toStrip s.base dh s.alpha s.alpha_hi (s.past old) old.size
  have hm := StretchClock.assemble h d.toStrip s.base dh s.alpha s.alpha_hi (s.past old)
    old.size s.common.unif s.threshold s.c₀_hi s.lo_pos s.frequency rfl G
  have hx := local_bounds h ha d s.base old s.alpha s.alpha_hi s.common.low s.common.high
    s.common.unif.cpos s.common.unif.Cpos (s.lo_pos.trans_le s.frequency.1)
    hl s.scale s.P_ge s.tau.le s.tau_hi s.cost
  have hz : ∀ z ∈ I, |(transpose (F.e z) (G.e z)).2| ≤ 2*K*(L⁻¹)^39 := by
    intro z hzi
    obtain ⟨hw,_,_,hback,_⟩ := h.terminal hLp s.tau.le s.tau_hi s.cost hzi
    have hs := (h.after hw).1
    have h₁ := Stretch.Late.positive hm _ hs
    have h₂ := Stretch.Late.abs_slope hm _ hs
    rw [hback] at h₁ h₂
    exact relative_axis F G (hx.sub hzi) h₁ h₂
  have hr := fun z (hz : z ∈ I) => StretchClock.rates h ha s.base dh s.common.low
    (zero_lt_one.trans_le s.common.high) hl s.tau.le s.tau_hi s.cost G hm hz
  have hn := fun z (ht : z ∈ Icc 0 T) => s.predicted_norm old d h ht
  have hv : ContinuousOn ν (Icc 0 T) :=
    continuousOn_const.mul (((show ContinuousOn F.g (Icc 0 T) from
      fun z hz => (F.dg z hz).continuousWithinAt).div_const _).rpow_const
        (fun _ _ => Or.inr s.alpha.le))
  obtain ⟨hcomp,hhalf⟩ := transfer F G hentry h.inv hm s.base.large s.base.scale s.prod.1 old.ratio
  have prior : ∀ z ∈ Icc 0 T, 2 * FirstScale.duration c₀ f L / (Q*P) ≤ T - z →
      G.g z ≤ 2 * F.g z := by
    intro z hzi ht
    have hz := (le_sub_comm.mp ht).trans h.entry_lower
    have hu := (early_length (hentry.close G z ⟨hzi.1,hz⟩)).2.2
    obtain ⟨hsmall,htiny⟩ := join_small s.base.large s.base.scale
    rw [Stretch.relative_length F G hzi, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith only [hu,hsmall,htiny]) (F.positive z hzi).le
  refine ⟨⟨(input_cont F old.cont hv d.Acont).add d.Rcont,G.trace,?_,?_,hcomp,?_,?_,?_,
    hx.regular_update d F s.common.matrix,
    hx.regular_shear F G hn hz s.common.rate s.base.beta.1 s.common.high,?_⟩,
    hhalf,prior,fun _ hz _ hw => hx.prediction F hz hw⟩
  · intro z hzi
    change ‖B z + R z‖ ≤ C*(Q*P)
    apply (norm_add_le _ _).trans
    have he : error L ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hsmall : 1 ≤ Q*P := one_le_mul_of_one_le_of_one_le hq s.P_ge
    have hn' : ‖B z‖ ≤ size CA β*(Q*P) := hn z hzi
    linarith only [hn', (d.perturb _ hzi).opNorm, he,hsmall,
      mul_le_mul_of_nonneg_right s.common.norm hH.le]
  · obtain ⟨hlo,hhi⟩ := growth F G h.inv s.T_pos hm s.lo_pos s.frequency.1
    have hf : 1 ≤ F.g T :=
      (Real.one_le_exp (mul_nonneg s.common.low.le (by linarith))).trans old.grow.1
    constructor
    · apply le_trans _ hlo
      exact (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right s.common.growth hLp.le)).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le hf)
    · apply hhi.trans
      apply (mul_le_mul_of_nonneg_right old.grow.2 (Real.exp_pos _).le).trans
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [s.l_le,mul_le_mul_of_nonneg_right s.common.growth_hi hLp.le]
  · intro z hzi
    have r := hr z hzi
    have hp' : 0 ≤ Q*P*(L⁻¹)^39 := by positivity
    exact ⟨(mul_le_mul_of_nonneg_right s.common.chi hp').trans r.1,
      r.2.1.trans (mul_le_mul_of_nonneg_right s.common.chi_hi hp')⟩
  · intro z hzi
    have r := hr z hzi
    have hsmall : c ≤ cA/16 := by linarith [s.common.shear,s.common.low]
    exact ⟨(mul_le_mul_of_nonneg_right hsmall hH.le).trans
      (by linarith only [r.2.2.1]),r.2.2.2.1.trans
      (by linarith only [mul_le_mul_of_nonneg_right s.common.shear_hi hH.le])⟩
  · intro z hzi
    have hR := d.perturb z (hx.sub hzi)
    exact Stretch.shear_error _ _ (G.unit z (hx.sub hzi)) hR.a hR.b hR.c hR.d
  · linarith only [(hr T hend).2.2.2.2,mul_le_mul_of_nonneg_right s.common.shear hH.le]

end Step

open GsqgSingular.StripTimes

/-- One transition, stated for the actual sequence L = l^(5/4),
Q = exp((log L)²). The assumptions concern the old frame and scale,
the strip and the perturbation. In particular no clock is an input. -/
def Transition (α τ c₀ β cA CA lo hi c C l : ℝ) : Prop :=
  let L := nextScale l
  let Q := q l
  ∀ f ∈ Icc lo hi, ∀ T P p : ℝ, 1 ≤ P → Q*P ≤ Q^3 →
  T ≤ L^40 → τ*l^40/P ≤ T → p ∈ Icc 0 2 →
  ∀ {M : ℝ → Mat} (F : Frame T M) (b : ℝ → ℝ), Member c C τ l P p F b →
  ∀ A R : ℝ → Mat,
    let ν := TimeChange.speed α (Q*P) T F.g
    let B := predicted F ν A
    Input T Q L (FirstScale.duration c₀ f L) β cA CA f τ (Q*P) ν A R →
    Nonempty (Frame T (update F ν A R)) ∧
    ∀ G : Frame T (update F ν A R),
      Member c C τ L (Q*P) (p*(1+(L⁻¹)^10)) G (b₀ B G) ∧
      (∀ z ∈ Icc 0 T, F.g z/2 ≤ G.g z) ∧
      (∀ z ∈ Icc 0 T, 2 * FirstScale.duration c₀ f L / (Q*P) ≤ T - z →
        G.g z ≤ 2 * F.g z) ∧
      (∀ z ∈ interval T τ L (Q*P), ∀ w ∈ interval T τ L (Q*P),
        ‖B z-B w‖ ≤ bound CA*(Q*P)^2*(L⁻¹)^78*|z-w|)

set_option maxHeartbeats 1200000 in
theorem transition (h : Common c C cA CA lo hi β K κ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hβ : 0 ≤ β)
    (hα : 0 < α) (hα' : α < 2) (hτ : 0 < τ) (htau : τ ≤ Stretch.window hi)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) :
    ∀ᶠ l : ℝ in atTop, Transition α τ c₀ β cA CA lo hi c C l := by
  have hsize := StretchClock.sizes_eventually C hβ
  have he := st_t hα hα' h.low h.high hlo hlh hτ hc₀
  have hq := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_q
  have ht : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 2,hsize,he,hq.eventually (gt_mem_nhds hlo),
    ht.eventually (large_scales h.unif hc₀),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_ge_atTop C]
    with l hl r he hq' hth hratio
  let L := nextScale l
  let Q := q l
  intro f hf T P p hp hq₁ hT hs hprod M F b old A R ν B d
  have hlp : 0 < l := by linarith
  have hll : C*l ≤ L := by
    change C*l ≤ l^(5/4:ℝ)
    rw [show (5/4:ℝ) = 1/4 + 1 by norm_num,Real.rpow_add_one hlp.ne']
    exact mul_le_mul_of_nonneg_right hratio hlp.le
  have step : Step α τ c₀ β cA CA lo hi f L Q l P p T c C K κ :=
    ⟨h,r,hth,hlo,hα,hα',hτ,htau,hc₀',hf,hl,hll,hp,hq₁,hT,hs,hprod⟩
  obtain ⟨a,ha,_,_,_,_,_,hLate⟩ := (he f hf T P F b (step.data old)).joining
  have ha' := (sub_nonneg.mpr hs).trans ha.1.le
  have hH := mul_pos (q_pos l) (zero_lt_one.trans_le hp)
  have hS := le_trans (show 0 ≤ τ*L^40 by positivity) step.cost
  have hQ : q l ^ (-(1/2):ℝ) ≤ f :=
    le_trans (show q l ^ (-(1/2):ℝ) < lo from hq').le hf.1
  have hr := StretchClock.ready F hLate ha' hS hH hα hα' (hlo.trans_le hf.1) hQ
  have hv : ContinuousOn ν (Icc 0 T) :=
    continuousOn_const.mul (((show ContinuousOn F.g (Icc 0 T) from
      fun z hz => (F.dg z hz).continuousWithinAt).div_const _).rpow_const
        (fun _ _ => Or.inr hα.le))
  exact ⟨exists_update F d old.cont step.T_pos hv,step.member old d hr ha.1.le⟩

/-- Lemma 6.8(a). The upper and lower constants can be chosen at the
same time as the ones for the first strip. All thresholds follow them. -/
theorem later_strip (hcA : 0 < cA) (hCA : 0 < CA)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hβ : 0 ≤ β)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (C₁ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ c ≤ c₁ ∧ C₁ ≤ C ∧
      ∀ α τ c₀ : ℝ, 0 < α → α < 2 → 0 < τ → τ ≤ Stretch.window hi → 0 < c₀ → c₀ ≤ 1 →
      ∀ᶠ l : ℝ in atTop, Transition α τ c₀ β cA CA lo hi c C l := by
  obtain ⟨c,C,K,κ,hc,hC,h⟩ := choose_common hcA hCA hlo (hlo.trans_le hlh) β hc₁ C₁
  exact ⟨c,C,h.low,h.low_le,h.high,hc,hC,fun _ _ _ => transition h hlo hlh hβ⟩


/-- Instantiate a transition on the actual recursively defined scales.
The induction starts with index zero. -/
theorem Transition.next {L₁ : ℝ} {n : ℕ}
    (h : Transition α τ c₀ β cA CA lo hi c C (Ladder.L L₁ n))
    (h₁ : 1 ≤ L₁) (h₈ : 8 ≤ Real.log L₁)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hf : f ∈ Icc lo hi)
    {F : Frame (time L₁) M}
    (old : Member c C τ (Ladder.L L₁ n) (Ladder.H L₁ n) (Ladder.p L₁ n) F b)
    (A R : ℝ → Mat) :
    let L := Ladder.L L₁ (n+1)
    let H := Ladder.H L₁ (n+1)
    let ν := TimeChange.speed α H (time L₁) F.g
    let B := predicted F ν A
    Input (time L₁) (Ladder.Q L₁ (n+1)) L (FirstScale.duration c₀ f L)
        β cA CA f τ H ν A R →
    Nonempty (Frame (time L₁) (update F ν A R)) ∧
    ∀ G : Frame (time L₁) (update F ν A R),
      Member c C τ L H (Ladder.p L₁ (n+1)) G (b₀ B G) ∧
      (∀ z ∈ Icc 0 (time L₁), F.g z/2 ≤ G.g z) ∧
      (∀ z ∈ Icc 0 (time L₁), 2 * FirstScale.duration c₀ f L / H ≤ (time L₁) - z →
        G.g z ≤ 2 * F.g z) ∧
      (∀ z ∈ interval (time L₁) τ L H, ∀ w ∈ interval (time L₁) τ L H,
        ‖B z-B w‖ ≤ bound CA*H^2*(L⁻¹)^78*|z-w|) := by
  intro L H ν B d
  have hL := zero_lt_one.trans_le h₁
  obtain ⟨hP,_,hq,hT⟩ := Ladder.interface_bounds h₁ n
  obtain ⟨hw,ht⟩ := Ladder.window_le_final h₈ hL hτ hτ' n
  have hp : Ladder.p L₁ n ∈ Icc (0:ℝ) 2 := by
    refine ⟨?_,Ladder.p_bound h₈ hL n⟩
    unfold Ladder.p
    exact Finset.prod_nonneg (fun i _ => add_nonneg zero_le_one (Ladder.loss_pos hL i).le)
  have hprod : Ladder.p L₁ (n+1) = Ladder.p L₁ n*(1+(L⁻¹)^10) := by
    rw [Ladder.p_succ,Ladder.loss,one_div,inv_pow]
  rw [hprod]
  exact h f hf (time L₁) (Ladder.H L₁ n) (Ladder.p L₁ n) hP hq hT (hw.trans ht)
    hp F b old A R d

/-- The first strip and all subsequent strips use a single pair of constants
and a single starting threshold. -/
theorem stretching (hcA : 0 < cA) (hCA : 0 < CA)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hβ : 0 ≤ β) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
      ∀ α τ c₀ : ℝ, 0 < α → α < 2 → 0 < τ → τ ≤ Stretch.window hi → 0 < c₀ → c₀ ≤ 1 →
      ∀ᶠ L₁ : ℝ in atTop, 1 ≤ L₁ ∧ 8 ≤ Real.log L₁ ∧
        (∀ f ∈ Icc lo hi, ∀ A R : ℝ → Mat, FirstStretch.Data cA CA f τ L₁ A R →
          Nonempty (Frame (time L₁) (A+R)) ∧
          ∀ G : Frame (time L₁) (A+R), Member c C τ L₁ 1 (Ladder.p L₁ 0) G (b₀ A G)) ∧
        ∀ n : ℕ, Transition α τ c₀ β cA CA lo hi c C (Ladder.L L₁ n) := by
  obtain ⟨c₁,C₁,h₁,_,_,hfirst⟩ := first_strip hcA hCA hlo (hlo.trans_le hlh)
  obtain ⟨c,C,hc,hc',hC,hlo',hhi',hstep⟩ := later_strip hcA hCA hlo hlh hβ h₁ C₁
  refine ⟨c,C,hc,hc',hC,?_⟩
  intro α τ c₀ ha ha' ht ht' hd hd'
  filter_upwards [eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop 8,
    hfirst,Ladder.all_strips (hstep α τ c₀ ha ha' ht ht' hd hd')] with L₁ hL hlog hf hs
  refine ⟨hL,hlog,?_,hs⟩
  intro f hff A R d
  obtain ⟨hne,hg⟩ := hf f τ hff.1 hff.2 ht ht' A R d
  have hp : Ladder.p L₁ 0 = 1+(L₁⁻¹)^10 := by simp [Ladder.p,Ladder.loss]
  rw [hp]
  exact ⟨hne,fun G => of_first (FirstStretch.Member.weaken G (hg G) (zero_lt_one.trans_le hL) hlo' hhi')⟩


/-- Change the coefficient outside the interval, preserving both frame
functions definitionally. -/
def reframe (G : Frame T N) (he : EqOn M N (Icc 0 T)) : Frame T M where
  g := G.g
  e := G.e
  g_zero := G.g_zero
  e_zero := G.e_zero
  positive := G.positive
  unit := G.unit
  trace := fun z hz => by rw [he hz]; exact G.trace _ hz
  dg := fun z hz => by rw [he hz]; exact G.dg _ hz
  de := fun z hz => by rw [he hz]; exact G.de _ hz

theorem regular_eqOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ → V} {a b D : ℝ} (h : Regular f (Icc a b) D) (he : EqOn f g (Icc a b)) :
    Regular g (Icc a b) D := by
  obtain ⟨⟨k,hk⟩,hd⟩ := h
  refine ⟨⟨k,?_⟩,?_⟩
  · rw [lipschitzOnWith_iff_norm_sub_le] at hk ⊢
    intro x hx y hy
    rw [← he hx,← he hy]
    exact hk hx hy
  · filter_upwards [hd,volume.ae_ne a,volume.ae_ne b] with x hx hxa hxb
    intro hm
    have hn := Icc_mem_nhds (lt_of_le_of_ne hm.1 hxa.symm) (lt_of_le_of_ne hm.2 hxb)
    have he' : g =ᶠ[𝓝 x] f := Filter.mem_of_superset hn (fun _ hu => (he hu).symm)
    have hd' := (hx hm).1.hasDerivAt.congr_of_eventuallyEq he'
    exact ⟨hd'.differentiableAt,by rw [hd'.deriv]; exact (hx hm).2⟩

/-- Transfer the resulting membership to a projected frame whose coefficient
agrees with the update only on [0,T]. The reference shear needs agreement
only on the terminal interval. -/
theorem transport (G : Frame T N) (he : EqOn M N (Icc 0 T)) {b' : ℝ → ℝ}
    (hb : EqOn b b' (interval T τ L H)) (hT : 0 ≤ T) (hs : interval T τ L H ⊆ Icc 0 T)
    (h : Member c C τ L H p (reframe G he) b) : Member c C τ L H p G b' := by
  refine ⟨h.cont.congr he.symm,G.trace,?_,h.grow,h.ratio,?_,?_,?_,
    regular_eqOn h.regN (he.mono hs),regular_eqOn h.regb hb,?_⟩
  · intro z hz
    rw [← he hz]
    exact h.size _ hz
  · intro z hz
    rw [← he (hs hz)]
    exact h.chi _ hz
  · intro z hz
    rw [← he (hs hz)]
    exact h.shear _ hz
  · intro z hz
    rw [← he (hs hz),← hb hz]
    exact h.close _ hz
  · rw [← he (right_mem_Icc.mpr hT)]
    exact h.final


/-- Transfer an operator derivative estimate to all of the entry bounds
used by either strip. This applies after composition with the inverse clock. -/
theorem regular_entries {D s t : ℝ}
    (hd : 0 ≤ D) (hr : Regular A (Icc s t) D) :
    Regular (fun r => (Stretch.entries (A r)).a) (Icc s t) D ∧
    Regular (fun r => (Stretch.entries (A r)).b) (Icc s t) D ∧
    Regular (fun r => (Stretch.entries (A r)).c) (Icc s t) D ∧
    Regular (fun r => (Stretch.entries (A r)).d) (Icc s t) D := by
  have he := fun x hx y hy => box_of_norm (regular_bound (x:=x) (y:=y) hr hx hy)
  refine ⟨Regular.of_bound hd ?_,Regular.of_bound hd ?_,Regular.of_bound hd ?_,
    Regular.of_bound hd ?_⟩
  all_goals intro x hx y hy; rw [Real.norm_eq_abs]
  · exact (he x hx y hy).a
  · exact (he x hx y hy).b
  · exact (he x hx y hy).c
  · exact (he x hx y hy).d


end GsqgSingular.LaterStretch
