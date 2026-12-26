/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/StretchClock.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.EarlyStretch
public import GsqgSingular.ClockContinuity

@[expose] public section

/-!
# The inverse clock on the stretching interval

Step 2 of Lemma 6.8 uses s ∈ [-S,0]. Lemma 5.2 already supplies an inverse
on a larger interval, starting at a data-dependent t₀. We restrict precisely
that inverse, with no new choice. We derive both speed bounds from the
monotonicity and terminal estimates for the frequency.
-/
noncomputable section
namespace GsqgSingular.StretchClock

open Filter Real Set GsqgSingular.MovingFrame GsqgSingular.TimeChange GsqgSingular.StripTimes
open scoped Topology

variable {T a t S α H f Q c C l τ L P lo hi : ℝ}
variable {g b bstar v : ℝ → ℝ} {M : ℝ → Mat}

/-- Positive velocities on the full physical interval. -/
theorem global_change (F : Frame T M) (hT : 0 ≤ T) (hH : 0 < H) (hα : 0 < α) :
    Change 0 T (speed α H T F.g) := by
  have hg : ContinuousOn F.g (Icc 0 T) := fun r hr => (F.dg _ hr).continuousWithinAt
  exact change (left_mem_Icc.mpr hT)
    (continuousOn_const.mul ((hg.div_const _).rpow_const fun _ _ => Or.inr hα.le))
    (fun _ ht => speed_pos _ hH (F.positive _ (right_mem_Icc.mpr hT)) (F.positive _ ht))

theorem global_speed (F : Frame T M) (hH : 0 < H) (hα : 0 < α) (hα' : α < 2)
    (hp : ∀ r s, 0 ≤ r → r ≤ s → s ≤ T → F.g r ≤ 2*F.g s) (ht : t ∈ Icc 0 T) :
    |speed α H T F.g t| ≤ 4*H := by
  have hx := F.positive _ ht
  have hy := F.positive _ (right_mem_Icc.mpr (ht.1.trans ht.2))
  rw [abs_of_pos (speed_pos α hH hy hx),speed,mul_comm 4]
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (div_pos hx hy).le
    ((div_le_iff₀ hy).mpr (hp _ _ ht.1 ht.2 le_rfl)) hα.le).trans
    (calc
       (2:ℝ)^α ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα'.le
       _ = 4 := by norm_num)) hH.le

theorem span_subset (hl : Late a T α C l Q S f g b bstar v) (hS : 0 ≤ S) :
    Icc (-S) 0 ⊆ span a T v :=
  Icc_subset_Icc_left (by linarith only [hl.coefficients.start,hS])

theorem frequency_window (hl : Late a T α C l Q S f g b bstar v) (hS : 0 ≤ S)
    (hQ : Q ^ (-(1/2):ℝ) ≤ f) {s : ℝ} (hs : s ∈ Icc (-S) 0) :
    freq f T g (physical a T v s) ∈ Icc f (2*f) := by
  have hm := hl.coefficients.monotone.1 (span_subset hl hS hs)
    hl.rescale.zero_mem hs.2
  rw [hl.coefficients.final] at hm
  have hnear := hl.coefficients.terminal s ⟨by linarith [hs.1],hs.2⟩
  have hp := (hl.coefficients.pos _ (span_subset hl hS hs)).2
  refine ⟨hm,?_⟩
  have h₁ := (le_of_add_le_of_nonneg_left hnear hp.le).trans hQ
  exact (sub_le_iff_le_add.mp (abs_le.mp h₁).2).trans (by linarith)

theorem speed_window (F : Frame T M)
    (hl : Late a T α C l Q S f F.g b bstar (speed α H T F.g)) (ha : 0 ≤ a)
    (hS : 0 ≤ S) (hH : 0 < H) (hα : 0 < α) (hα' : α < 2)
    (hf : 0 < f) (hQ : Q ^ (-(1/2):ℝ) ≤ f)
    {s : ℝ} (hs : s ∈ Icc (-S) 0) :
    let v := speed α H T F.g
    H/2 ≤ v (physical a T v s) ∧ v (physical a T v s) ≤ H := by
  intro v
  let t := physical a T v s
  have ht : t ∈ Icc 0 T := Icc_subset_Icc_left ha (hl.rescale.back (span_subset hl hS hs))
  have h₁ := F.positive _ (right_mem_Icc.mpr (ht.1.trans ht.2))
  have h₂ := F.positive _ ht
  obtain ⟨hlo,hhi⟩ := frequency_window hl hS hQ hs
  have hfp := hf.trans_le hlo
  constructor
  · apply le_trans _ (terminal_lower hα' hf hH h₁ h₂ hlo)
    rw [← mul_div_assoc,div_le_div_iff₀ (by norm_num : (0:ℝ)<2) hfp]
    linarith only [mul_le_mul_of_nonneg_left hhi hH.le]
  · change speed α H T F.g t ≤ H
    rw [speed_eq α H hf h₁ h₂]
    exact mul_le_of_le_one_right hH.le
      (Real.rpow_le_one (div_pos hf hfp).le ((div_le_one hfp).mpr hlo) (by positivity))

/-- The entry time tₑ is evaluated with the same inverse as §5. -/
def entry (a T S : ℝ) (v : ℝ → ℝ) := physical a T v (-S)

/-- The full clock and inverse on J, including the two endpoint identities. -/
structure Ready (a T S H : ℝ) (v : ℝ → ℝ) : Prop where
  ext : Change 0 T v
  inv : EarlyStretch.Clock (-S) (entry a T S v) T H (physical a T v) v
  left : ∀ s ∈ Icc (-S) 0, clock T v (physical a T v s) = s
  old : ∀ s ∈ Icc (-S) 0, physical a T v s ∈ Icc a T
  scale : 0 < H

theorem ready (F : Frame T M)
    (hl : Late a T α C l Q S f F.g b bstar (speed α H T F.g)) (ha : 0 ≤ a)
    (hS : 0 ≤ S) (hH : 0 < H) (hα : 0 < α) (hα' : α < 2)
    (hf : 0 < f) (hQ : Q ^ (-(1/2):ℝ) ≤ f) :
    Ready a T S H (speed α H T F.g) := by
  have hc := hl.rescale
  have hsub := span_subset hl hS
  refine ⟨global_change F (ha.trans hc.start) hH hα,
    ⟨rfl,hc.final,neg_nonpos.mpr hS,?_,?_,?_⟩,fun _ hs => hc.right (hsub hs),
    fun _ hs => hc.back (hsub hs),hH⟩
  · exact fun _ hs => Icc_subset_Icc_left ha (hc.back (hsub hs))
  · exact fun _ hs => speed_window F hl ha hS hH hα hα' hf hQ hs
  · exact fun _ hs => (hc.inverse_derivative _ (hsub hs)).mono hsub

namespace Ready
variable (h : Ready a T S H v)
include h

theorem at_entry : clock T v (entry a T S v) = -S :=
  h.left _ (left_mem_Icc.mpr h.inv.origin)

theorem entry_mem : entry a T S v ∈ Icc 0 T :=
  h.inv.maps (left_mem_Icc.mpr h.inv.origin)

theorem entry_old : entry a T S v ∈ Icc a T :=
  h.old _ (left_mem_Icc.mpr h.inv.origin)

theorem before (ht : t ∈ Icc 0 (entry a T S v)) : clock T v t ≤ -S :=
  (h.ext.strict.monotoneOn ⟨ht.1,ht.2.trans h.entry_mem.2⟩ h.entry_mem ht.2).trans_eq h.at_entry

theorem after (ht : t ∈ Icc (entry a T S v) T) :
    clock T v t ∈ Icc (-S) 0 ∧ physical a T v (clock T v t) = t := by
  obtain ⟨s,hs,hs'⟩ := h.inv.preimage (right_mem_Icc.mpr h.inv.origin)
    (show t ∈ Icc (entry a T S v) (physical a T v 0) by rw [h.inv.finish]; exact ht)
  rw [← hs',h.left _ hs]
  exact ⟨hs,rfl⟩

/-- The inverse clock travels at a speed between 1/H and 2/H. -/
theorem elapsed {s : ℝ} (hs : s ∈ Icc (-S) 0) :
    (-s)/H ≤ T-physical a T v s ∧ T-physical a T v s ≤ 2*(-s)/H := by
  have hp := h.scale
  have hz := right_mem_Icc.mpr h.inv.origin
  have hl : ∀ z ∈ Icc (-S) 0, H⁻¹ ≤ (v (physical a T v z))⁻¹ := by
    intro z hz
    have hv : 0 < v (physical a T v z) := by linarith [(h.inv.speed _ hz).1]
    simpa only [one_div] using one_div_le_one_div_of_le hv (h.inv.speed _ hz).2
  have hu : ∀ z ∈ Icc (-S) 0, -(2/H) ≤ -(v (physical a T v z))⁻¹ := by
    intro z hz
    apply neg_le_neg
    calc
      _ ≤ (H/2)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le
          (show 0 < H/2 by positivity) (h.inv.speed _ hz).1
      _ = _ := by field_simp
  have h₁ := line_bound h.inv.deriv hl hs hz hs.2
  have h₂ := line_bound (fun z hz => (h.inv.deriv _ hz).neg) hu hs hz hs.2
  simp only [Pi.neg_apply,h.inv.finish] at h₁ h₂
  simp only [div_eq_mul_inv] at h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem physical_window {D : ℝ} (hd : D ≤ S) (ht : t ∈ Icc (T-D/H) T) :
    t ∈ Icc (entry a T S v) T ∧ clock T v t ∈ Icc (-D) 0 ∧
      physical a T v (clock T v t) = t ∧ v t ∈ Icc (H/2) H := by
  have hp := h.scale
  have hw := (h.elapsed (left_mem_Icc.mpr h.inv.origin)).1
  rw [neg_neg] at hw
  have he : t ∈ Icc (entry a T S v) T :=
    ⟨by unfold entry; linarith only [hw,ht.1,div_le_div_of_nonneg_right hd hp.le],ht.2⟩
  obtain ⟨hs,hte⟩ := h.after he
  have hl := (h.elapsed hs).1
  rw [hte] at hl
  have hspeed := h.inv.speed _ hs
  rw [hte] at hspeed
  refine ⟨he,⟨?_,hs.2⟩,hte,hspeed⟩
  have := (div_le_div_iff_of_pos_right hp).mp
    (show -clock T v t / H ≤ D/H by linarith only [ht.1,hl])
  linarith

end Ready

variable {X : Type*} [TopologicalSpace X]
variable {Y : X → ℝ → Mat} {F : ∀ x, Frame T (Y x)} {a₀ : X → ℝ}
variable {b₀ : X → ℝ → ℝ}

/-- The canonical inverse restricted to the fixed stretching interval. -/
def restricted (α H S : ℝ) (F : ∀ x, Frame T (Y x)) (a₀ : X → ℝ)
    (z : X × Icc (-S) 0) :=
  physical (a₀ z.1) T (ClockContinuity.vel α H F z.1) z.2

omit [TopologicalSpace X] in
theorem restrict_eq
    (hl : ∀ x, Late (a₀ x) T α C l Q S f (F x).g (b₀ x) (transverse (F x))
      (ClockContinuity.vel α H F x))
    (hS : 0 ≤ S) (z : X × Icc (-S) 0) :
    restricted α H S F a₀ z = ClockContinuity.oldTime α H F a₀ z.1 z.2 := by
  have hs := span_subset (hl z.1) hS z.2.property
  unfold restricted ClockContinuity.oldTime ClockContinuity.inverse
    ClockContinuity.extend ClockContinuity.first
  rw [max_eq_left hs.1]

private theorem restrict_interval {u : X → ℝ → ℝ}
    (hc : Continuous fun z : X × Icc (-(Q^2)) 0 => u z.1 z.2)
    (hm : ∀ z : X × Icc (-S) 0, (z.2:ℝ) ∈ Icc (-(Q^2)) 0) :
    Continuous fun z : X × Icc (-S) 0 => u z.1 z.2 := by
  let i : X × Icc (-S) 0 → X × Icc (-(Q^2)) 0 := fun z => (z.1,⟨z.2,hm z⟩)
  have hi : Continuous i :=
    continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).subtype_mk hm)
  exact hc.comp hi

theorem restrict_cont
    (hl : ∀ x, Late (a₀ x) T α C l Q S f (F x).g (b₀ x) (transverse (F x))
      (ClockContinuity.vel α H F x))
    (hS : 0 ≤ S) (hc : ClockContinuity.Coefficients α H f Q F b₀ a₀) :
    Continuous (restricted α H S F a₀) := by
  have hm (z : X × Icc (-S) 0) : (z.2:ℝ) ∈ Icc (-(Q^2)) 0 := by
    have hi := (abs_le.mp (hl z.1).coefficients.length).1
    exact ⟨hi.trans (span_subset (hl z.1) hS z.2.property).1,z.2.property.2⟩
  have he : restricted α H S F a₀ = fun z =>
      ClockContinuity.oldTime α H F a₀ z.1 z.2 := funext (restrict_eq hl hS)
  rw [he]
  exact restrict_interval (u := ClockContinuity.oldTime α H F a₀) hc.change.back hm

private theorem restrict_at_entry {u : X → ℝ → ℝ}
    (hc : Continuous fun z : X × Icc (-S) 0 => u z.1 z.2) (hS : 0 ≤ S) :
    Continuous (fun x => u x (-S)) := by
  let e : Icc (-S) 0 := ⟨-S,left_mem_Icc.mpr (neg_nonpos.mpr hS)⟩
  have hi : Continuous (fun x : X => (x,e)) := continuous_id.prodMk continuous_const
  exact hc.comp hi

theorem entry_cont
    (hl : ∀ x, Late (a₀ x) T α C l Q S f (F x).g (b₀ x) (transverse (F x))
      (ClockContinuity.vel α H F x))
    (hS : 0 ≤ S) (hc : ClockContinuity.Coefficients α H f Q F b₀ a₀) :
    Continuous (fun x => entry (a₀ x) T S (ClockContinuity.vel α H F x)) := by
  exact restrict_at_entry
    (u := fun x => physical (a₀ x) T (ClockContinuity.vel α H F x))
    (restrict_cont hl hS hc) hS

/-- Simultaneous construction of the clocks and continuous family from
the conclusion of Lemma 5.2. -/
theorem build (hα : 0 < α) (hα' : α < 2) (hS : 0 ≤ S) (hf : 0 < f)
    (hH : 0 < Q*P) (hQ : Q ^ (-(1/2):ℝ) ≤ f)
    (ha : 0 ≤ T-τ*l^40/P) (hT : 0 ≤ T)
    (hM : Continuous fun z : X × Icc 0 T => Y z.1 z.2)
    (hb : Continuous fun z : X × Icc (T-τ*l^40/P) T => b₀ z.1 z.2)
    (h : ∀ x, Estimates T P α c C τ l Q S lo hi f (F x) (b₀ x)) :
    ∃ a₀ : X → ℝ,
      (∀ x, a₀ x ∈ Ioo (T-τ*l^40/P) T ∧
        Ready (a₀ x) T S (Q*P) (ClockContinuity.vel α (Q*P) F x)) ∧
      Continuous (restricted α (Q*P) S F a₀) ∧
      Continuous (fun x => entry (a₀ x) T S (ClockContinuity.vel α (Q*P) F x)) ∧
      ClockContinuity.Coefficients α (Q*P) f Q F b₀ a₀ := by
  obtain ⟨u,hu,hc⟩ := ClockContinuity.of_estimates ha hT hM hb h
  have hl := fun x => (hu x).2.2.2
  refine ⟨u,?_,restrict_cont hl hS hc,entry_cont hl hS hc,hc⟩
  exact fun x => ⟨(hu x).1,ready (F x) (hl x) (ha.trans (hu x).1.1.le)
    hS hH hα hα' hf hQ⟩
/-- Existence and continuity of the canonical clocks, simultaneously for
all admissible families after one scale threshold. -/
theorem eventual {c₀ : ℝ}
    (hα : 0 < α) (hα' : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hτ : 0 < τ) (hc₀ : 0 < c₀) :
    ∀ᶠ l : ℝ in atTop, ∀ f ∈ Icc lo hi, ∀ (T P : ℝ) (Y : X → ℝ → Mat)
      (F : ∀ x, Frame T (Y x)) (b₀ : X → ℝ → ℝ),
      0 ≤ T → 0 ≤ T-τ*l^40/P → 0 < P →
      (Continuous fun z : X × Icc 0 T => Y z.1 z.2) →
      (Continuous fun z : X × Icc (T-τ*l^40/P) T => b₀ z.1 z.2) →
      (∀ x, Data T P c C τ l (nextScale l) (q l) (F x) (b₀ x)) →
      let S := FirstScale.duration c₀ f (nextScale l)
      ∃ a₀ : X → ℝ,
        (∀ x, a₀ x ∈ Ioo (T-τ*l^40/P) T ∧
          Ready (a₀ x) T S (q l*P) (ClockContinuity.vel α (q l*P) F x)) ∧
        Continuous (restricted α (q l*P) S F a₀) ∧
        Continuous (fun x => entry (a₀ x) T S (ClockContinuity.vel α (q l*P) F x)) ∧
        ClockContinuity.Coefficients α (q l*P) f (q l) F b₀ a₀ := by
  have hq := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_q
  filter_upwards [eventually_gt_atTop 0, hq.eventually (gt_mem_nhds hlo),
    st_t hα hα' hc hC hlo hlh hτ hc₀] with l hl hq' he
  intro f hf T P Y F b₀ hT ha hP hM hb h
  have hL : 0 < nextScale l := by unfold nextScale; positivity
  have hf' := hlo.trans_le hf.1
  have hS : 0 ≤ FirstScale.duration c₀ f (nextScale l) :=
    le_trans (by have := hf'.trans_le hf.2; positivity)
      (FirstScale.duration_bounds hL hc₀ hlo hf.1 hf.2).1
  have hQ : q l ^ (-(1/2):ℝ) ≤ f := le_trans (show q l ^ (-(1/2):ℝ) < lo from hq').le hf.1
  exact build hα hα' hS hf' (mul_pos (q_pos l) hP) hQ ha hT hM hb
    (fun x => he f hf T P (F x) (b₀ x) (h x))

theorem Ready.entry_lower (h : Ready a T S H v) :
    T-2*S/H ≤ entry a T S v := by
  have hi := (h.elapsed (left_mem_Icc.mpr h.inv.origin)).2
  rw [neg_neg] at hi
  unfold entry
  linarith

/-- The physical window Iⱼ maps into the range where the positive
slope and the derivative bounds both apply. -/
theorem Ready.terminal (h : Ready a T S H v) (hL : 0 < L) (hτ : 0 ≤ τ)
    (htau : τ ≤ Stretch.window hi)
    (hd : τ*L^40 ≤ S) (ht : t ∈ Icc (T-τ*L^40/H) T) :
    t ∈ Icc (entry a T S v) T ∧
    clock T v t ∈ Icc (0-Stretch.window hi/(L⁻¹)^40) 0 ∧
    clock T v t ∈ Icc (-(2*τ*L^40)) 0 ∧
    physical a T v (clock T v t) = t ∧ v t ∈ Icc (H/2) H := by
  obtain ⟨hm,hc,hp,hv⟩ := h.physical_window hd ht
  rw [inv_pow,div_inv_eq_mul]
  have hpow : 0 ≤ L^40 := by positivity
  refine ⟨hm,⟨?_,hc.2⟩,⟨?_,hc.2⟩,hp,hv⟩
  · linarith only [hc.1,mul_le_mul_of_nonneg_right htau hpow]
  · linarith only [hc.1,mul_nonneg hτ hpow]


/-! ## Interface with the physical strip -/

open GsqgSingular.EarlyStretch
variable {A R : ℝ → Mat} {β cA CA c₀ K κ : ℝ}

/-- The part of (S4) used in the scalar stretching theorem. The inputs
are functions of physical time. In particular no bounds on the conjugated
matrix are requested here. -/
structure Strip (T Q L S β cA CA f : ℝ) (v : ℝ → ℝ) (A R : ℝ → Mat) : Prop where
  trace : ∀ r ∈ Icc 0 T, traceless (A r)
  perturb : ∀ r ∈ Icc 0 T, FirstStretch.Box (R r) (FirstStretch.error L/2)
  start : ∀ r ∈ Icc 0 T, clock T v r ≤ -S →
    FirstStretch.Box (A r - base β) (Q*(Q⁻¹)^500)
  upper : ∀ r ∈ Icc 0 T, clock T v r ∈ Icc (-S) 0 →
    cA ≤ (Stretch.entries (A r)).b ∧ (Stretch.entries (A r)).b ≤ CA
  diag : ∀ r ∈ Icc 0 T, clock T v r ∈ Icc (-S) 0 →
    |(Stretch.entries (A r)).a| ≤ CA*Stretch.wave L⁻¹ f (clock T v r)+(L⁻¹)^400
  lower : ∀ r ∈ Icc 0 T, clock T v r ∈ Icc (-S) 0 →
    cA*Stretch.wave L⁻¹ f (clock T v r)-(L⁻¹)^400 ≤ (Stretch.entries (A r)).c ∧
    (Stretch.entries (A r)).c ≤ CA*Stretch.wave L⁻¹ f (clock T v r)+(L⁻¹)^400

structure Sizes (L Q C β : ℝ) : Prop where
  large : 16 ≤ L
  old : C ≤ L
  beta : 0 ≤ β ∧ β ≤ Q
  q : L^402 ≤ Q
  residual : Q^500 ≤ Real.exp (L ^ (1/10 : ℝ))

theorem Sizes.ge {n : ℕ} (h : Sizes L Q C β) (hn : n ≤ 402) :
    L^n ≤ Q := (pow_le_pow_right₀ (by linarith [h.large]) hn).trans h.q

theorem Sizes.scale (h : Sizes L Q C β) : L ≤ Q := by
  simpa using h.ge (show 1 ≤ 402 by norm_num)

variable {F₀ : Frame T M}

theorem Ready.early (h : Ready a T S (Q*P) (speed α (Q*P) T F₀.g))
    (d : Strip T Q L S β cA CA f (speed α (Q*P) T F₀.g) A R)
    (r : Sizes L Q C β) (old : Data T P c C τ l L Q F₀ b)
    (hα : 0 < α) (hα' : α < 2)
    (hprev : ∀ r s, 0 ≤ r → r ≤ s → s ≤ T → F₀.g r ≤ 2*F₀.g s)
    (hm : ∀ r ∈ Icc 0 T, ‖M r‖ ≤ C*P) :
    let v := speed α (Q*P) T F₀.g
    Early F₀ v A R β Q (Q*P) (entry a T S v) := by
  intro v
  have hq := r.large.trans r.scale
  have hp := zero_lt_one.trans_le old.scale
  have hs : Icc 0 (entry a T S v) ⊆ Icc 0 T := Icc_subset_Icc_right h.entry_mem.2
  refine build_early F₀ h.entry_mem.1 h.entry_mem.2
    (old.time.trans (r.ge (by norm_num))) hq old.height r.beta hprev ?_
    (fun _ ht => global_speed F₀ h.scale hα hα' hprev (hs ht)) le_rfl
    (fun _ ht => d.start _ (hs ht) (h.before ht)) (fun _ ht => d.perturb _ (hs ht)) r.residual
  intro t ht
  have h₁ := mul_le_mul_of_nonneg_right (r.old.trans r.scale) hp.le
  have h₂ := le_mul_of_one_le_left h.scale.le (show 1 ≤ Q by linarith)
  exact (hm _ (hs ht)).trans (h₁.trans h₂)

theorem Ready.late (h : Ready a T S (Q*P) v)
    (d : Strip T Q L S β cA CA f v A R)
    (r : Sizes L Q C β) (hP : 1 ≤ P)
    (hm : ∀ r ∈ Icc 0 T, ‖M r‖ ≤ C*P) :
    LateData M A R (physical a T v) (-S) cA CA f L (FirstStretch.error L/2) (Q*P) := by
  have h₁ (s) (hs : s ∈ Icc (-S) 0) : clock T v (physical a T v s) ∈ Icc (-S) 0 := by
    rw [h.left _ hs]
    exact hs
  have hE : FirstStretch.error L/2 ≤ 1 := by
    have hp := zero_lt_one.trans_le (show 1 ≤ L by linarith [r.large])
    have he : FirstStretch.error L ≤ 1 := Real.exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (by positivity))
    linarith
  refine ⟨fun _ hs => d.trace _ (h.inv.maps hs),fun s hs => d.upper _ (h.inv.maps hs) (h₁ s hs),
    ?_,?_,fun _ hs => d.perturb _ (h.inv.maps hs),fun _ hs =>
      old_budget r.large r.old r.q hP rfl (hm _ (h.inv.maps hs)) hE⟩
  · intro s hs
    simpa only [h.left _ hs] using d.diag _ (h.inv.maps hs) (h₁ s hs)
  · intro s hs
    simpa only [h.left _ hs] using d.lower _ (h.inv.maps hs) (h₁ s hs)

theorem assemble (h : Ready a T S (Q*P) (speed α (Q*P) T F₀.g))
    (d : Strip T Q L S β cA CA f (speed α (Q*P) T F₀.g) A R)
    (r : Sizes L Q C β) (old : Data T P c C τ l L Q F₀ b)
    (hα : 0 < α) (hα' : α < 2)
    (hprev : ∀ r s, 0 ≤ r → r ≤ s → s ≤ T → F₀.g r ≤ 2*F₀.g s)
    (hm : ∀ r ∈ Icc 0 T, ‖M r‖ ≤ C*P)
    (hu : Uniform cA CA K κ lo hi) (hl : Threshold cA CA K κ lo hi c₀ L)
    (hc₀ : c₀ ≤ 1) (hlo : 0 < lo) (hf : f ∈ Icc lo hi)
    (hS : S = FirstScale.duration c₀ f L)
    (G : Frame T (update F₀ (speed α (Q*P) T F₀.g) A R)) :
    MainStrip F₀ G (physical a T (speed α (Q*P) T F₀.g)) (-S) cA CA K κ
      (Stretch.window hi) (max 1 (1/lo)) (Real.exp (-1)) L f := by
  have he := h.early d r old hα hα' hprev hm
  have hd := h.late d r old.scale hm
  apply main_strip F₀ G he h.inv hd hu hl h.scale r.scale hc₀ hlo hf.1 hf.2
  rw [hS,FirstScale.duration,FirstScale.growth,div_div_eq_mul_div]
  ring

theorem sizes_eventually (C : ℝ) (hβ : 0 ≤ β) :
    ∀ᶠ l : ℝ in atTop, Sizes (nextScale l) (q l) C β := by
  have hs : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  have h₁ := power_absorbed 1 (5/4*402) zero_lt_one
  have h₂ := log_losses 0 500 0 (by norm_num : (0:ℝ) < 5/4*(1/10))
    (by norm_num : (0:ℝ) < 5/4*(1/10)) zero_lt_one
  filter_upwards [hs.eventually_ge_atTop 16,hs.eventually_ge_atTop C,
    tendsto_q.eventually_ge_atTop β,eventually_gt_atTop 0,h₁,h₂] with l hl hc hb hp hq hr
  refine ⟨hl,hc,⟨hβ,hb⟩,?_,?_⟩
  · rw [one_mul,Real.rpow_one,Real.rpow_mul hp.le,
      show (402:ℝ) = ↑(402:ℕ) by norm_num,Real.rpow_natCast] at hq
    exact hq
  · rw [← Real.log_le_log_iff (pow_pos (q_pos _) _) (Real.exp_pos _),Real.log_pow,
      Real.log_exp,nextScale,← Real.rpow_mul hp.le]
    push_cast
    linarith only [hr]

theorem Sizes.strain (r : Sizes L Q C β) (hP : 0 < P) (hl : 1 ≤ l) (hC : 0 < C) :
    C*P/l^39 ≤ Q*P*(L⁻¹)^100 := by
  have hL : 0 < L := by linarith [r.large]
  calc
    _ ≤ C*P := div_le_self (by positivity) (one_le_pow₀ hl)
    _ ≤ L*P := mul_le_mul_of_nonneg_right r.old hP.le
    _ = L^101*P*(L⁻¹)^100 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (r.ge (by norm_num)) hP.le) (by positivity)

theorem duration_window (hL : 0 < L) (hc₀ : L⁻¹ ≤ c₀) (hf : 0 < f)
    (hf' : f ≤ hi) (hτ : 0 ≤ τ) (htau : τ ≤ Stretch.window hi) :
    τ*L^40 ≤ FirstScale.duration c₀ f L := by
  have hp := hf.trans_le hf'
  have hu : τ ≤ 1/(4*hi) := htau.trans (min_le_right _ _)
  have h₁ : τ*f ≤ c₀*L := by
    linarith only [mul_le_mul_of_nonneg_left hf' hτ, (inv_le_iff_one_le_mul₀ hL).mp hc₀,
      (le_div_iff₀ (by positivity : 0 < 4*hi)).mp hu]
  rw [FirstScale.duration,FirstScale.growth,div_div_eq_mul_div,le_div_iff₀ hf]
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ L^40 by positivity)]

/-- The rates used in (M2) and the terminal estimate (M3), all at the
actual physical times in Iⱼ and for the actual perturbed field. -/
theorem rates (h : Ready a T S (Q*P) v) (ha : T-τ*l^40/P ≤ a)
    (r : Sizes L Q C β) (old : Data T P c C τ l L Q F₀ b)
    (hc : 0 < c) (hC : 0 < C) (hl : 1 ≤ l)
    (hτ : 0 ≤ τ) (htau : τ ≤ Stretch.window hi) (hd : τ*L^40 ≤ S)
    (G : Frame T (update F₀ v A R))
    (hstrip : MainStrip F₀ G (physical a T v) (-S) cA CA K κ (Stretch.window hi)
      (max 1 (1/lo)) (Real.exp (-1)) L f)
    (ht : t ∈ Icc (T-τ*L^40/(Q*P)) T) :
    let N := update F₀ v A R t
    let e := G.e t
    let H := Q*P
    cA*κ/8*(H*(L⁻¹)^39) ≤ chi N e ∧ chi N e ≤ (1+3*cA*κ/16+4*CA*K)*(H*(L⁻¹)^39) ∧
    cA*H/16 ≤ shear N e ∧ shear N e ≤ H*(2*CA+cA*κ/8) ∧ cA*H/64 ≤ ‖N‖ := by
  have hP := zero_lt_one.trans_le old.scale
  have hL : 0 < L := by linarith [r.large]
  obtain ⟨hm,hs,_,hback,_⟩ := h.terminal hL hτ htau hd ht
  have ht' : t ∈ Icc (T-τ*l^40/P) T := ⟨(ha.trans h.entry_old.1).trans hm.1,hm.2⟩
  have hr := old.h2.strain t ht'
  have hp := zero_lt_one.trans_le hl
  have hlo : 0 ≤ chi (M t) (F₀.e t) := le_trans (by positivity) hr.1
  have hhi := hr.2.trans (r.strain hP hl hC)
  have he := terminal_rates F₀ G h.inv hstrip hs h.scale
    (by rw [hback]; exact hlo) (by rw [hback]; exact hhi)
  rw [hback] at he
  exact he

end GsqgSingular.StretchClock
