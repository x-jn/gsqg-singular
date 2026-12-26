/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceFramed
public import GsqgSingular.OldFieldClock
public import GsqgSingular.YoungStripLateMoving

@[expose] public section

/-!
# Matching both exterior fields to the actual moving row

No new choice of the crossing time is made. The monotone crossing
lemma applies to the frame already selected by the early evolution.
Its initial clock, final scale, energy and jet exponents are the ones
used in the late linear inverse.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set Filter

namespace GsqgSingular.PreparedYoung.Window
open FrameChain Scales
open TrialChoice (admissibleTimes clockPower)
open EarlyEnergy (Parameters)
open MovingProfile (RowFamily Timed)
open StripTimes (nextScale q q_ge_one exponent)
open OldField (MovingMatch)
open ClockContinuity (lam oldTime)

def Ready (a : Parameters) (c τ b : ℝ) :=
  ∀ (i : ℕ) (Y : Stage b), Y.admissible c a.H τ i → ∀ f ∈ Icc a.lo a.hi,
    TimeChange.Estimates (T b) (H b i) a.α c a.H τ (L b i) (q (L b i))
      (FirstScale.duration a.c f (nextScale (L b i))) a.lo a.hi f Y.F Y.ref

theorem ready (a : Parameters) {c τ : ℝ}
    (hc : 0 < c) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    ∀ᶠ b : ℝ in atTop, Ready a c τ b := by
  filter_upwards [eventually_ge_atTop 8,eventually_all_L
    (TimeChange.st_t (zero_lt_one.trans a.lower) a.upper hc a.strain
      a.positive a.window hτ a.decay)] with b hb hj i Y hy f hf
  exact hj i f hf _ _ _ _ (stage_data hb hτ.le hτ' hy)

def exponentCost (a : Parameters) (p r : ℕ) :=
  max r (WeightedStep.earlyExp (clockPower a.α) p)

theorem exponents (a : Parameters) (l : ℝ) (p r : ℕ) :
    q l ^ r ≤ q l ^ exponentCost a p r ∧
    q l ^ WeightedStep.earlyExp (clockPower a.α) p ≤ q l ^ exponentCost a p r :=
  ⟨pow_le_pow_right₀ (q_ge_one _) (le_max_left ..),
    pow_le_pow_right₀ (q_ge_one _) (le_max_right ..)⟩

variable {a : Parameters} {b c C₀ τ : ℝ} {m i : ℕ}
    {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
    {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
    {F : RowFamily a b i X}
    (hb : admissibleTimes a c τ b)
    (hy : ∀ x, (Y x).admissible c a.H τ i) (hf : F.f ∈ Icc a.lo a.hi)
    (h : Timed a C₀ c τ b m i Y θ P F) (hr : a.c ≤ 1) (p r : ℕ)
    (hw : Ready a c τ b)

abbrev clock (x : X) := (hb.motion hy hf h hr x).clock a.α p r

include hw hy hf h in
theorem crossing (x : X) :
    F.S x ∈ Ioo (T b - τ*(L b i)^40/H b i) (T b) ∧
    lam F.f (fun z => (Y z).F) x (F.S x) = q (L b i) ^ exponent a.α ∧
    ∀ u ∈ Icc (T b - τ*(L b i)^40/H b i) (T b),
      lam F.f (fun z => (Y z).F) x u = q (L b i) ^ exponent a.α → u = F.S x := by
  have hx := (h.1 x).2.2
  obtain ⟨s,_,_,hs,_⟩ := (hw i _ (hy x) _ hf).joining
  have he := hx.2
  rw [← PacketBudget.q_scales] at he
  have hh := hs (F.S x) (Ioo_subset_Icc_self hx.1) he
  exact ⟨hx.1,he,fun u hu he => (hs u hu he).trans hh.symm⟩

include hw in
theorem matched (x : X) :
    MovingMatch a.α a.H a.c F.f (q (L b i)^p) (q (L b i)^r)
      (q (L b i)^WeightedStep.earlyExp (clockPower a.α) p) i (Y x) (F.S x)
      (clock hb hy hf h hr p r x) := by
  obtain ⟨s,_,_,hs,_,_,he,_⟩ := (hw i _ (hy x) _ hf).joining
  have hw' := crossing hy hf h hw x
  have hh := hs (F.S x) (Ioo_subset_Icc_self hw'.1) hw'.2.1
  rw [← hh,← OldField.stage_rate] at he
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,he,(hb i).2 hy hf h x⟩

theorem continuous_start :
    Continuous fun x => (clock hb hy hf h hr p r x).a :=
  (hb.continuous hy hf h hr).2.1

/-- The physical inverse, with both endpoints included. -/
def inverse (x : X) : C((clock hb hy hf h hr p r x).Time,Causal.Time (T b)) := by
  let f := TimeChange.physical (F.S x) (T b) ((Y x).speed a.α i)
  have H := ((hb i).2 hy hf h x).rescale
  have hm (s : (clock hb hy hf h hr p r x).Time) : f s ∈ Icc (F.S x) (T b) :=
    H.back s.property
  have hc : Continuous (fun s : (clock hb hy hf h hr p r x).Time => f s) := by
    obtain ⟨_,hl⟩ := H.lipschitz
    exact continuousOn_iff_continuous_domRestrict.mp hl.continuousOn
  exact ⟨fun s => ⟨f s,(Icc_subset_Icc_left (h.1 x).2.1.le) (hm s)⟩,
    hc.subtype_mk _⟩

theorem inverse_eq (x : X) (s : (clock hb hy hf h hr p r x).Time) :
    (inverse hb hy hf h hr p r x s:ℝ) =
      oldTime a.α (q (L b i)*H b i) (fun x => (Y x).F) F.S x s :=
  (((hb i).2 hy hf h).physical_on (hb i).1 ⟨a.decay,hr⟩ (a.positive.trans_le hf.1)
    x s.property).symm

theorem inverse_on (x : X) (s : (clock hb hy hf h hr p r x).Time) :
    let t := (inverse hb hy hf h hr p r x s:ℝ)
    t ∈ Icc (F.S x) (T b) ∧ TimeChange.clock (T b) ((Y x).speed a.α i) t = s := by
  have H := ((hb i).2 hy hf h x).rescale
  exact ⟨H.back s.property,H.right s.property⟩

theorem inverse_back (x : X) {t : ℝ} (ht : t ∈ Icc (F.S x) (T b)) :
    (inverse hb hy hf h hr p r x
      ⟨TimeChange.clock (T b) ((Y x).speed a.α i) t,
        (hb.exact hy hf h hr x ht).1⟩ : ℝ) = t :=
  ((hb i).2 hy hf h x).rescale.left ht

theorem inverse_scale (x : X) (s : (clock hb hy hf h hr p r x).Time) :
    ((hb.motion hy hf h hr x).stretch a.α p r).lam s =
      (F.frame x).lam (inverse hb hy hf h hr p r x s) := by
  rw [h.frequency]
  rfl

theorem inverse_restrict
    {σ : X → spanBox (L b i) → Icc 0 (T b)}
    (he : ∀ x s, (σ x s:ℝ) =
      oldTime a.α (q (L b i)*H b i) (fun x => (Y x).F) F.S x s)
    (x : X) (s : (clock hb hy hf h hr p r x).Time) :
    inverse hb hy hf h hr p r x s =
      σ x (YoungStrip.Late.embed (clock hb hy hf h hr p r x)
        (show (clock hb hy hf h hr p r x).Q = q (L b i) from rfl) s) := by
  apply Subtype.ext
  rw [inverse_eq,he]
  rfl

include hb hy hf h in
theorem certified :
    ClockCertificate a.α (q (L b i)*H b i) F.f (L b i) (exponent a.α)
      (fun x => (Y x).F) F.S := by
  have hj (x : X) : lam F.f (fun z => (Y z).F) x (F.S x) =
      q (L b i) ^ exponent a.α := by
    rw [PacketBudget.q_scales]
    exact (h.1 x).2.2.2
  have hd := (hb i).2 hy hf h
  refine PreparedYoung.certificate (J:=a.H)
    (S:=FirstScale.duration a.c F.f (nextScale (L b i)))
    (fun x => (h.1 x).2.1.le) hj ?_ h.2.2.1
  rw [TrialChoice.coeff_speed]
  exact hd

end GsqgSingular.PreparedYoung.Window
