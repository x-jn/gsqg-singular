/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungLate

@[expose] public section

/-!
# Joining the actual strip to the family of younger sources

The time map and its level are obtained from the admissible frame, not
supplied by an extra clock assumption. The same frequency works for
the old field and for periodizing the younger potential.
-/

noncomputable section
open Set Filter Real
open scoped Topology

namespace GsqgSingular.PreparedYoung
open Scales FrameChain
open StripTimes (q nextScale exponent)
open PacketBudget (q_scales next_scales)
open TrialUpdate (Trials packetRate)
open ClockContinuity (lam)

variable {α lo hi Cₘ f c C b τ : ℝ} {i : ℕ}
  {p : Stage b}

theorem stage_data (hb : 8 ≤ b) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (hp : p.admissible c C τ i) :
    TimeChange.Data (T b) (H b i) c C τ (L b i)
      (nextScale (L b i)) (q (L b i)) p.F p.ref := by
  have hlog : 8 ≤ log (L b 0) := by rwa [L_zero,log_exp]
  have hb' : 0 < b := by linarith
  have hw := Ladder.window_le_final hlog (L_pos b 0) ht ht' i
  rw [(ladder b i).1,(ladder b i).2.2] at hw
  have hh : 2 ≤ L b i := (le_trans (show 2 ≤ L b 0 by
    linarith [Real.log_le_sub_one_of_pos (L_pos b 0)]) ((L_strictMono hb').monotone
      (Nat.zero_le i)))
  rw [next_scales,q_scales]
  unfold Stage.admissible at hp
  exact hp.data (one_le_H b i) (by rw [← H_succ]; exact H_le_Q_cube b _)
    (T_le_pow hb' _) (hw.1.trans hw.2) ((Ladder.p_bound hlog (L_pos _ _) i).trans hh)


theorem stage_frequency (hb : 8 ≤ b) (hlo : 0 < lo) (hf : f ∈ Icc lo hi)
    (hp : p.admissible c C τ i) (hhi : 4 * hi ≤ exp (L b i))
    {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    TimeChange.freq f (T b) p.F.g t ∈
      Icc (lo/(L b i)^2) (exp ((2*C+1)*L b i)) := by
  have hlog : 8 ≤ log (L b 0) := by rwa [L_zero,log_exp]
  have hp' := Ladder.p_bound hlog (L_pos b 0) i
  have hh : 2 ≤ L b i := (le_trans (show 2 ≤ L b 0 by
    linarith [Real.log_le_sub_one_of_pos (L_pos b 0)]) ((L_strictMono (by linarith : 0 < b)).monotone
      (Nat.zero_le i)))
  unfold Stage.admissible at hp
  have hT := p.F.positive _ (right_mem_Icc.mpr (T_pos b).le)
  have h := p.F.positive _ ht
  have hv := (hp.ratio t _ ht.1 ht.2 le_rfl).trans
    (mul_le_mul_of_nonneg_right (hp'.trans hh) hT.le)
  have hu := (hp.ratio 0 t le_rfl ht.1 ht.2).trans
    (mul_le_mul_of_nonneg_right hp' h.le)
  rw [p.F.g_zero] at hu
  have hL := L_pos b i
  rw [TimeChange.freq,mem_Icc,div_le_div_iff₀ (by positivity) (by positivity),
    div_le_iff₀ (by positivity)]
  constructor
  · calc
      _ ≤ f * (L b i * p.F.g (T b)) ^ 2 :=
        mul_le_mul hf.1 (pow_le_pow_left₀ h.le hv _) (sq_nonneg _) (hlo.le.trans hf.1)
      _ = _ := by ring

  · have h₂ : hi ≤ exp (L b i) * p.F.g t ^ 2 := by
      linarith only [hhi,mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) hu 2) (exp_pos (L b i)).le]
    calc
      _ ≤ exp (L b i) * p.F.g t ^ 2 * exp (C*L b i) ^ 2 :=
        mul_le_mul (hf.2.trans h₂) (pow_le_pow_left₀ hT.le hp.grow.2 _)
          (sq_nonneg _) (by positivity)
      _ = _ := by
        rw [← Real.exp_natCast_mul,show (2*C+1)*L b i = L b i + (2:ℕ)*(C*L b i) by push_cast; ring,
          Real.exp_add]
        ring

variable {X : Type*} [TopologicalSpace X] {y : X → Stage b}

theorem restricted_ref (hy : Family y) (h : 0 ≤ T b - τ*(L b i)^40/H b i) :
    Continuous fun z : X × Icc (T b - τ*(L b i)^40/H b i) (T b) => (y z.1).ref z.2 := by
  let U := Icc (T b - τ*(L b i)^40/H b i) (T b)
  have hm (z : X × U) : (z.2:ℝ) ∈ Icc 0 (T b) := Icc_subset_Icc_left h z.2.property
  exact hy.ref.comp (continuous_fst.prodMk ((continuous_subtypeVal.comp
    (continuous_snd (X:=X) (Y:=↑U))).subtype_mk hm))


/-- No clock is prescribed. There is a unique crossing on each
admissible path, and the prepared modes on the inverse clock satisfy
the complete estimate together with continuity of the assignment. -/
def Joined (α f Cₘ c C τ b : ℝ) (m i : ℕ) (y : X → Stage b) (a : X → Path) : Prop :=
  let l := L b i
  let r := 16 * packetRate α c
  let F := fun x => (y x).F
  let v := fun x => (y x).ref
  let u := T b - τ*l^40/H b i
  ∃ t : X → ℝ,
    (∀ x, t x ∈ Ioo u (T b) ∧ lam f F x (t x) = q l ^ exponent α ∧
      ∀ s ∈ Icc u (T b), lam f F x s = q l ^ exponent α → s = t x) ∧
    ClockContinuity.Coefficients α (q l*H b i) f (q l) F v t ∧
    FullEstimate α (q l*H b i) f Cₘ C l m r F t a ∧
    ClockCertificate α (q l*H b i) f l (exponent α) F t

theorem Joined.clocks {a : X → Path} {m : ℕ}
    (h : Joined α f Cₘ c C τ b m i y a) (hf : lo ≤ f) :
    let l := L b i
    let F := fun x => (y x).F
    let H₁ := q l*H b i
    ∃ (t : X → ℝ) (σ : X → spanBox l → Icc 0 (T b)),
      (∀ x, t x ∈ Ioo (T b-τ*l^40/H b i) (T b) ∧ lam f F x (t x) = q l ^ exponent α) ∧
      (∀ x s, (σ x s : ℝ) = ClockContinuity.oldTime α H₁ F t x s) ∧
      Continuous (Function.uncurry σ) ∧
      Continuous (Function.uncurry (rate α H₁ f l F t)) ∧
      Continuous (Function.uncurry (lapse α H₁ l F t)) ∧
      ∀ x s, LateAt lo (f/16) (exponent α) l (rate α H₁ f l F t x s)
        (lapse α H₁ l F t x s) := by
  obtain ⟨t,ht,_,_,σ,he,hs,hL,hU,hb⟩ := h
  refine ⟨t,σ,fun x => ⟨(ht x).1,(ht x).2.1⟩,he,hs,hL,hU,?_⟩
  intro x s
  exact ⟨hf.trans (hb x s).1,(hb x s).2⟩

theorem trial_preparation (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (Cₘ : ℝ) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials W α b first c C → Stage b), Family y →
    (∀ z, (y z).admissible c C τ i) →
      let a := fun z => TrialYoung.movingData ha hu.le B n i z (y z)
      let r := 16*packetRate α c
      let l := L b i
      Room α lo Cₘ (exponent α) r l m ∧ Source r l (T b) a ∧
      ∀ f ∈ Icc lo hi, Joined α f Cₘ c C τ b m i y a ∧
        ∀ z, ∀ t ∈ Icc 0 (T b), TimeChange.freq f (T b) (y z).F.g t ∈
          Icc (lo/l^2) (exp ((2*C+1)*l)) := by

  have hα := zero_lt_one.trans ha
  have hr := (TrialUpdate.packetRate_bounds hα hc).1
  have hst := TimeChange.st_t hα hu hc hC hlo hhi ht hr
  filter_upwards [eventually_ge_atTop 8,
    trial_source ha hu hc hC hlo Cₘ (exponent α) m,
    eventually_all_L hst,
    eventually_all_L (StripTimes.tendsto_q.eventually_ge_atTop hi),
    eventually_all_L (Real.tendsto_exp_atTop.eventually_ge_atTop (4*hi))]
      with b hb hs hw hq hh
  intro first hf W B n i y hy had
  obtain ⟨hroom,hs'⟩ := hs first hf W B n i y hy τ had
  refine ⟨hroom,hs',?_⟩
  intro f hfm
  refine ⟨?_,fun z _ h => stage_frequency hb hlo hfm (had z) (hh i) h⟩
  have hlog : 8 ≤ log (L b 0) := by rwa [L_zero,log_exp]
  have hw' := Ladder.window_le_final hlog (L_pos b 0) ht.le ht' i
  rw [(ladder b i).1,(ladder b i).2.2] at hw'
  have ht₀ : 0 ≤ T b - τ*(L b i)^40/H b i := sub_nonneg.mpr (hw'.1.trans hw'.2)
  exact hs'.of_estimates (M:=fun z => (y z).M) (F:=fun z => (y z).F)
    (b:=fun z => (y z).ref) ha hu hlo hfm.1 (hfm.2.trans (hq i)) hroom ht₀
    (T_pos b).le hy.matrix (restricted_ref hy ht₀)
    (fun x => hw i f hfm (T b) (H b i) (y x).F (y x).ref
      (stage_data hb ht.le ht' (had x)))

end GsqgSingular.PreparedYoung

