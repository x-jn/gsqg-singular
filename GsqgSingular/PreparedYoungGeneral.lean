/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungData
public import GsqgSingular.PreparedYoungEndpoint

@[expose] public section

/-!
# Prepared moving potential for general admissible exterior data

Both endpoints of the physical frame are used. The proof constructs the
crossing, the actual inverse clock and a continuous mode assignment on
the full fixed late interval. No fixed support representative is assumed.
-/

noncomputable section
open Set Filter Real
open scoped Topology

namespace GsqgSingular.PreparedYoung
open StripTimes (q nextScale exponent)
open ClockContinuity (lam)
open MovingFrame (Frame Mat)

variable {α P T f lo hi c J τ l C H B r S : ℝ} {m : ℕ}
    {M : ℝ → Mat} {F : Frame T M} {b : ℝ → ℝ}

theorem coarse_frequency (hlo : 0 < lo) (hf : f ∈ Icc lo hi)
    (hd : TimeChange.Data T P c J τ l (nextScale l) (q l) F b)
    (hl : 32 ≤ l) (hhi : 27*hi ≤ l) {t : ℝ} (ht : t ∈ Icc 0 T) :
    TimeChange.freq f T F.g t ∈ Icc (lo/l^2) (exp ((2*J+1)*l)) := by
  have hv := F.positive _ ht
  have hT := F.positive T (right_mem_Icc.mpr (ht.1.trans ht.2))
  have hf' := hlo.trans_le hf.1
  have hl' : 0 < l := by linarith
  have hr := hd.growth t ht T ⟨ht.2,le_rfl⟩
  have hc := TimeChange.freq_compare hf' hT hv hT hr
  rw [TimeChange.freq_final _ hT] at hc
  refine ⟨(div_le_iff₀' (by positivity : 0 < l^2)).mpr (hf.1.trans hc),?_⟩
  have h₁ := hd.growth 0 ⟨le_rfl,ht.1.trans ht.2⟩ t ht
  have h₂ := TimeChange.freq_compare hf' hT (F.positive 0 ⟨le_rfl,ht.1.trans ht.2⟩) hv h₁
  have h₀ : TimeChange.freq f T F.g 0 = f * F.g T ^ 2 := by
    rw [TimeChange.freq,F.g_zero,one_pow,div_one]
  rw [h₀] at h₂

  have h₃ : l^2 * f ≤ exp l := by
    calc
      _ ≤ (l/3)^3 := by
        linarith only [mul_le_mul_of_nonneg_left
          (show f ≤ l/27 by linarith [hf.2]) (sq_nonneg l)]
      _ ≤ (exp (l/3))^3 := pow_le_pow_left₀ (by positivity)
        (by linarith only [Real.add_one_le_exp (l/3)]) _
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  refine h₂.trans ?_
  rw [← mul_assoc,show (2*J+1)*l = l+(2:ℕ)*(J*l) by push_cast; ring,
    Real.exp_add,Real.exp_natCast_mul]
  exact mul_le_mul h₃ (pow_le_pow_left₀ hT.le hd.size _) (sq_nonneg _) (exp_pos _).le

variable {X : Type*} [TopologicalSpace X] {N : X → ℝ → Mat}
    {G : ∀ x, Frame T (N x)} {b₀ : X → ℝ → ℝ} {t₀ : X → ℝ} {a : X → Path}

theorem DataPath.extended (hs : DataPath B r l T a)
    (ha : 1 < α) (hb : α < 2) (hl : 0 < lo) (hf : lo ≤ f) (hf' : f ≤ q l)
    (hr : DataRoom α lo C B (exponent α) r l m)
    (hv : ClockCertificate α H f l (exponent α) G t₀) :
    FullEstimate α H f C J l m r G t₀ a := by
  obtain ⟨σ,he,hσ,hL,hU,hv'⟩ := hv
  have hρ : f/16 ∈ Icc 0 (q l) := ⟨by linarith,by linarith⟩

  have hu (x : X) (s : spanBox l) :
      LateAt lo (f/16) (exponent α) l (rate α H f l G t₀ x s) (lapse α H l G t₀ x s) :=
    ⟨hf.trans (hv' x s).1,(hv' x s).2⟩
  have heq : pullSource α H l G t₀ a = viewed a σ := by
    funext x s
    exact congrArg (a x) (he x s).symm
  let _ : Nonempty (spanBox l) := ⟨⟨0,neg_nonpos.mpr (sq_nonneg _),le_rfl⟩⟩
  rw [FullEstimate,heq]
  exact ⟨hs.lattice (τ:=σ) ha hb hl hr hρ hu J,
    hs.continuity (L:=rate α H f l G t₀) (U:=lapse α H l G t₀)
      ha hb hl hr hρ hσ hL hU hu J⟩

def Realization (α P f lo J C B r τ l : ℝ) (m : ℕ)
    (F : ∀ x, Frame T (N x)) (b₀ : X → ℝ → ℝ) (a : X → Path) : Prop :=
  let H := q l * P
  let u := T - τ*l^40/P
  DataRoom α lo C B (exponent α) r l m ∧
  (∀ x, ∀ t ∈ Icc 0 T, SingleCell α J l (lam f F x t) (a x t)) ∧
  ∃ t : X → ℝ,
    (∀ x, t x ∈ Ioo u T ∧ lam f F x (t x) = q l ^ exponent α ∧
      ∀ s ∈ Icc u T, lam f F x s = q l ^ exponent α → s = t x) ∧
    ClockContinuity.Coefficients α H f (q l) F b₀ t ∧
    ClockCertificate α H f l (exponent α) F t ∧
    FullEstimate α H f C J l m r F t a


/-- The constants and the common lower scale are fixed before the choice
of the parameter space, frame family, or scalar. -/
theorem prepared_l1 (ha : 1 < α) (hb : α < 2)
    (hc : 0 < c) (hJ : 1 ≤ J) (ht : 0 < τ)
    (hl : 0 < lo) (hhi : lo ≤ hi) (hr : 0 < r) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (C B : ℝ) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ f ∈ Icc lo hi,
    ∀ (X : Type*) [TopologicalSpace X] [Nonempty X] (T P : ℝ)
      (N : X → ℝ → Mat) (F : ∀ x, Frame T (N x)) (b : X → ℝ → ℝ) (a : X → Path),
      (Continuous fun z : X × Icc 0 T => N z.1 z.2) →
      (Continuous fun z : X × Icc (T-τ*l^40/P) T => b z.1 z.2) →
      (∀ x, TimeChange.Data T P c J τ l (nextScale l) (q l) (F x) (b x)) →
      DataPath B r l T a → Realization α P f lo J C B r τ l m F b a := by
  have he := TimeChange.st_t (zero_lt_one.trans ha) hb hc hJ hl hhi ht hc₀
  filter_upwards [he,data_room ha hb hl hr C B (exponent α) m,
    packet_period (zero_le_one.trans hJ) α,eventually_ge_atTop (27*hi),
    StripTimes.tendsto_q.eventually_ge_atTop hi]
    with l hst hroom hp htop hq f hf
  intro X inst hx T P N F b a hN hB hd hs
  let v := Classical.arbitrary X
  have hP := zero_lt_one.trans_le (hd v).scale
  have hl' : 0 < l := lt_of_lt_of_le (by norm_num) hroom.1
  have hleft := sub_nonneg.mpr (hd v).window
  have hT : 0 ≤ T := le_trans (by positivity) (hd v).window

  obtain ⟨t,ht₀,hw⟩ := ClockContinuity.of_estimates hleft hT hN hB
    (fun x => hst f hf T P (F x) (b x) (hd x))
  have hcert := certificate (fun x => hleft.trans (ht₀ x).1.1.le)
    (fun x => (ht₀ x).2.1) (fun x => (ht₀ x).2.2.2) hw
  refine ⟨hroom,?_,t,fun x => ⟨(ht₀ x).1,(ht₀ x).2.1,(ht₀ x).2.2.1⟩,hw,hcert,
    hs.extended ha hb hl hf.1 (hf.2.trans hq) hroom hcert⟩
  intro x u hu
  have hv := coarse_frequency hl hf (hd x) hroom.1 htop hu
  have hpos := (show 0 < lo/l^2 by positivity).trans_le hv.1
  exact hs.cell ha hb hroom hpos (hp _ hpos hv.2) x hu

end GsqgSingular.PreparedYoung

