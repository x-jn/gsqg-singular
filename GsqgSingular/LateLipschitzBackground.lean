/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateLipschitzRegular
public import GsqgSingular.LateLipschitzPhysical
public import GsqgSingular.CarrierPrincipalOrder

@[expose] public section

/-!
# The actual strong background and its uniform coefficient sum

The data consist of the prepared slow graph, the moving principal
pair and the localized remainder. The leading term uses the full
Gevrey tail and both signs of the carrier. The resulting constant
does not depend on the physical scale, cap or period.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateLipschitz
open scoped LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator

open Filter StripTimes PacketBudget
open PreparedYoung (Strong)
open PreparedYoung.Packet (highSize)
open Carrier.Principal (InTime ell down)
open LateIteration (PlainSmall)

variable {I : LateGraph.Range} {P : Moving} {G : Grid}
  {α d E ε l K ρ Δ A B C D M c₁ : ℝ} {m b c p : ℕ}
  {F : Set ℝ} [CompactSpace F]

def principalSize (I : LateGraph.Range) (M : ℝ) := max 1 (2 * terminal I * (1+M))
def harmonicSize (m : ℕ) (ρ B A : ℝ) :=
  2 * ((B * log 2 + B) * (unitPrice m ρ * A))
def backgroundSize (I : LateGraph.Range) (m : ℕ) (B M C D : ℝ) :=
  C + (harmonicSize m (I.hi/16) B (principalSize I M) + D)

theorem principalSize_one (I : LateGraph.Range) (M : ℝ) : 1 ≤ principalSize I M :=
  le_max_left _ _

theorem harmonicSize_nonneg (m : ℕ) (ρ : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    0 ≤ harmonicSize m ρ B A := by
  have h := unitPrice_pos m ρ
  have h' := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  unfold harmonicSize
  positivity

theorem backgroundSize_nonneg (I : LateGraph.Range) (m : ℕ) (M : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    0 ≤ backgroundSize I m B M C D :=
  add_nonneg hC (add_nonneg (harmonicSize_nonneg _ _ hB
    (zero_le_one.trans (principalSize_one I M))) hD)

theorem tail_price (ha : 1 < α) (hu : α < 2) (hc : 0 < c₁) :
    ∀ᶠ l : ℝ in atTop, nextScale l ^ 5 * exp (-c₁ * √(radius α 30 l)) ≤ 1 := by
  filter_upwards [gevrey_decay (zero_lt_one.trans ha) hu (by norm_num : (1:ℝ) ≤ 30)
      hc zero_lt_one 1, residual_conversion zero_lt_one zero_lt_one 1,
      tendsto_next.eventually (Hyperplane.scaleQ_large 5)]
    with l hcut he hL
  rw [Real.rpow_one,neg_zero,zero_mul,exp_zero] at he
  exact (mul_le_mul hL hcut (exp_pos _).le (q_pos _).le).trans he

theorem costs (m : ℕ) (hρ : P.base ≤ ρ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (ht : P.L ^ 5 * exp (-c₁ * √Δ) ≤ 1) :
    2 * maskTotal m P.base P.L Δ B c₁ A ≤ harmonicSize m ρ B A ∧
    2 * ordinaryPrice m P.base B A ≤ harmonicSize m ρ B A := by
  have he : P.L ^ 5 * (B * exp (-c₁ * √Δ)) ≤ B := by
    rw [mul_left_comm]
    exact mul_le_of_le_one_right hB ht
  have hs : unitPrice m P.base ≤ unitPrice m ρ := by
    unfold unitPrice
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hρ) (by positivity)) (by positivity)
  have hn := add_nonneg (mul_nonneg hB (log_nonneg (by norm_num : (1:ℝ) ≤ 2))) hB
  have h {x : ℝ} (hx : x ≤ B * log 2 + B) :
      2 * (x * (unitPrice m P.base * A)) ≤ harmonicSize m ρ B A :=
    mul_le_mul_of_nonneg_left (mul_le_mul hx (mul_le_mul_of_nonneg_right hs hA)
      (mul_nonneg (unitPrice_pos ..).le hA) hn) (by norm_num)
  exact ⟨h (add_le_add le_rfl he),h (le_add_of_nonneg_right hB)⟩

def leading (P : Moving) (G : Grid) (hK : 0 ≤ K) (Δ : ℝ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (V : C(P.Time,Jet (domain ε) (m+1))) :
    P.Paths G K (domain ε) m :=
  (P.admissible hK).mask G (domain ε) m (etaCoeff G Δ 0)
    (ell G (ENNReal.ofReal K) P.W h₀ hε (down (show 0+m ≤ m+1 by omega) V))

theorem principal (I : LateGraph.Range) (hd : 0 < d) (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c₁) (hB : 0 ≤ B) (M E : ℝ) (b c m p : ℕ) (h₀ : 0 < ε) (hε : ε ≤ 1/10) :
    ∀ᶠ l : ℝ in atTop, ∀ W : Motion (nextScale l) E, W.f ∈ Icc I.lo I.hi → d ≤ W.c₀ →
      let P := W.clock α b c
      let S := W.stretch α b c
      let Δ := radius α 30 l
      let A := harmonicSize m (I.hi/16) B (principalSize I M)
      ∀ {G : Grid} {K : ℝ} (hK : 0 ≤ K), CutBound G Δ 0 (m+1) K P.base B c₁ →
      ∀ (V : C(P.Time,Jet (domain ε) (m+1))) (u : Jet (domain ε) (m+1)),
      InTime P p u V → ‖u‖ ≤ M →
      let e := leading P G hK Δ h₀ hε V
      Sized P (profile P l) A e ∧ ∃ g, Charged P S.lam e g ∧ ∑' i, g i ≤ A := by
  have h := (I.bound_scale (E := E) α b c).mul (I.bound_q.pow p)
  filter_upwards [bounds I hd α E b c m,fade hd h α b c,tail_price ha hu hc]
    with l he hg ht W hW hd' P S Δ A G K hK hb V u hv hu' e
  obtain ⟨_,hr,hp,hi,_⟩ := he W hW hd'
  have hlam (t : P.Time) : 0 ≤ max 1 (S.lam t) := zero_le_one.trans (le_max_left ..)
  let x := fun t : P.Time => max 1 (S.lam t) * ‖V t‖
  have h₁ (t : P.Time) (tI : (t:ℝ) ∈ P.I) : x t ≤ epsilon l ^ 2 := by
    refine (mul_le_mul (stretch_full W α b c t) (hv.1 t tI) (norm_nonneg _) S.nonneg).trans ?_
    rw [← mul_assoc]
    exact (hg W hW hd').1

  have h₂ (t : P.Time) (tJ : (t:ℝ) ∈ P.J) : x t ≤ principalSize I M / 2 * P.r t := by
    refine (mul_le_mul (stretch_late W hW α b c t tJ)
      (hv.late (q_ge_one l) hu' t tJ) (norm_nonneg _) (zero_le_one.trans (terminal_one I))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [show 2 * terminal I * (1+M) ≤ principalSize I M from le_max_right _ _])
      (P.r_pos t).le
  have hx := principal_charge (principalSize_one I M) hr hp hi x
    (fun t => mul_nonneg (hlam t) (norm_nonneg _)) h₁ h₂
  have hp' := zero_le_one.trans (principalSize_one I M)
  have hρ : P.base ≤ I.hi/16 := div_le_div_of_nonneg_right hW.2 (by norm_num)
  obtain ⟨ht₁,ht₂⟩ := costs m hρ hB hp' ht
  let U := down (show 0+m ≤ m+1 by omega) V
  have hs := sized_principal (P.admissible hK) hb S h₀ hε U V
    (fun _ => rfl) hp' (F := profile P l) (fun t => (hx t).2)
  obtain ⟨g,hg',hh⟩ := charged_principal (P.admissible hK) hb
    (ω := S.lam) (fun t => (S.pos t).le) h₀ hε U V (fun _ => rfl) hp' (fun t => (hx t).1)
  exact ⟨hs.mono (fun _ => le_rfl) ht₂,g,hg',hh.trans ht₁⟩

theorem small_part (hL : 4 * P.L^7 * P.r₀ ≤ 1)
    (h : ∀ t : P.Time, ∀ k, Charge P m t k (highSize P l t) 1)
    {S : P.Stretch} {u : P.Paths G K (domain ε) m} (hu : Strong P S C (highSize P l) u) :
    Sized P (profile P l) C u ∧ ∃ g, Charged P S.lam u g ∧ ∑' i, g i ≤ C := by
  refine ⟨(strong_sized hu).mono (fun t => ?_) le_rfl,strong_charged hu h⟩
  exact (high_le hL l t).trans (add_le_add le_rfl
    ((half_le_self (P.r_pos t).le).trans (P.r_mono (le_max_left _ _))))

theorem prepare (I : LateGraph.Range) (hd : 0 < d) (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c₁) (hB : 0 ≤ B) (C D M E : ℝ) (b c m p : ℕ) (h₀ : 0 < ε) (hε : ε ≤ 1/10) :
    ∀ᶠ l : ℝ in atTop, ∀ W : Motion (nextScale l) E, W.f ∈ Icc I.lo I.hi → d ≤ W.c₀ →
      let P := W.clock α b c
      let S := W.stretch α b c
      let Δ := radius α 30 l
      let A := backgroundSize I m B M C D
      ∀ {G : Grid} {K : ℝ} (hK : 0 ≤ K), CutBound G Δ 0 (m+1) K P.base B c₁ →
      ∀ (V : C(P.Time,Jet (domain ε) (m+1))) (u : Jet (domain ε) (m+1)),
      InTime P p u V → ‖u‖ ≤ M →
      ∀ f y : P.Paths G K (domain ε) m, Strong P S C (highSize P l) f →
      Strong P S D (highSize P l) y →
      let x := leading P G hK Δ h₀ hε V + y
      Sized P (profile P l) A f ∧ Sized P (profile P l) A x ∧
      ∃ g, Charged P S.lam (f+x) g ∧ ∑' i, g i ≤ A := by
  filter_upwards [bounds I hd α E b c m,principal I hd ha hu hc hB M E b c m p h₀ hε]
    with l he hw W hW hd' P S Δ A G K hK hb V u hv hu' f y hf hy x
  obtain ⟨hL,hr,hp,hi,hj⟩ := he W hW hd'
  have h := high_charge hL hr hp hi hj
  obtain ⟨hf',a,ha',h₁⟩ := small_part hL h hf
  obtain ⟨hy',d',hd'',h₂⟩ := small_part hL h hy
  obtain ⟨hu'',e,he',h₃⟩ := hw W hW hd' hK hb V u hv hu'
  have hx := hu''.add hy'
  have hlam (t) := (S.pos t).le
  refine ⟨hf'.mono (fun _ => le_rfl) (le_add_of_nonneg_right hx.nonneg),
    hx.mono (fun _ => le_rfl) (le_add_of_nonneg_left hf'.nonneg),_,
    Charged.add hlam ha' (Charged.add hlam he' hd''),?_⟩
  rw [ha'.1.tsum_add (he'.1.add hd''.1),he'.1.tsum_add hd''.1]
  exact add_le_add h₁ (add_le_add h₃ h₂)

theorem plain_room (I : LateGraph.Range) (hd : 0 < d) (α E : ℝ) (b c m : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l : ℝ in atTop, ∀ W : Motion (nextScale l) E, W.f ∈ Icc I.lo I.hi → d ≤ W.c₀ →
      let P := W.clock α b c
      let S := W.stretch α b c
      ∀ t : P.Time, max 1 (S.lam t) ^ m * profile P l t ≤ δ := by
  have h := (I.bound_scale (E := E) α b c).pow m
  filter_upwards [decay_square h (half_pos hδ),fade hd (I.bound_const zero_le_one) α b c,
    tendsto_next.eventually_ge_atTop (terminal I ^ m / (δ/2))]
    with l he hf hl W hW hd' P S t
  have hs := pow_le_pow_left₀ (zero_le_one.trans (le_max_left 1 (S.lam t)))
    (stretch_full W α b c t) m
  have h₁ := (mul_le_mul_of_nonneg_right hs (sq_nonneg (epsilon l))).trans (he W hW)
  rw [profile,mul_add]
  have h₂ : max 1 (S.lam t)^m * P.allowance t ≤ δ/2 := by
    rcases P.cover t with ht|ht
    · rw [P.allowance_early ht.2]
      have hr : P.re ≤ epsilon l ^ 2 := by simpa using (hf W hW hd').1
      exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans h₁
    · have hu := pow_le_pow_left₀ (zero_le_one.trans (le_max_left 1 (S.lam t)))
        (stretch_late W hW α b c t ht) m
      have hp := zero_le_one.trans (terminal_one I)
      refine (mul_le_mul hu (allowance_cap P t) (P.allowance_pos _).le
        (pow_nonneg hp m)).trans ?_
      change terminal I ^ m * (1 / nextScale l ^ 78) ≤ _
      rw [mul_one_div,div_le_iff₀ (pow_pos W.positive _)]
      exact ((div_le_iff₀' (half_pos hδ)).mp hl).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ W.large (by decide : 78 ≠ 0)) (half_pos hδ).le)
  linarith only [h₁,h₂]

theorem prepared_plain (I : LateGraph.Range) (hd : 0 < d) (α E : ℝ) (b c m : ℕ) (hC : 0 ≤ C) :
    ∀ᶠ l : ℝ in atTop, ∀ W : Motion (nextScale l) E, W.f ∈ Icc I.lo I.hi → d ≤ W.c₀ →
      let P := W.clock α b c
      ∀ {G : Grid} {K : ℝ} {F : Set ℝ} [CompactSpace F] (u : P.Paths G K F m),
        Sized P (profile P l) C u → PlainSmall (W.stretch α b c) u (1/128) := by
  have hδ : 0 < (1/128:ℝ)/(C+1) := by positivity
  filter_upwards [plain_room I hd α E b c m hδ] with l h W hW hd' P G K F hF u hu
  have hs := hu.plain (S := W.stretch α b c) (profile_nonneg P l) hδ.le (h W hW hd')
  refine hs.mono ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_)
  exact div_mul_cancel₀ _ (by positivity)

end GsqgSingular.LateLipschitz
