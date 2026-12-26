/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungLower
public import GsqgSingular.PreparedYoungPlain
public import GsqgSingular.LateGraphUniform

@[expose] public section

/-!
# Initial row estimates for the true clocks

One threshold is chosen before the crossing time, final frequency,
clock paths, and data. The terminal estimate on the scale is only
needed on the last interval. The old interval can lose a fixed power
of the full scale.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
open Set Real Filter
open scoped ENNReal
namespace GsqgSingular.PreparedYoung.Packet
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving Motion CutBound)
open Carrier Carrier.Lift
open Carrier.Principal (down InTime)
open PacketBudget (coefficientData radius radius_pos)
open StripTimes (nextScale q q_ge_one epsilon)

variable {α d l E ε K Q M B c : ℝ} {m p i : ℕ} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {Z : Coeff} {D : coefficientData} {G : Grid}

def Favorable (α d E l : ℝ) (i : ℕ) :=
  1 ≤ radius α 30 l ∧ q l ^ (⌈E⌉₊:ℝ) / radius α 30 l ≤ epsilon l ^ 3 ∧
  q l ^ (⌈E⌉₊:ℝ) * exp (-d * nextScale l) ≤ epsilon l ^ 3 ∧
  q l ^ i ≤ exp (d * nextScale l) ∧ epsilon l ≤ 1

theorem favorable (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (E : ℝ) (i : ℕ) :
    ∀ᶠ l : ℝ in atTop, Favorable α d E l i :=
  price_small ha hu hd (⌈E⌉₊:ℝ) i

def restCharge (I : LateGraph.Range) (α Q M B : ℝ) (p : ℕ) (D : coefficientData) (m : ℕ) :=
  max 0 (((m+1:ℝ)*((I.hi+1)+3))*remPrice α (I.hi+1) Q M B p D (m+1))

def seedCharge (I : LateGraph.Range) (α Q M B : ℝ) (p : ℕ) (D : coefficientData) (m : ℕ) :=
  fullPrice α (I.hi+1) Q M B p D (m+1)

section
variable (I : LateGraph.Range) (W : Motion (nextScale l) E) (b n : ℕ)
    (hw : W.f ∈ Icc I.lo I.hi) (hd : d ≤ W.c₀) (h : Favorable α d E l i)

theorem clock_small (W : Motion (nextScale l) E) (α : ℝ) (b n : ℕ) :
    (W.clock α b n).r₀ ≤ (W.clock α b n).L^(-78:ℝ) := by
  change 1 / nextScale l ^ 78 ≤ nextScale l ^ (-78:ℝ)
  rw [Real.rpow_neg W.positive.le,Real.rpow_ofNat,one_div]

theorem clock_upper (W : Motion (nextScale l) E) (α : ℝ) (b n : ℕ)
    (t : (W.clock α b n).Time) :
    max 1 ((W.stretch α b n).lam t) ≤ q l ^ (⌈E⌉₊:ℝ) := by
  rw [Real.rpow_natCast]
  exact max_le (one_le_pow₀ (q_ge_one l))
    ((le_add_of_nonneg_right (W.law.pos t t.property).2.le).trans (W.upper t))

include hw in
theorem clock_terminal (α : ℝ) (t : (W.clock α b n).Time)
    (ht : (t:ℝ) ∈ (W.clock α b n).J) :
    (W.stretch α b n).lam t ≤ I.hi + 1 := by
  have he := W.law.terminal t
    ⟨le_trans (by linarith only [W.time_pos] :
      -2 * FirstScale.duration W.c₀ W.f (nextScale l) ≤
        -FirstScale.duration W.c₀ W.f (nextScale l)) ht.1,ht.2⟩
  have hb := (W.law.pos t t.property).2
  have hq : Hyperplane.scaleQ (nextScale l) ^ (-(1/2):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (q_ge_one l) (by norm_num)
  change W.lam t ≤ I.hi + 1
  linarith only [le_abs_self (W.lam t - W.f),he,hq,hb,hw.2]

include hd h in
theorem clock_gain :
    (W.clock α b n).Q ^ i ≤ exp ((W.clock α b n).h * (W.clock α b n).S) ∧
    q l ^ (⌈E⌉₊:ℝ) * exp (-((W.clock α b n).h * (W.clock α b n).S)) ≤
      epsilon l ^ 3 := by
  rw [W.growth_duration]
  have he := mul_le_mul_of_nonneg_right hd W.positive.le
  refine ⟨h.2.2.2.1.trans (exp_le_exp.mpr he),le_trans ?_ h.2.2.1⟩
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos (StripTimes.q_pos l) _).le
  rw [neg_mul]
  exact exp_le_exp.mpr (neg_le_neg he)

variable (s : Solution α ε W.f (nextScale l^(-40:ℝ)) φ f p Z)
    (H : Region α ε W.f φ) (hK : 0 ≤ K)
    (U : C((W.clock α b n).Time,Jet (domain ε) (m+1)))
    (res : Resolves α ε W.f (nextScale l^(-40:ℝ)) φ)
    (hn : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z)
    (hc : Entries p ε (nextScale l^(-40:ℝ)) Z D)
    (hq : GraphKernel.ProfileJet ε ((m+1)+(m+1)+1)
      (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)
    {u : Jet (domain ε) (m+1)} (ht : InTime (W.clock α b n) i u U)
    (hu : ‖u‖ ≤ M)
    (hb : CutBound G (radius α 30 l) 0 (m+1) K (W.clock α b n).base B c)

include hw hd h res hn hc hq ht hu hb

theorem fixed_strong :
    PreparedYoung.Strong (W.clock α b n) (W.stretch α b n)
      (restCharge I α Q M B p D m) (highSize (W.clock α b n) l)
      (vRest (W.clock α b n) G K m s H hK (radius α 30 l)
        (down (show 0+m ≤ m+1 by omega) U)) := by
  have hf : W.f ≤ I.hi+1 := by linarith only [hw.2]
  have hl : 1 ≤ I.hi+1 := by linarith only [I.pos,I.upper]
  obtain ⟨hp,he⟩ := clock_gain W b n hd h
  have hz := vRest_strong (W.clock α b n) G K m s H hK (radius α 30 l) U res
    hf hl hn hc (clock_small W α b n) hq ht (q_ge_one l) hu hb
    (W.stretch α b n) (radius_pos ..) hp h.2.1 he h.2.2.2.2
    (clock_upper W α b n) (clock_terminal I W b n hw α)
  rw [project_vRest (W.clock α b n) G K m s H hK (radius α 30 l) U hb] at hz
  exact hz.mono (le_max_right ..) (fun _ => le_rfl)

theorem fixed_moment :
    Moment (seedCharge I α Q M B p D m) (fun _ => (W.clock α b n).r₀)
      (vZero (W.clock α b n) G K (m+1) s H hK (radius α 30 l) U) := by
  have hf : W.f ≤ I.hi+1 := by linarith only [hw.2]
  have hl : 1 ≤ I.hi+1 := by linarith only [I.pos,I.upper]
  exact vZero_cost (W.clock α b n) G K (m+1) s H hK (radius α 30 l) U res
    hf hl hn hc (clock_small W α b n) hq ht (q_ge_one l) hu hb h.1
    (clock_gain W b n hd h).1

theorem fixed_plain :
    let P := W.clock α b n
    ‖units P G K (domain ε) m
      (vZero P G K m s H hK (radius α 30 l) (down (show 0+m ≤ m+1 by omega) U))‖ ≤
      seedCharge I α Q M B p D m * (1 / nextScale l ^ 78) := by
  intro P
  have hz := fixed_moment I W b n hw hd h s H hK U res hn hc hq ht hu hb
  rw [← project_vZero P G K m s H hK _ U hb]
  exact ordinary_project (W:=YoungStrip.Late.uniform P.W) hz hK
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => rfl)
    (YoungStrip.Late.normalize_coeff _) P.rpos.le (fun _ => le_rfl)

theorem fixed_room
    (hr : epsilon l ^ 3 + seedCharge I α Q M B p D m * (1 / nextScale l ^ 78) ≤ 1/64)
    (x : (W.clock α b n).Paths G K (domain ε) m)
    (hx : ‖units (W.clock α b n) G K (domain ε) m x‖ ≤ epsilon l ^ 3) :
    let P := W.clock α b n
    ‖units P G K (domain ε) m
      (x + vZero P G K m s H hK (radius α 30 l)
        (down (show 0+m ≤ m+1 by omega) U))‖ ≤ 1/64 := by
  intro P
  rw [map_add]
  exact (norm_add_le ..).trans ((add_le_add hx
    (fixed_plain I W b n hw hd h s H hK U res hn hc hq ht hu hb)).trans hr)

end
end GsqgSingular.PreparedYoung.Packet
