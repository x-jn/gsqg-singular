/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueCentral
public import GsqgSingular.PacketBudgetGeometry
public import GsqgSingular.OldFieldBudget

@[expose] public section

/-!
# A common central budget for the whole ladder
-/

noncomputable section
open Set Real Filter
namespace GsqgSingular.BareGlue
open Scales
open StripTimes (width width_pos)
open EarlyKernel (cost cost_pos)

variable {α b D d q : ℝ} {m : ℕ}

def middle (D q : ℝ) : ℝ := D*q^900

def centralCost (α : ℝ) : ℝ := (5 + 16*cost α)*exp 9+1

/-- Only scalar inequalities appear in this budget. -/
def size (α D d q : ℝ) (m : ℕ) : Prop :=
  1 ≤ D ∧ 0 < d ∧ 2^40 ≤ q ∧ cost α ≤ q ∧ 8 ≤ q^m ∧ q ≤ exp (q^m) ∧
  11*D*(8*(q^2*q^8)) ≤ middle D q ∧
  69*(layers (q^m):ℝ)*d ≤ D ∧ 66*rampCost*layers (q^m)*(q*q^510) ≤ D ∧
  (2*middle D q*q^500)^2 ≤ exp (q^m) ∧ 2^40*(windowCost*q^500) ≤ exp (q^m) ∧
  gain (price (q*q^4) α q) ≤ q^m

theorem price_room (hq : 1 ≤ q) (hc : centralCost α ≤ q)
    (hm : 7 ≤ m) : gain (price (q*q^4) α q) ≤ q^m := by
  have h₁ : 3 ≤ 3*q^6 :=
    le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hq)
  have h₂ : 2*(q*q^4) ≤ 2*q^6 := by
    rw [← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) (by norm_num)
  have h₃ : price (q*q^4) α q ≤ (5 + 16*cost α)*q^6 := by
    unfold price
    linarith only [h₁,h₂]
  calc
    _ ≤ centralCost α * q^6 := by
      unfold gain centralCost
      linarith only [mul_le_mul_of_nonneg_right h₃ (exp_pos 9).le,
        show 1 ≤ q^6 from one_le_pow₀ hq]
    _ ≤ q*q^6 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = q^7 := (pow_succ' _ _).symm
    _ ≤ q^m := pow_le_pow_right₀ hq hm

theorem middle_room (hD : 0 ≤ D) (hq : 88 ≤ q) :
    11*D*(8*(q^2*q^8)) ≤ middle D q := by
  have h : 1 ≤ q := by linarith
  rw [← pow_add,show 11*D*(8*q^(2+8)) = D*(88*q^10) by ring]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ q^10)).trans
      ((pow_succ' q 10).symm.le.trans (pow_le_pow_right₀ h (by decide : 11 ≤ 900)))) hD

theorem large_window (hu : α < 2) (hb : 1 ≤ b) (i : ℕ) :
    width α (L b i) ≤ exp (Q b (i+1)) := by
  have hp := (L_pos b i)
  have h₀ := hb.trans (log_L_ge_base (zero_lt_one.trans_le hb) i)
  have h₁ : 1 ≤ L b i := by
    rw [← Real.log_le_log_iff zero_lt_one hp,Real.log_one]
    exact zero_le_one.trans h₀
  have h₂ : L b i ≤ Q b (i+1) := by
    rw [← Real.log_le_log_iff hp (Q_pos _ _),log_Q,log_L_succ]
    nlinarith only [h₀]
  exact exp_le_exp.mpr ((mul_le_of_le_one_left (sqrt_nonneg _) (by linarith : α/100 ≤ 1)).trans
    ((Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith only [h₁]⟩).trans h₂))

theorem volume_room (hD : 0 < D) (hD' : D ≤ exp q) (hq : 2804 ≤ q)
    (hm : 2 ≤ m) : (2*middle D q*q^500)^2 ≤ exp (q^m) := by
  have h : 1 ≤ q := by linarith
  have h₁ : q ≤ exp q := by linarith [add_one_le_exp q]
  have h₂ : 2 ≤ exp q := by linarith
  have h₃ : 2804*q ≤ q^m :=
    (mul_le_mul_of_nonneg_right hq (zero_le_one.trans h)).trans
      ((sq q).symm.le.trans (pow_le_pow_right₀ h hm))
  calc
    _ ≤ (exp q*(exp q * (exp q)^900)*(exp q)^500)^2 := by
      unfold middle
      gcongr
    _ = exp (2804*q) := by
      rw [← exp_mul_natCast,← exp_mul_natCast,← exp_add,← exp_add,← exp_add,
        ← exp_mul_natCast]
      congr 1
      push_cast
      ring
    _ ≤ exp (q^m) := exp_le_exp.mpr h₃

theorem jet_room (hq : 501 ≤ q) (hw : 2^40*windowCost ≤ q)
    (hm : 2 ≤ m) : 2^40*(windowCost*q^500) ≤ exp (q^m) := by
  have h : 1 ≤ q := by linarith
  have h₁ : q ≤ exp q := by linarith [add_one_le_exp q]
  have h₂ : q*501 ≤ q^m := (mul_le_mul_of_nonneg_left hq (zero_le_one.trans h)).trans
    ((sq q).symm.le.trans (pow_le_pow_right₀ h hm))
  calc
    _ = (2^40*windowCost)*q^500 := (mul_assoc _ _ _).symm
    _ ≤ q*q^500 := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = q^501 := (pow_succ' _ _).symm
    _ ≤ (exp q)^501 := pow_le_pow_left₀ (by positivity) h₁ _
    _ = exp (q*501) := by rw [← exp_mul_natCast]; norm_num
    _ ≤ exp (q^m) := exp_le_exp.mpr h₂

theorem spatial_room (hq : 10001 ≤ q) (hr : 66*rampCost ≤ q)
    (hd : 1 ≤ d) (h : q^(m+514)*d ≤ D) :
    69*(layers (q^m):ℝ)*d ≤ D ∧ 66*rampCost*layers (q^m)*(q*q^510) ≤ D := by
  have hp : 1 ≤ q := by linarith
  have ht := zero_lt_one.trans_le hp
  have hn : (layers (q^m):ℝ) ≤ q^(m+1) := by
    rw [pow_succ']
    refine (layers_upper (by positivity)).trans ?_
    exact (show 10000*q^m+1 ≤ 10001*q^m by
      linarith only [show 1 ≤ q^m from one_le_pow₀ hp]).trans
        (mul_le_mul_of_nonneg_right hq (by positivity))

  have h₁ : q*(layers (q^m):ℝ) ≤ q^(m+2) := by
    rw [show m+2 = m+1+1 from rfl,pow_succ' q (m+1)]
    exact mul_le_mul_of_nonneg_left hn ht.le
  constructor
  · refine le_trans (b := q^(m+514)*d) ?_ h
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hd)
    exact (mul_le_mul_of_nonneg_right (by linarith : 69 ≤ q) (by positivity)).trans
      (h₁.trans (pow_le_pow_right₀ hp (by omega)))
  · refine le_trans (b := q^(m+514)) ?_
      ((le_mul_of_one_le_right (by positivity) hd).trans h)
    have h₂ := (mul_le_mul_of_nonneg_right hr
      (by positivity : 0 ≤ (layers (q^m):ℝ))).trans h₁
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ q*q^510)).trans ?_
    rw [← pow_succ',← pow_add]
    exact pow_le_pow_right₀ hp (by omega)

theorem space_gap (ha : 1 < α) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ i, Q b (i+1)^(m+514) *
      PacketBudget.radius α 20 (L b i) ≤ width α (L b i) := by
  have h := PacketBudget.gap (zero_lt_one.trans ha)
    (by linarith : 1-(α-1)/20 < 1) (by norm_num : (0:ℝ) < 1) ((m+514:ℕ):ℝ)
  filter_upwards [eventually_all_L h] with b hb
  intro i
  simpa only [PacketBudget.radius,PacketBudget.q_scales,Real.rpow_natCast,one_mul,Real.rpow_one] using hb i

theorem eventually_size (ha : 1 < α) (hu : α < 2) (hm : 8 ≤ m) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ, size α (width α (L b i))
      (PacketBudget.radius α 20 (L b i)) (Q b (i+1)) m := by
  filter_upwards [eventually_ge_atTop 1,space_gap ha m,OldField.eventually_Q (2^40),
    OldField.eventually_Q (centralCost α),OldField.eventually_Q (cost α),
    OldField.eventually_Q (66*rampCost),OldField.eventually_Q (2^40*windowCost)]
    with b hb hg hq hc hk hr hw
  intro i
  have hp := zero_lt_one.trans ha
  have ht : 1 ≤ width α (L b i) := one_le_exp (by positivity)
  have hd : 1 ≤ PacketBudget.radius α 20 (L b i) :=
    Real.one_le_rpow ht (by linarith)
  have hq' : 10001 ≤ Q b (i+1) := (by norm_num : (10001:ℝ) ≤ 2^40).trans (hq _)
  have h₁ : Q b (i+1) ≤ Q b (i+1)^m := le_self_pow₀ (one_le_Q _ _) (by omega)
  have h₂ := spatial_room hq' (hr _) hd (hg i)
  exact ⟨ht,zero_lt_one.trans_le hd,hq _,hk _,by linarith only [hq',h₁],
    h₁.trans (by linarith only [add_one_le_exp (Q b (i+1)^m)]),
    middle_room (zero_le_one.trans ht) (by linarith only [hq']),h₂.1,h₂.2,
    volume_room (width_pos _ _) (large_window hu hb i) (by linarith only [hq']) (by omega),
    jet_room (by linarith only [hq']) (hw _) (by omega),
    price_room (one_le_Q _ _) (hc _) (by omega)⟩

end GsqgSingular.BareGlue

