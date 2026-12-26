/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCarrier
public import GsqgSingular.PacketBudgetGeometry

@[expose] public section

/-!
# The actual scales in the finite packet iteration

A fixed power of Q is allowed in the commutator and in the conversion
of norms. The logarithmic loss in a localized update has a different
place in the argument and is estimated before summing the iteration.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes

def updateCost (C G l : ℝ) : ℝ :=
  G * (1 + log ((rounds (mass C l) : ℝ) + 2))

def fraction (α C G A l : ℝ) : ℝ :=
  q l ^ A * (radius α 20 l / radius α 30 l + radius α 20 l ^ (-(α-1))) +
  updateCost C G l / nextScale l

theorem updateCost_nonneg {G : ℝ} (hG : 0 ≤ G) (C l : ℝ) :
    0 ≤ updateCost C G l :=
  mul_nonneg hG (add_nonneg zero_le_one (Real.log_nonneg
    (by linarith [Nat.cast_nonneg (α := ℝ) (rounds (mass C l))])))

theorem updateCost_small {C G η : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, updateCost C G l ≤ η * nextScale l := by
  have h := log_losses (G*(1+log 100005)) (G*C) 0
    (by norm_num : (0:ℝ) < 5/4) (by norm_num : (0:ℝ) < 5/4) hη
  filter_upwards [h] with l hl
  have hN := rounds_le (mass_ge hC l)
  have hp : (0:ℝ) < (rounds (mass C l) : ℝ)+2 := by positivity
  have hn := Real.log_le_log hp
    (show (rounds (mass C l) : ℝ)+2 ≤ 100005 * mass C l by linarith)
  rw [Real.log_mul (by norm_num) (mass_pos C l).ne', mass, Real.log_rpow (q_pos l)] at hn
  unfold updateCost nextScale mass
  linarith only [hl, mul_le_mul_of_nonneg_left hn hG]

theorem fixed_loss {C η : ℝ} (hC : 0 < C) (hη : 0 < η) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ A ≤ exp (η * mass C l) := by
  have h := ((isLittleO_log_rpow_atTop hC).const_mul_left A).def hη
  filter_upwards [tendsto_q.eventually h] with l hl
  change ‖A * log (q l)‖ ≤ η * ‖q l ^ C‖ at hl
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (q_pos _) _).le] at hl
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (q_pos _) _) (exp_pos _),
    Real.log_rpow (q_pos _), Real.log_exp]
  exact (Real.le_norm_self _).trans hl

/-- The same lemma covers 60000 → 50000 → 2000 → 2 with any fixed
polynomial losses, including a bounded number of spatial derivatives. -/
theorem residual_conversion {C x y : ℝ} (hC : 0 < C) (hxy : y < x) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ A * exp (-x * mass C l) ≤ exp (-y * mass C l) := by
  filter_upwards [fixed_loss hC (sub_pos.mpr hxy) A] with l hl
  refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

theorem ball_room {G B L : ℝ} (hL : 1 ≤ L) (hB : 1000 ≤ B) (hG : G ≤ 1/4 * L) :
    2*G*L^(-2*B) ≤ L^(-B) := by
  have hp := zero_lt_one.trans_le hL
  refine (mul_le_mul_of_nonneg_right (show 2*G ≤ L by linarith)
    (Real.rpow_pos_of_pos hp _).le).trans ?_
  rw [mul_comm, ← Real.rpow_add_one hp.ne']
  exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)

theorem moving_budget {α B C ρ G : ℝ} {p : ℕ}
    (ha : 1 < α) (hu : α < 2) (hB : 1000 ≤ B) (hp : degree B ≤ p)
    (hC : 0 < C) (hρ : 0 < ρ) (hG : 0 ≤ G) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      1 ≤ nextScale l ∧ 122000 ≤ ρ * mass C l ∧
      q l ^ A ≤ exp (500 * mass C l) ∧
      q l ^ (-1/6:ℝ) + G * nextScale l ^ defect p ≤ nextScale l ^ (-2*B) ∧
      2 * updateCost C G l * nextScale l ^ (-2*B) ≤ nextScale l ^ (-B) ∧
      fraction α C G A l ≤ 1/2 := by
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/4)
  have hx : (0:ℝ) < 1/4 := by norm_num
  filter_upwards [hL.eventually_ge_atTop 1, (tendsto_mass hC).eventually_ge_atTop (122000/ρ),
    fixed_loss hC (by norm_num : (0:ℝ)<500) A, moving_source G hB hp,
    updateCost_small hC.le hG hx, commutator_cost ha hu hx A] with l hl hρ' hcost hf hz hd
  refine ⟨hl, (div_le_iff₀' hρ).mp hρ', hcost, hf, ball_room hl hB hz, ?_⟩
  have h := (div_le_iff₀ (zero_lt_one.trans_le hl)).mpr hz
  unfold fraction
  linarith only [hd,h]

/-- The simultaneous estimate for every sufficiently large parent scale.
The threshold precedes all quantifiers over input paths, residuals, and
the actual value of the frozen radius ρ' in its permitted range. -/
theorem moving_transition {E : Type*} [NormedAddCommGroup E]
    {α B C ρ G : ℝ} {p : ℕ}
    (ha : 1 < α) (hu : α < 2) (hB : 1000 ≤ B) (hp : degree B ≤ p)
    (hC : 0 < C) (hρ : 0 < ρ) (hG : 0 ≤ G) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      let N := rounds (mass C l)
      let L := nextScale l
      let S := q l ^ A
      ∀ (ρ' : ℝ), ρ ≤ ρ' → ∀ (f z : ℕ → ℝ) (R F D : ℕ → E),
        z 0 ≤ 0 → (∀ i ≤ N, 0 ≤ f i) →
        f 0 ≤ q l ^ (-1/6:ℝ) + G * L ^ defect p →
        (∀ i < N, z i ≤ L^(-B) → z (i+1) ≤ z i + updateCost C G l * f i) →
        (∀ i < N, z i ≤ L^(-B) → z (i+1) ≤ L^(-B) → f (i+1) ≤ fraction α C G A l * f i) →
        R 0 = F 0 →
        (∀ i < N, R (i+1) - R i = F (i+1) - F i + D i) →
        ‖F N‖ ≤ S * f N →
        (∀ i < N, ‖D i‖ ≤ S * exp (-ρ' * cap C l / 2) * f i) →
        (∀ i ≤ N, z i ≤ L^(-B) ∧ f i ≤ (1/2:ℝ)^i * L^(-2*B)) ∧
        (∑ i ∈ Finset.range N, f i) ≤ 2 * L^(-2*B) ∧
        ‖R N‖ ≤ exp (-60000 * mass C l) := by
  filter_upwards [moving_budget ha hu hB hp hC hρ hG A] with l hl
  dsimp only
  intro ρ' hρ' f z R F D hz hf h₀ hinc hdec hR hstep hF hD
  obtain ⟨hL,hK,hS,hinit,hball,hfr⟩ := hl
  have hK' := hK.trans (mul_le_mul_of_nonneg_right hρ' (mass_pos C l).le)
  have hsmall := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith : -2*B ≤ 0)
  have he := physical_residual hR hstep hF hD
  have hd (i) (hi : i < rounds (mass C l)) (h : z i ≤ nextScale l ^ (-B))
      (h' : z (i+1) ≤ nextScale l ^ (-B)) : f (i+1) ≤ f i / 2 := by
    refine (hdec i hi h h').trans ?_
    linarith only [mul_le_mul_of_nonneg_right hfr (hf i hi.le)]
  obtain ⟨hs,hend⟩ := compact_transition (mass_ge hC.le l) hK'
    (Real.rpow_pos_of_pos (q_pos l) A).le hS (updateCost_nonneg hG C l)
    hball hsmall hz hf (h₀.trans hinit) hinc hd he
  obtain ⟨_,_,ht,_⟩ := hs _ le_rfl
  exact ⟨fun i hi => ⟨(hs i hi).1, (hs i hi).2.1⟩, by linarith only [ht,hf _ le_rfl], hend⟩

end GsqgSingular.PacketBudget
