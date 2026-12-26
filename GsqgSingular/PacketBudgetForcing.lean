/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCutoff
public import GsqgSingular.PacketBudgetSource

@[expose] public section

/-!
# The moving young field and the first periodic prefactor

For the moving packet the supremum over all input times is taken
separately for every mode before summing. The coefficient hypotheses
start after estimating the transform on the separated vertical bands.
For the first packet one pays the full polynomial loss from the
rounded wave count.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes FirstScale

def forcingRate (lo c : ℝ) := min (lo/16) (c/2 * √lo)

theorem forcingRate_pos {lo c : ℝ} (hlo : 0 < lo) (hc : 0 < c) :
    0 < forcingRate lo c := by
  unfold forcingRate
  positivity

def forcingPair (c d lam x : ℝ) :=
  exp (-|lam*x|/8) + exp (-c*√(d*|lam*x|))

theorem forcing_mode {lo c d x lam K ρ : ℝ}
    (hlo : 0 < lo) (hc : 0 < c) (hd : 1 ≤ d) (hx : 0 ≤ x) (hl : lo ≤ lam)
    (h₁ : ρ * min |x| K ≤ |lam*x|/16)
    (h₂ : ρ * min |x| K ≤ c/2 * √(d*|lam*x|)) (b : ℕ) :
    multiplier b K ρ x * forcingPair c d lam x ≤
      (exp (lo/16)+1) * ((1+x)^b * exp (-forcingRate lo c * √x)) := by
  have h₃ : lo*x ≤ |lam*x| := (mul_le_mul_of_nonneg_right hl hx).trans (le_abs_self _)
  have h₄ : √lo*√x ≤ √(d*|lam*x|) := by
    rw [← Real.sqrt_mul hlo.le]
    exact Real.sqrt_le_sqrt (h₃.trans (le_mul_of_one_le_left (abs_nonneg _) hd))
  have h₅ : √x ≤ 1+x := by
    nlinarith only [sq_nonneg (1-√x), Real.sq_sqrt hx, hx]
  have h₆ : exp (ρ*min |x| K) * exp (-|lam*x|/8) ≤
      exp (lo/16) * exp (-forcingRate lo c * √x) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₅ hlo.le,
      mul_le_mul_of_nonneg_right (show forcingRate lo c ≤ lo/16 from min_le_left _ _)
        (Real.sqrt_nonneg x)]
  have h₇ : exp (ρ*min |x| K) * exp (-c*√(d*|lam*x|)) ≤
      exp (-forcingRate lo c * √x) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [h₂,mul_le_mul_of_nonneg_left h₄ hc.le,
      mul_le_mul_of_nonneg_right (show forcingRate lo c ≤ c/2*√lo from min_le_right _ _)
        (Real.sqrt_nonneg x)]
  rw [multiplier,forcingPair,abs_of_nonneg hx,mul_assoc,mul_left_comm (exp (lo/16)+1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_of_nonneg hx] at h₆ h₇
  linarith only [h₆,h₇]

/-- One ray, including frequency zero. T may encode time, a spatial
point in the complex strip, and a choice of admissible input. -/
theorem forcing_series {T : Type*} [Nonempty T] {f : ℕ → T → ℝ}
    {h S lo c d K ρ : ℝ} {lam : T → ℝ}
    (hh : 0 < h) (hu : h ≤ 1) (hS : 0 ≤ S) (hlo : 0 < lo) (hc : 0 < c)
    (hd : 1 ≤ d) (b : ℕ) (hl : ∀ t, lo ≤ lam t)
    (hcap : ∀ t x, ρ * min |x| K ≤ |lam t*x|/16 ∧
      ρ * min |x| K ≤ c/2 * √(d*|lam t*x|))
    (hp : ∀ n t, 0 ≤ f n t)
    (hf : ∀ n t, f n t ≤ S*h *
      (multiplier b K ρ (n*h) * forcingPair c d (lam t) (n*h))) :
    Summable (fun n => ⨆ t, f n t) ∧ (∀ n, BddAbove (Set.range (f n))) ∧
    (∑' n, ⨆ t, f n t) ≤ S * ((exp (lo/16)+1) * (momentCost b (forcingRate lo c)*2)) := by
  have hr := forcingRate_pos hlo hc
  obtain ⟨hs,hv⟩ := gevrey_sum hh hu hr b
  let C := S * (exp (lo/16)+1)
  have hC : 0 ≤ C := by unfold C; positivity
  let u (n : ℕ) := h * ((1+n*h)^b * exp (-forcingRate lo c * √(n*h)))
  have hm (n : ℕ) (t : T) : f n t ≤ C * u n := by
    have hx := hcap t (n*h)
    refine (hf n t).trans ((mul_le_mul_of_nonneg_left
      (forcing_mode hlo hc hd (by positivity) (hl t) hx.1 hx.2 b) (by positivity)).trans_eq ?_)
    unfold C u
    ring
  have hb (n : ℕ) : BddAbove (Set.range (f n)) := ⟨C * u n, by
    rintro _ ⟨t,rfl⟩
    exact hm n t⟩
  have hn (n : ℕ) : 0 ≤ ⨆ t, f n t := by
    obtain ⟨t⟩ := ‹Nonempty T›
    exact (hp n t).trans (le_ciSup (hb n) t)
  have hu' (n : ℕ) : (⨆ t, f n t) ≤ C * u n := ciSup_le (hm n)
  have hsum := hs.mul_left C
  have hw := Summable.of_nonneg_of_le hn hu' hsum
  refine ⟨hw,hb,(hw.tsum_le_tsum hu' hsum).trans ?_⟩
  rw [tsum_mul_left,← mul_assoc S]
  exact mul_le_mul_of_nonneg_left hv hC

theorem forcing_absorb {c : ℝ} (hc : 0 < c) (A C : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ A * exp (-c*nextScale l) * C ≤ forcing c l := by
  filter_upwards [linear_decay (half_pos hc) (A+1),tendsto_q.eventually_ge_atTop C,
    tendsto_next.eventually_gt_atTop 0] with l h hC hp
  have hq := q_pos l
  have he : epsilon l ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_pos_of_pos hp _).le)
  have hv := h.trans (pow_le_one₀ (epsilon_pos l).le he)
  rw [Real.rpow_add_one hq.ne'] at hv
  have hn : q l ^ A * C * exp (-(c/2)*nextScale l) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC
      (Real.rpow_pos_of_pos hq A).le) (exp_pos _).le).trans hv
  refine le_trans ?_ (mul_le_of_le_one_left (exp_pos _).le hn)
  rw [forcing,mul_assoc _ (exp _) (exp _),← Real.exp_add]
  rw [show -(c/2)*nextScale l + -(c/2)*nextScale l = -c*nextScale l by ring]
  exact le_of_eq (by ring)

theorem first_prefactor {α c G : ℝ} (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hG : 0 < G) :
    ∀ᶠ L : ℝ in atTop, G * (waveCount α L : ℝ)^(2+α) * exp (-c*L) ≤ exp (-(c/2)*L) := by
  filter_upwards [eventually_ge_atTop 2,
    power_exp_small G (countExponent α*(2+α)) 0 (half_pos hc) zero_lt_one]
    with L hL he
  have hp : 0 < L := by linarith
  rw [Real.rpow_mul hp.le,Real.rpow_zero,one_mul] at he
  have hn := Real.rpow_le_rpow (Nat.cast_nonneg _)
    (waveCount_bounds (zero_lt_one.trans ha) hu hL).2.2 (by linarith : 0 ≤ 2+α)
  have h := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hn (exp_pos _).le) hG.le).trans he
  calc
    _ = G * ((waveCount α L:ℝ)^(2+α) * exp (-(c/2)*L)) * exp (-(c/2)*L) := by
      rw [mul_assoc G ((waveCount α L:ℝ)^(2+α) * exp (-(c/2)*L)),mul_assoc _ (exp _) (exp _),← Real.exp_add,
        show -(c/2)*L + -(c/2)*L = -c*L by ring]; ring
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le h
end GsqgSingular.PacketBudget
