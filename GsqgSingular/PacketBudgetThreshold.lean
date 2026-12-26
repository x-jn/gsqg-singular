/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetTime
public import GsqgSingular.PacketBudgetEarly
public import GsqgSingular.WaveClockFirst
public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# One threshold for both packet constructions

The period of the first packet is the one produced by the integer
wave count. The truncation degree is shared. The initial scale is
chosen once for all descendants, with the differentiability order
in the early energy fixed first.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes FirstScale Set

/-- The cost of the omitted carrier terms is added to the source, not
to the Lipschitz constant. This predicate contains only scalar inequalities. -/
def FirstTest (α hi d G γ L : ℝ) : Prop :=
  let A := loss α 5
  let B := periodLoss α
  let p := degree (ballPower α 14)
  let r₀ := L^(-78:ℝ)
  1 ≤ L ∧ G * (L^40 * r₀) ≤ γ/8 ∧ G*L^(5-B) ≤ 1 ∧
  ∀ f : ℝ, 0 < f → f ≤ hi →
    let P := 2*π / (f / (waveCount α L : ℝ))
    let e := exp (-d * L / 2)
    0 < P ∧ 0 < r₀ ∧
    G * (r₀⁻¹)^2 * (P ^ (-(α-1)) * r₀ + e) + G * L^defect p ≤ L^(-B)/2 ∧
    G * L ^ (2*A-B) ≤ L ^ (-71:ℝ) ∧
    G * r₀⁻¹ * L ^ A * (P ^ (-(α-1)) + e) ≤ L ^ (-71:ℝ)

theorem first_test {α hi d G γ : ℝ} (ha : 1 < α) (hhi : 0 < hi)
    (hd : 0 < d) (hG : 0 < G) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, FirstTest α hi d G γ L := by
  have hB : 1000 ≤ periodLoss α := by rw [← ballPower_first]; exact ballPower_ge α 5
  have hA := loss_nonneg α 5
  have hbase := first_budget ha hhi hd hG
  have hq : (0:ℝ) < 1/4 := by norm_num
  filter_upwards [eventually_ge_atTop 1, first_time_budget hγ G, hbase,
    derivative_slack G hA (show periodLoss α = 10*(loss α 5+100)
      from (ballPower_first α).symm),
    power_small 1 (show -periodLoss α-1 < -periodLoss α by linarith) hq,
    first_source G hB (common_degree α) hd hq] with L hL ht hb hs he hp
  refine ⟨hL, ht, hs.2.2, ?_⟩
  intro f hf hu
  obtain ⟨hP,hr,hx,hy,hz⟩ := hb f hf hu
  refine ⟨hP,hr,?_,hy,hz⟩
  have hLp := zero_lt_one.trans_le hL
  have ht₀ : 0 ≤ G * (L^(78-3*periodLoss α-500) +
      L^(156:ℝ)*exp (-(d/2)*L)) := by positivity
  linarith only [hp,he,hx,ht₀]

/-- The first correction maps its closed ball into itself under
the linear norm bounds. -/
theorem maps_ball {R x y a k : ℝ} (hR : 0 ≤ R) (hx : x ≤ R) (ha : a ≤ R/2)
    (hk : 0 ≤ k) (hk' : k ≤ 1/2) (hy : y ≤ a + k*x) : y ≤ R := by
  linarith only [hy,ha,mul_le_mul_of_nonneg_left hx hk,mul_le_mul_of_nonneg_right hk' hR]

def cost (α c d G A l r : ℝ) : ℝ :=
  q l ^ A * (early α c d l / edge c l) +
  G * (late α A d l r / (start l*r)) +
  G * nextScale l ^ defect (degree (ballPower α 14))

theorem seed {α c d G : ℝ} (ha : 1 < α) (hu : α < 2) (hc : 0 < c)
    (hd : c < d/2) (hG : 0 < G) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ f : ℝ, 0 < f → ∀ s ∈ Icc (-duration c f (nextScale l)) 0,
      let r := start l * exp (growth f (nextScale l)*s)
      cost α c d G A l r ≤ q l ^ (-1/6:ℝ) +
        G * nextScale l ^ defect (degree (ballPower α 14)) := by
  filter_upwards [eventually_gt_atTop 0,source_bound ha hu hc hd hG A]
    with l hl h f hf s hs
  have hr := late_range hl hf hs
  exact add_le_add (h _ hr.1 hr.2) le_rfl

/-- Uniform in the fast frequency above the lower bound and over all
times of the late interval. No order above 14 is used in this norm. -/
def MovingTest (α lo c d C ρ G γ A P l : ℝ) : Prop :=
  let L := nextScale l
  let B := ballPower α 14
  let N := rounds (mass C l)
  1 ≤ L ∧ 122000 ≤ ρ * mass C l ∧
  q l ^ A ≤ exp (500 * mass C l) ∧
  2 * updateCost C G l * L ^ (-2*B) ≤ L ^ (-B) ∧
  fraction α C G A l ≤ 1/2 ∧
  q l ^ A * (radius α 20 l + q l ^ P) ≤ radius α 30 l / 8 ∧
  q l ^ A * radius α 25 l ≤ radius α 30 l / 8 ∧
  ((N:ℝ)+4) * radius α 30 l ≤ lo/2 * radius α 40 l ∧
  radius α 20 l + q l ^ P < radius α 25 l ∧
  q l ^ P * exp (-60000 * mass C l) ≤ exp (-50000 * mass C l) ∧
  ∀ f : ℝ, lo ≤ f →
    (G * (q l ^ (-1000:ℝ) + q l ^ (2:ℝ)*epsilon l^2 +
        ∫ s in (-duration c f L)..(0:ℝ), start l * exp (growth f L*s))
      ≤ L ^ (-37:ℝ) ∧ L ^ (-37:ℝ) ≤ γ/8) ∧
    ∀ s ∈ Icc (-duration c f L) 0,
      let r := start l * exp (growth f L*s)
      cost α c d G A l r ≤ L ^ (-2*B) ∧
      G * L ^ (-B) * (L ^ loss α 14 * r + q l ^ P * edge c l)^2 /
        (start l * r) ≤ L ^ (-70:ℝ) ∧
      G * ((L^(loss α 14-B) + L^(-76:ℝ) +
        q l ^ (-1/4:ℝ) + q l ^ P / radius α 30 l)*r +
        q l ^ P * (edge c l + epsilon l ^ 3)) ≤ L ^ (-75:ℝ)*r + epsilon l ^ 2

theorem moving_test {α lo c d C ρ G γ : ℝ} (ha : 1 < α) (hu : α < 2)
    (hlo : 0 < lo) (hc : 0 < c) (hd : c < d/2) (hC : 0 < C) (hρ : 0 < ρ)
    (hG : 0 < G) (hγ : 0 < γ) (A P : ℝ) :
    ∀ᶠ l : ℝ in atTop, MovingTest α lo c d C ρ G γ A P l := by
  have hB := ballPower_ge α 14
  have hA := loss_nonneg α 14
  filter_upwards [eventually_gt_atTop 0,
    moving_budget ha hu hB le_rfl hC hρ hG.le A, room ha hu hlo hC.le A P,
    residual_conversion hC (by norm_num : (50000:ℝ) < 60000) P,
    time_budget hlo hG hγ, seed ha hu hc hd hG A,
    nonlinear_loss hA (B := ballPower α 14) rfl hc hG.le P,
    central_budget ha hu hA (B := ballPower α 14) rfl hc hG P]
    with l hl hb hr he ht hs hn hz
  obtain ⟨hL,hM,hS,hs₀,hcap,hfrac⟩ := hb
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hr
  refine ⟨hL,hM,hS,hcap,hfrac,h₁,h₂,h₃,h₄,he,?_⟩
  intro f hf
  refine ⟨ht f hf _, ?_⟩
  intro s h
  have hr := late_range hl (hlo.trans_le hf) h
  have hp : 0 < start l := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hl _) _
  exact ⟨(hs f (hlo.trans_le hf) s h).trans hs₀, hn _ hr.1 hr.2,
    hz _ (mul_pos hp (exp_pos _)).le⟩

theorem simultaneous {α lo hi c d C ρ G γ : ℝ} (ha : 1 < α) (hu : α < 2)
    (hlo : 0 < lo) (hhi : 0 < hi) (hc : 0 < c) (hd : c < d/2)
    (hC : 0 < C) (hρ : 0 < ρ) (hG : 0 < G) (hγ : 0 < γ) (A P : ℝ) :
    ∀ᶠ b : ℝ in atTop, FirstTest α hi d G γ (Scales.L b 0) ∧
      ∀ i, MovingTest α lo c d C ρ G γ A P (Scales.L b i) := by
  have hd₀ : 0 < d := by linarith
  filter_upwards [Scales.eventually_all_L (first_test ha hhi hd₀ hG hγ),
    Scales.eventually_all_L (moving_test ha hu hlo hc hd hC hρ hG hγ A P)]
    with b h₁ h₂
  exact ⟨h₁ 0,h₂⟩
end GsqgSingular.PacketBudget
