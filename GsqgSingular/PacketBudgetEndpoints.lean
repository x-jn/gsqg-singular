/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetAssembly

@[expose] public section

/-!
# Sources with distinct maximizing times in the late interval

The time-independent exterior error is divided by the smallest amplitude.
The normalized quadratic term is largest at the final amplitude. Averaging
the endpoint bounds allows both terms to take their own worst value.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Real Filter FirstScale StripTimes Set

variable {α lo hi c d C ρ G γ A P l lam r r₀ rₑ L : ℝ}

def linearFactor (α A l : ℝ) := epsilon l ^ 3 + q l ^ A * remote α l

def quadraticFactor (l : ℝ) :=
  q l ^ (-1/4:ℝ) + nextScale l ^ (2:ℝ) * q l ^ (-1/2:ℝ)

def separate (α A c d l : ℝ) :=
  linearFactor α A l / start l + quadraticFactor l + forcing d l / (start l * edge c l)

theorem linearFactor_nonneg (α A l : ℝ) : 0 ≤ linearFactor α A l := by
  have h₀ := epsilon_pos l
  have h₁ := q_pos l
  have h₂ := radius_pos α 20 l
  have h₃ := radius_pos α 30 l
  unfold linearFactor remote
  positivity

theorem quadraticFactor_nonneg (l : ℝ) : 0 ≤ quadraticFactor l := by
  have := q_pos l
  unfold quadraticFactor
  rw [Real.rpow_two]
  positivity

theorem normalize_sum {a b f : ℝ} (hr : 0 < r) (h₀ : 0 < r₀) :
    (a*r + b*r^2 + f)/(r₀*r) = a/r₀ + b*(r/r₀) + f/(r₀*r) := by
  field_simp

theorem separate_max {b f : ℝ} (hb : 0 ≤ b) (hf : 0 ≤ f)
    (a : ℝ) (he : 0 < rₑ) (hl : rₑ ≤ r) (hu : r ≤ r₀) :
    (a*r + b*r^2 + f)/(r₀*r) ≤ a/r₀ + b + f/(r₀*rₑ) := by
  have hr := he.trans_le hl
  have h₀ := hr.trans_le hu
  rw [normalize_sum hr h₀]
  exact add_le_add (add_le_add le_rfl
    (mul_le_of_le_one_right hb ((div_le_one h₀).mpr hu)))
    (div_le_div_of_nonneg_left hf (by positivity) (mul_le_mul_of_nonneg_left hl h₀.le))

theorem separate_endpoints {a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (he : 0 < rₑ) (h₀ : 0 < r₀) :
    a/r₀ + b + f/(r₀*rₑ) ≤ (a*rₑ + b*rₑ^2 + f)/(r₀*rₑ) +
      (a*r₀ + b*r₀^2 + f)/(r₀*r₀) := by
  rw [normalize_sum he h₀,normalize_sum h₀ h₀,div_self h₀.ne',mul_one]
  linarith only [show 0 ≤ a/r₀ by positivity,show 0 ≤ b*(rₑ/r₀) by positivity,
    show 0 ≤ f/(r₀*r₀) by positivity]

theorem separate_late (hL : 0 < nextScale l) (hr : edge c l ≤ r) (hu : r ≤ start l) :
    late α A d l r / (start l*r) ≤ separate α A c d l :=
  separate_max (quadraticFactor_nonneg l) (exp_pos _).le (linearFactor α A l)
    (mul_pos (Real.rpow_pos_of_pos hL _) (exp_pos _)) hr hu

theorem endpoints_late (hL : 0 < nextScale l) :
    separate α A c d l ≤ late α A d l (edge c l) / (start l * edge c l) +
      late α A d l (start l) / (start l * start l) :=
  separate_endpoints (linearFactor_nonneg α A l) (quadraticFactor_nonneg l)
    (exp_pos _).le (mul_pos (Real.rpow_pos_of_pos hL _) (exp_pos _))
    (Real.rpow_pos_of_pos hL _)

def distinctCost (α c d G A l E : ℝ) :=
  q l ^ A * (early α c d l / edge c l) + (G/2) * separate α A c d l + E

theorem distinct_source {E : ℝ} (h : MovingTest α lo c d C ρ G γ A P l) (hc : 0 < c)
    (hlo : 0 < lo) (hlam : lo ≤ lam) (hG : 0 ≤ G)
    (hE : E ≤ G * nextScale l ^ defect (degree (ballPower α 14))) :
    distinctCost α c d G A l E ≤ sSup (sourceSet α c d G A l lam) := by
  have hL := zero_lt_one.trans_le h.1
  have hf := hlo.trans_le hlam
  have ht : 0 < duration c lam (nextScale l) := by unfold duration growth; positivity
  have hm := (sourceSup h hc hlo hlam).2.1
  have h₁ : cost α c d G A l (edge c l) ≤ sSup (sourceSet α c d G A l lam) := by
    refine le_csSup hm ⟨-duration c lam (nextScale l),⟨le_rfl,neg_nonpos.mpr ht.le⟩,?_⟩
    exact congrArg (cost α c d G A l) (last_amplitude hL hf)
  have h₂ : cost α c d G A l (start l) ≤ sSup (sourceSet α c d G A l lam) := by
    refine le_csSup hm ⟨0,⟨neg_nonpos.mpr ht.le,le_rfl⟩,?_⟩
    simp
  have h₃ := mul_le_mul_of_nonneg_left
    (endpoints_late (α := α) (A := A) (c := c) (d := d) hL) hG
  unfold cost at h₁ h₂
  unfold distinctCost
  linarith only [h₁,h₂,h₃,hE]

theorem first_distinct_source {E : ℝ} (h : FirstTest α hi d G γ L)
    (hf : 0 < lam) (hu : lam ≤ hi)
    (hE : E ≤ G * L ^ defect (degree (ballPower α 14))) :
    let r₀ := L^(-78:ℝ)
    let S := 2*π / (lam / (waveCount α L : ℝ))
    G * (r₀⁻¹)^2 * (S ^ (-(α-1)) * r₀ + exp (-d * L / 2)) + E ≤
      L^(-periodLoss α)/2 :=
  (add_le_add le_rfl hE).trans (h.2.2.2 lam hf hu).2.2.1

end GsqgSingular.PacketBudget
