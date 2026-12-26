/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungMode
public import GsqgSingular.Horizontal.Capped
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-!
# The capped Wiener estimate on the moving lattice

The input scale and the inverse clock derivative may both vary with time.
There is a common summable majorant for the weighted coefficients before
taking any supremum. Both rays and the zero frequency are retained.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ENNReal

namespace GsqgSingular.PreparedYoung
open Horizontal.Capped (Grid height)
open PeriodicYoung (target)
open PacketBudget (multiplier forcingRate momentCost)

variable {α d a b K ρ lo S : ℝ} {Y : ℂ} {f : Field}

def mesh (G : Grid) (a : ℝ) : ℝ := a / G.N

theorem grid_pos (G : Grid) : 0 < (G.N:ℝ) := Nat.cast_pos.mpr G.positive

theorem mesh_pos (G : Grid) (ha : 0 < a) : 0 < mesh G a := div_pos ha (grid_pos G)

theorem mesh_freq (G : Grid) (n : ℤ) (a : ℝ) :
    mesh G a * n = a * G.freq n := by
  unfold mesh Grid.freq
  ring

theorem mult_eq (m : ℕ) (hK : 0 ≤ K) (ρ x : ℝ) :
    multiplier m K ρ x = (1+|x|)^m * exp (ρ * height (ENNReal.ofReal K) x) := by
  rw [Horizontal.Capped.height_finite hK]
  rfl

theorem cap_room (hd : 1 ≤ d) (hl : 0 < lo) (ha : lo ≤ a)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hr : 16*ρ ≤ a)
    (hc : 4*ρ^2*K ≤ c₀^2*d*lo) (x : ℝ) :
    ρ * min |x| K ≤ |a*x|/16 ∧ ρ * min |x| K ≤ c₀/2 * √(d*|a*x|) := by
  have hp := hl.trans_le ha
  have hd' := zero_lt_one.trans_le hd
  have hg := c₀_pos
  rw [abs_mul,abs_of_pos hp]
  refine ⟨?_,le_of_sq_le_sq ?_ (by positivity)⟩
  · have h₁ := mul_le_mul_of_nonneg_left (min_le_left |x| K) hρ
    linarith only [h₁,mul_le_mul_of_nonneg_right hr (abs_nonneg x)]
  have h₁ : (min |x| K)^2 ≤ K*|x| := by
    rw [sq]
    exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (by positivity) hK
  have h₂ := mul_le_mul_of_nonneg_right hc (abs_nonneg x)
  have h₃ := mul_le_mul_of_nonneg_left ha (show 0 ≤ c₀^2*d*|x| by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ρ),h₂,h₃]

def ray (G : Grid) (lo : ℝ) (m : ℕ) (n : ℤ) :=
  (G.N:ℝ)⁻¹ * ((1+|G.freq n|)^m * exp (-forcingRate lo c₀ * √|G.freq n|))

theorem ray_nonneg (G : Grid) (lo : ℝ) (m : ℕ) (n : ℤ) : 0 ≤ ray G lo m n := by
  unfold ray
  positivity

theorem ray_neg (G : Grid) (lo : ℝ) (m : ℕ) (n : ℤ) :
    ray G lo m (-n) = ray G lo m n := by
  simp [ray]

theorem ray_sum (G : Grid) (hl : 0 < lo) (m : ℕ) :
    Summable (ray G lo m) ∧
    ∑' n : ℤ, ray G lo m n ≤ 4 * momentCost m (forcingRate lo c₀) := by
  have hp := grid_pos G
  have hu : (G.N:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (by exact_mod_cast (show 1 ≤ G.N from G.positive))
  obtain ⟨hs,hw⟩ := PacketBudget.gevrey_sum (inv_pos.mpr hp) hu
    (PacketBudget.forcingRate_pos hl c₀_pos) m
  have he : (fun n : ℕ => ray G lo m n) =
      fun n : ℕ => (G.N:ℝ)⁻¹ * ((1+n*(G.N:ℝ)⁻¹)^m *
        exp (-forcingRate lo c₀ * √(n*(G.N:ℝ)⁻¹))) := by
    funext n
    rw [ray,Grid.freq,Int.cast_natCast,div_eq_mul_inv,abs_of_nonneg (by positivity)]
  rw [← he] at hs hw
  have hn : Summable (fun n : ℕ => ray G lo m (-n)) := by simp_rw [ray_neg]; exact hs
  refine ⟨Summable.of_nat_of_neg hs hn,?_⟩
  rw [Summable.tsum_of_nat_of_neg hs hn]
  simp_rw [ray_neg]
  linarith only [hw,ray_nonneg G lo m 0]

def costFactor (α lo : ℝ) (m : ℕ) :=
  price α * jets m * (exp (lo/16)+1)

def totalCost (α lo : ℝ) (m : ℕ) :=
  costFactor α lo m * (4 * momentCost m (forcingRate lo c₀))

theorem costFactor_nonneg (ha : 1 < α) (hb : α < 2) (lo : ℝ) (m : ℕ) :
    0 ≤ costFactor α lo m := by
  have hp := price_pos ha hb
  have hj := jets_nonneg m
  unfold costFactor
  positivity

def value (α d K ρ : ℝ) (G : Grid) (m : ℕ) (f : Field) (a b : ℝ) (n : ℤ) (Y : ℂ) :=
  multiplier m K ρ (G.freq n) * b *
    ∑ i ∈ Finset.range (m+1), ‖iteratedDeriv i (mode α d (mesh G a) f n) Y‖

theorem value_nonneg (α d K ρ : ℝ) (G : Grid) (m : ℕ) (f : Field)
    (a : ℝ) (hb : 0 ≤ b) (n : ℤ) (Y : ℂ) :
    0 ≤ value α d K ρ G m f a b n Y := by
  unfold value multiplier
  positivity

theorem weighted_mode (ha : 1 < α) (hb : α < 2) (hd : 1 ≤ d) (hl : 0 < lo)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hc : 4*ρ^2*K ≤ c₀^2*d*lo)
    (hi : Integrable f) (hu : lo ≤ a) (hr : 16*ρ ≤ a) (hp : 0 ≤ b)
    (hs : b * size f * a ≤ S) (G : Grid) (m : ℕ) (n : ℤ) (hy : Y ∈ target) :
    value α d K ρ G m f a b n Y ≤ S * costFactor α lo m * ray G lo m n := by
  have hg := grid_pos G
  have hx := mesh_pos G (hl.trans_le hu)
  have hj := mode_jets ha hb (zero_lt_one.trans_le hd) hx.le hi n m hy
  have hk := cap_room hd hl hu hρ hK hr hc |G.freq n|
  have hm := PacketBudget.forcing_mode hl c₀_pos hd (abs_nonneg (G.freq n)) hu hk.1 hk.2 m
  have he : |a * (|G.freq n|)| = |a*G.freq n| := by rw [abs_mul,abs_abs,← abs_mul]
  rw [PacketBudget.forcingPair,he] at hm
  simp only [multiplier,abs_abs] at hm
  rw [mesh_freq] at hj
  have hw : 0 ≤ multiplier m K ρ (G.freq n) * b := by unfold multiplier; positivity
  have hs' := mul_nonneg (mul_nonneg hp (size_nonneg f)) (hl.trans_le hu).le
  have ht : 0 ≤ price α * jets m * (G.N:ℝ)⁻¹ :=
    mul_nonneg (mul_nonneg (price_pos ha hb).le (jets_nonneg m)) (inv_pos.mpr hg).le
  calc
    _ ≤ multiplier m K ρ (G.freq n) * b *
        (size f * (price α * mesh G a * decay c₀ d |a*G.freq n|) * jets m) :=
      mul_le_mul_of_nonneg_left hj hw
    _ = (b * size f * a) * (price α * jets m * (G.N:ℝ)⁻¹) *
        (multiplier m K ρ (G.freq n) * decay c₀ d |a*G.freq n|) := by
      rw [mesh,div_eq_mul_inv]; ring
    _ ≤ S * (price α * jets m * (G.N:ℝ)⁻¹) *
        ((exp (lo/16)+1) * ((1+|G.freq n|)^m *
          exp (-forcingRate lo c₀ * √|G.freq n|))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hs ht) hm
        (by unfold multiplier decay; positivity) (mul_nonneg (hs'.trans hs) ht)
    _ = _ := by unfold costFactor ray; ring

variable {T : Type*} [Nonempty T] {F : T → Field} {lam invClock : T → ℝ}

theorem target_nonempty : Nonempty target :=
  ⟨⟨((1:ℝ):ℂ),PeriodicYoung.target_real (by norm_num) (by norm_num)⟩⟩

def packet (α d K ρ : ℝ) (G : Grid) (m : ℕ) (F : T → Field)
    (lam invClock : T → ℝ) (n : ℤ) (p : T × target) :=
  value α d K ρ G m (F p.1) (lam p.1) (invClock p.1) n p.2

def budget (α d K ρ : ℝ) (G : Grid) (m : ℕ) (F : T → Field)
    (lam invClock : T → ℝ) (n : ℤ) :=
  ⨆ p : T × target, packet α d K ρ G m F lam invClock n p

theorem weighted_sum (ha : 1 < α) (hb : α < 2) (hd : 1 ≤ d) (hl : 0 < lo)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hc : 4*ρ^2*K ≤ c₀^2*d*lo)
    (hi : ∀ t, Integrable (F t)) (hu : ∀ t, lo ≤ lam t) (hr : ∀ t, 16*ρ ≤ lam t)
    (hp : ∀ t, 0 ≤ invClock t) (hs : ∀ t, invClock t * size (F t) * lam t ≤ S)
    (G : Grid) (m : ℕ) :
    (∀ n, BddAbove (Set.range (packet α d K ρ G m F lam invClock n))) ∧
    Summable (budget α d K ρ G m F lam invClock) ∧
    (∑' n, budget α d K ρ G m F lam invClock n) ≤ S * totalCost α lo m := by
  let _ := target_nonempty
  let M := S * costFactor α lo m
  let t₀ : T := Classical.arbitrary T
  have hS : 0 ≤ S := (mul_nonneg (mul_nonneg (hp t₀) (size_nonneg _))
    (hl.trans_le (hu t₀)).le).trans (hs t₀)
  have hM : 0 ≤ M := mul_nonneg hS (costFactor_nonneg ha hb lo m)
  have h (n : ℤ) (p : T × target) :
      packet α d K ρ G m F lam invClock n p ≤ M * ray G lo m n :=
    weighted_mode ha hb hd hl hρ hK hc (hi p.1) (hu p.1) (hr p.1) (hp p.1) (hs p.1)
      G m n p.2.property
  have hb' (n : ℤ) : BddAbove (Set.range (packet α d K ρ G m F lam invClock n)) := by
    exact ⟨M * ray G lo m n, by rintro _ ⟨p,rfl⟩; exact h n p⟩
  have hn (n : ℤ) : 0 ≤ budget α d K ρ G m F lam invClock n := by
    let p : T × target := Classical.arbitrary _
    exact (value_nonneg _ _ _ _ G m _ _ (hp p.1) n p.2).trans (le_ciSup (hb' n) p)
  have hw (n : ℤ) : budget α d K ρ G m F lam invClock n ≤ M * ray G lo m n :=
    ciSup_le (h n)
  obtain ⟨h₁,h₂⟩ := ray_sum G hl m
  have h₃ := h₁.mul_left M
  have h₄ := Summable.of_nonneg_of_le hn hw h₃
  refine ⟨hb',h₄,(h₄.tsum_le_tsum hw h₃).trans ?_⟩
  rw [tsum_mul_left,totalCost,← mul_assoc S]
  exact mul_le_mul_of_nonneg_left h₂ hM

end GsqgSingular.PreparedYoung
