/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungClock
public import GsqgSingular.PreparedYoungEnergy
public import GsqgSingular.PacketBudgetForcing
public import GsqgSingular.PacketBudgetLattice

@[expose] public section

/-!
# The exact moving young potential at packet scales

The horizontal grid, cutoff, exponential rate and physical radius are
those of the moving packet. The lower threshold on the scale is chosen
before the source path, clock,-frequency functions and mode suprema.
-/

noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff

namespace GsqgSingular.PreparedYoung
open StripTimes (q q_pos nextScale)
open PacketBudget (radius radius_pos radius_gap radius_large cap cap_eq
  cells cells_pos boxSize box_pos box_large forcing forcing_absorb)
open Horizontal.Capped (Grid)

variable {α lo C H A c l ρ : ℝ} {m : ℕ}

def packetGrid (H l : ℝ) : Grid :=
  ⟨cells H l, Nat.cast_pos.mp (cells_pos H l)⟩

def sourceMass (c l : ℝ) := q l ^ 2 * exp (-c * nextScale l)

def lateCost (A c l : ℝ) := q l ^ (A+A+2) * exp (-c * nextScale l)

/-- Uniform room for the cutoff, the physical support and the full lattice. -/
def Room (α lo C A c l : ℝ) (m : ℕ) : Prop :=
  32 ≤ l ∧ 8 ≤ radius α 20 l ∧ q l ^ 2 ≤ radius α 20 l ∧
  radius α 20 l + q l ^ 2 < radius α 25 l ∧
  (∀ ρ ∈ Icc 0 (q l), 4*ρ^2*cap C l ≤ c₀^2*radius α 20 l*lo) ∧
  lateCost A c l * totalCost α lo m ≤ forcing c l

theorem room (ha : 1 < α) (hb : α < 2) (hl : 0 < lo) (hc : 0 < c)
    (C A : ℝ) (m : ℕ) : ∀ᶠ l : ℝ in atTop, Room α lo C A c l m := by
  have h := zero_lt_one.trans ha
  have h₀ := c₀_pos
  have hr : (1:ℝ) ≤ 20 := by norm_num
  filter_upwards [eventually_ge_atTop 32,
    radius_large h hb hr (by norm_num : (0:ℝ) < 1/8) 0,
    radius_large h hb hr zero_lt_one 2,
    radius_gap ha (by norm_num : (0:ℝ) < 20) (show (20:ℝ) < 25 by norm_num)
      (by norm_num : (0:ℝ) < 1/4) 0,
    radius_large h hb hr (show 0 < c₀^2*lo/(4) by positivity) (2+C*2),
    forcing_absorb hc (A+A+2) (totalCost α lo m)] with l he hd hs hg hk hu
  rw [Real.rpow_zero] at hd
  rw [Real.rpow_two,one_mul] at hs
  rw [Real.rpow_zero,one_mul] at hg
  refine ⟨he,by linarith only [hd],hs,by linarith only [hg,hs,radius_pos α 25 l],?_,hu⟩
  intro ρ hρ
  rw [Real.rpow_add (q_pos l),Real.rpow_two,← cap_eq,div_mul_eq_mul_div] at hk
  have hv := (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp hk
  have hK : 0 ≤ cap C l := sq_nonneg _
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.1 hρ.2 2)
      (by norm_num : (0:ℝ) ≤ 4)) hK).trans (by linarith only [hv])

theorem packet_period (hH : 0 ≤ H) (α : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ a : ℝ, 0 < a → a ≤ exp ((2*H+1)*l) →
      4*boxSize α l < 2*π/mesh (packetGrid H l) a := by
  filter_upwards [PacketBudget.cell_room hH (by norm_num : (0:ℝ) < 4) α]
    with l h a hp ha
  rw [lt_div_iff₀ (mesh_pos _ hp),mesh,← mul_div_assoc,
    div_lt_iff₀ (grid_pos _)]
  exact (h a hp ha).trans_lt
    (lt_mul_of_one_lt_left (cells_pos H l) (by linarith only [Real.pi_gt_three]))

theorem lateCost_bound {f : Field} {a u : ℝ}
    (hs : size f ≤ sourceMass c l) (ha : a ∈ Icc 0 (q l^A))
    (hu : u ∈ Icc 0 (q l^A)) :
    u * size f * a ≤ lateCost A c l := by
  have hq := q_pos l
  rw [lateCost,Real.rpow_add (q_pos l),Real.rpow_add (q_pos l),Real.rpow_two]
  calc
    _ ≤ q l ^ A * (q l ^ 2 * exp (-c * nextScale l)) * q l ^ A :=
      mul_le_mul (mul_le_mul hu.2 hs (size_nonneg _) (Real.rpow_pos_of_pos (q_pos l) _).le)
        ha.2 ha.1 (by positivity)
    _ = _ := by ring


/-- These are pointwise inequalities, with no regularity assumed. -/
def LateAt (lo ρ A l a u : ℝ) : Prop :=
  lo ≤ a ∧ 16*ρ ≤ a ∧ a ≤ q l ^ A ∧ u ∈ Icc 0 (q l ^ A)

/-- Actual late strip frequencies supply the bounds in `LateAt`. -/
theorem lateAt_of_requirements {c C hi τ K A f P a ν : ℝ}
    (r : StripTimes.Requirements α c C lo hi τ K l (nextScale l) (q l) A)
    (hα : 1 < α) (h₂ : α < 2) (hl : 0 < lo) (hf : lo ≤ f)
    (hρ : 16*ρ ≤ f) (hP : 1 ≤ P) (ha : a ∈ Icc f (q l ^ A))
    (hv : ν = q l * P * (f / a) ^ (α / 2)) :
    LateAt lo ρ A l a ν⁻¹ := by
  have h := r.late_speed_at (zero_lt_one.trans hα) h₂ hl hf hP ha hv
  exact ⟨hf.trans ha.1,hρ.trans ha.1,ha.2,(inv_pos.mpr h.1).le,h.2.2.2⟩

variable {Y : Type*} {F : Y → Field} {lam u : Y → ℝ}

def estimate (α C c H l ρ : ℝ) (m : ℕ) (F : Y → Field) (lam u : Y → ℝ) : Prop :=
  let G := packetGrid H l
  let d := radius α 20 l
  let K := cap C l
  (∀ n, BddAbove (Set.range (packet α d K ρ G m F lam u n))) ∧
  Summable (budget α d K ρ G m F lam u) ∧
  (∑' n, budget α d K ρ G m F lam u n) ≤ forcing c l


theorem field1 [Nonempty Y] (ha : 1 < α) (hb : α < 2) (hl : 0 < lo)
    (hr : Room α lo C A c l m) (hρ : ρ ∈ Icc 0 (q l))
    (hi : ∀ t, Integrable (F t)) (hs : ∀ t, size (F t) ≤ sourceMass c l)
    (hu : ∀ t, LateAt lo ρ A l (lam t) (u t)) (H : ℝ) :
    estimate α C c H l ρ m F lam u := by
  have hd : 1 ≤ radius α 20 l := le_trans (by norm_num) hr.2.1
  have hp := hr.2.2.2.2.1 ρ hρ
  have hcost (t : Y) : u t * size (F t) * lam t ≤ lateCost A c l :=
    lateCost_bound (hs t) ⟨hl.le.trans (hu t).1,(hu t).2.2.1⟩ (hu t).2.2.2
  obtain ⟨h₁,h₂,h₃⟩ := weighted_sum ha hb hd hl hρ.1 (sq_nonneg _) hp hi
    (fun t => (hu t).1) (fun t => (hu t).2.1) (fun t => (hu t).2.2.2.1)
    hcost (packetGrid H l) m
  exact ⟨h₁,h₂,h₃.trans hr.2.2.2.2.2⟩


variable {T : ℝ} {X : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {a : X → Path} {τ : X → Y → Icc 0 T} {L U : X → Y → ℝ}

def stable (α C H l ρ : ℝ) (m : ℕ) (a : X → Path)
    (τ : X → Y → Icc 0 T) (L U : X → Y → ℝ) : Prop :=
  ∀ x : X, Tendsto (fun v => ∑' n, distance α (radius α 20 l) (cap C l)
    ρ (packetGrid H l) m (viewed a τ v) (viewed a τ x) (L v) (L x) (U v) (U x) n)
    (𝓝 x) (𝓝 0)

theorem field1_continuous [Nonempty Y] (ha : 1 < α) (hb : α < 2) (hl : 0 < lo)
    (hr : Room α lo C A c l m) (hρ : ρ ∈ Icc 0 (q l))
    (hi : TrialYoung.UniformL1 T a)
    (hs : ∀ x, ∀ t ∈ Icc 0 T,
      confined (q l ^ 2) (a x t) ∧ size (a x t) ≤ sourceMass c l)
    (ht : Continuous (Function.uncurry τ))
    (hL : Continuous (Function.uncurry L)) (hU : Continuous (Function.uncurry U))
    (hu : ∀ x y, LateAt lo ρ A l (L x y) (U x y)) (H : ℝ) :
    stable α C H l ρ m a τ L U := by
  have hd : 1 ≤ radius α 20 l := le_trans (by norm_num) hr.2.1
  have hp := hr.2.2.2.2.1 ρ hρ
  have hx : 0 ≤ sourceMass c l := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hq := Real.rpow_pos_of_pos (q_pos l) A
  have hM : q l ^ A ≤ sourceMass c l + q l ^ A := le_add_of_nonneg_left hx
  intro x
  refine clock_continuity ha hb hd hl (sq_nonneg (q l)) hρ.1 (sq_nonneg _) hp hi ht hL hU
    (M:=sourceMass c l + q l ^ A) ?_ (packetGrid H l) m x
  intro v y
  obtain ⟨hs₁,hs₂⟩ := hs v _ (τ v y).property
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hu v y
  exact ⟨hi.1 v _ (τ v y).property,hs₁,hs₂.trans (le_add_of_nonneg_right hq.le),
    h₁,h₂,h₃.trans hM,h₄,h₅.trans hM⟩

end GsqgSingular.PreparedYoung

