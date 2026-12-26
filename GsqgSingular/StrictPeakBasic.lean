module

public import GsqgSingular.TrialInitialRows
public import GsqgSingular.TrialDomain
public import GsqgSingular.StripLimitMain

@[expose] public section

/-!
# A strict peak from the supports of the finite initial data

For a point off the lattice, choose one moving layer after reducing
the point to the central cell. The same layer misses that point in
every sufficiently long row. Its lower amplitude bound gives a fixed
positive deficit in the limit, independently of the subsequence.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace GsqgSingular.StrictPeak

open Scales LayerScale SmoothStability FiniteHistory
open TrialUpdate (Domain box)
open OldFlow (Starts initialRadius bareRadius)

variable {α b first c C : ℝ} {K : ℕ → ℝ} {i n : ℕ} {x : Point}

def Peak (f : Field) : Prop := ∀ x, x ∉ range lattice → f x < f 0

theorem Peak.eq_iff {f : Field} (h : Peak f) (hp : Periodic f) (x : Point) :
    f x = f 0 ↔ x ∈ range lattice := by
  constructor
  · intro he
    by_contra hx
    exact (h x hx).ne he
  rintro ⟨k,rfl⟩
  simpa only [zero_add] using hp 0 k

theorem Peak.centered {f : Field} (h : Peak f) : Peak (center f) :=
  fun x hx => sub_lt_sub_right (h x hx) _

theorem Peak.smul {f : Field} (h : Peak f) {u : ℝ} (hu : 0 < u) : Peak (u • f) :=
  fun x hx => mul_lt_mul_of_pos_left (h x hx) hu

/-- Use one extra power of the next Q in the uniform box bound.
Restarting the scale sequence at its i-th term makes the estimate
available for every fixed positive value of the base parameter. -/
theorem radius_small (α : ℝ) (hb : 0 < b) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i : ℕ in atTop, initialRadius α b i < r := by
  filter_upwards [(tendsto_log_L hb).eventually (TrialYoung.box_inside_uniform α 1001),
    (tendsto_Q hb).eventually (eventually_gt_atTop (1 / r))] with i h hq
  have h₀ : L (log (L b i)) 0 = L b i := by rw [L_zero, exp_log (L_pos _ _)]
  have h₁ : Q (log (L b i)) (0+1) = Q b (i+1) := by
    rw [Q, Q, L_succ, L_succ, h₀]
  have hw : w (log (L b i)) 0 = w b i := by rw [w, w, h₀]
  have hu := h 0
  rw [hw, h₁, h₀, pow_succ _ 1000] at hu
  have hle : initialRadius α b i * Q b (i+1) ≤ 1 := by
    unfold initialRadius bareRadius
    linarith only [hu]
  have hq' := hq.trans ((Q_strictMono hb) (Nat.lt_succ_self i))
  apply lt_of_mul_lt_mul_right _ (Q_pos b (i+1)).le
  exact hle.trans_lt ((div_lt_iff₀' hr).mp hq')

theorem misses (α : ℝ) (hb : 0 < b) (hx : x ∉ range lattice) :
    ∃ i : ℕ, ∀ {first c C : ℝ} {K : ℕ → ℝ} {n : ℕ}
      {z : Domain α b first c C K}, i < n → Starts n z →
      (Schauder.profile z (i+1)).val x = 0 := by
  obtain ⟨y,hy,k,hx'⟩ := Quotient.exists_cell x
  have hne : y ≠ 0 := by
    rintro rfl
    exact hx ⟨k,by rw [hx',zero_add]⟩
  obtain ⟨i,hi⟩ := (radius_small α hb (Terminal.radius_pos hne)).exists
  refine ⟨i,?_⟩
  intro first c C K n z hn hs
  rw [hx', (Schauder.profile z (i+1)).regular.2]
  by_contra hn'
  exact hi.not_ge (hs i hn y hy hn')

theorem datum_gap (hf : 0 < first) (z : Domain α b first c C K) (hi : i ≤ n)
    (hx : (Schauder.profile z i).val x = 0) :
    lower α b first C i ≤ (datum n z).val 0 - (datum n z).val x := by
  let D (j : ℕ) := Schauder.amplitude z j * (Schauder.profile z j).val 0 -
    Schauder.amplitude z j * (Schauder.profile z j).val x
  have h₀ (j : ℕ) : (Schauder.profile z j).val 0 = 1 :=
    (z.1 j).property.2.2.1 _ (show (0 : Point) ∈ (box b first K j).plateau from rfl)
  have hD (j : ℕ) : 0 ≤ D j := by
    have ha : 0 < Schauder.amplitude z j := (lower_pos hf).trans_le (z.2 j).property.1
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (((z.1 j).property.1 x).2.trans_eq (h₀ j).symm) ha.le)
  have hsum : (datum n z).val 0 - (datum n z).val x = ∑ j ∈ Finset.range (n+1), D j :=
    by simp only [D, Finset.sum_sub_distrib, datum, Schauder.assembled]
  rw [hsum]
  refine le_trans ?_ (Finset.single_le_sum (f := D) (fun j _ => hD j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  change lower α b first C i ≤
    Schauder.amplitude z i * (Schauder.profile z i).val 0 -
      Schauder.amplitude z i * (Schauder.profile z i).val x
  rw [h₀ i,hx,mul_one,mul_zero,sub_zero]
  exact (z.2 i).property.1

/-- Both the index and the deficit are independent of the chosen row
and the clock. In particular the rows need not be nested. -/
theorem row_gap (α c C : ℝ) (K : ℕ → ℝ) (hb : 0 < b) (hf : 0 < first)
    (hx : x ∉ range lattice) :
    ∃ i : ℕ, ∃ d > 0, ∀ n : ℕ, i < n → ∀ z : Domain α b first c C K,
      Starts n z → d ≤ (datum n z).val 0 - (datum n z).val x := by
  obtain ⟨i,hi⟩ := misses α hb hx
  exact ⟨i,lower α b first C (i+1),lower_pos hf,
    fun _ hn z hs => datum_gap hf z hn (hi hn hs)⟩

/-- The selected lengths need only tend to infinity. -/
theorem peak_of_rows (hb : 0 < b) (hf : 0 < first)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {z : ℕ → Domain α b first c C K} (hs : ∀ n, Starts (N n) (z n))
    {p : Smooth} (hlim : Tendsto (fun n => datum (N n) (z n)) atTop (𝓝 p)) :
    Peak p.val := by
  have hc (y : Point) :
      Tendsto (fun n => (datum (N n) (z n)).val y) atTop (𝓝 (p.val y)) :=
    (Schauder.continuous_value y).continuousAt.tendsto.comp hlim
  intro x hx
  obtain ⟨i,d,hd,hgap⟩ := row_gap α c C K hb hf hx
  refine sub_pos.mp (hd.trans_le (ge_of_tendsto ((hc 0).sub (hc x)) ?_))
  filter_upwards [hN.eventually (eventually_gt_atTop i)] with n hn
  exact hgap _ hn (z n) (hs n)

/-- One strictly positive lower bound for the deficit works along
all sufficiently long truncations and hence along the chosen subsequence. -/
theorem uniform_gap (hb : 0 < b) (hf : 0 < first)
    {z : ℕ → Domain α b first c C K} (hs : ∀ n, Starts n (z n))
    (hx : x ∉ range lattice) :
    ∃ d > 0, ∀ᶠ n in atTop, d ≤ (datum n (z n)).val 0 - (datum n (z n)).val x := by
  obtain ⟨i,d,hd,hgap⟩ := row_gap α c C K hb hf hx
  exact ⟨d,hd,(eventually_gt_atTop i).mono (fun n hn => hgap n hn (z n) (hs n))⟩

theorem limit_peak (hb : 0 < b) (hf : 0 < first)
    {z : ℕ → Domain α b first c C K} (hs : ∀ n, Starts n (z n))
    {p : Smooth} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto ((fun n => datum n (z n)) ∘ φ) atTop (𝓝 p)) :
    Peak p.val :=
  peak_of_rows hb hf hφ.tendsto_atTop (z := z ∘ φ) (fun n => hs (φ n)) hlim

end GsqgSingular.StrictPeak
