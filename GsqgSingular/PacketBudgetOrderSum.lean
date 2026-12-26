/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetTensor
public import GsqgSingular.PacketBudgetPolynomial
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Summation over all nonlinear orders and their shift tuples

The arity is n + 1. The estimate also covers the linear term.
Inputs may be indexed by an arbitrary summable family. There is
no factor equal to the number of Fourier modes in the carrier.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal.Capped Finset

variable {I : Type*} {m a : ℕ} {W R B K ρ Δ : ℝ} {Y : I → ℝ}
    {G : Grid} {C : ℤ → ℂ}

theorem sigma_cost {A : Type*} {D : A → Type*}
    {f : (Σ i, D i) → ℝ} {g : A → ℝ}
    (hn : ∀ w, 0 ≤ f w) (hg : Summable g)
    (h : ∀ i, Summable (fun v => f ⟨i,v⟩) ∧ ∑' v, f ⟨i,v⟩ ≤ g i) :
    Summable f ∧ ∑' w, f w ≤ ∑' i, g i := by
  have hs : Summable (fun i => ∑' v, f ⟨i,v⟩) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => hn _) (fun i => (h i).2) hg
  have hf := (summable_sigma_of_nonneg hn).mpr ⟨fun i => (h i).1,hs⟩
  exact ⟨hf,hf.tsum_sigma.trans_le (hs.tsum_le_tsum (fun i => (h i).2) hg)⟩

abbrev ModeWord (I : Type*) := Σ n : ℕ, Fin (n+1) → I
abbrev ShiftWord (I : Type*) := Σ w : ModeWord I, Fin (w.1+1) → ℤ

def orderCharge (m : ℕ) (W : ℝ) (Y : I → ℝ) (w : ModeWord I) :=
  ((w.1:ℝ)+2)^m * W^w.1 * ∏ i, Y (w.2 i)

theorem orderCharge_nonneg (m : ℕ) (hW : 0 ≤ W) (hY : ∀ i, 0 ≤ Y i) (w : ModeWord I) :
    0 ≤ orderCharge m W Y w :=
  mul_nonneg (by positivity) (prod_nonneg fun i _ => hY _)

theorem order_charge (m : ℕ) (hW : 0 ≤ W) (hY : ∀ i, 0 ≤ Y i)
    (hs : Summable Y) (hr : W * ∑' i, Y i ≤ 1/2) :
    Summable (orderCharge m W Y) ∧
    ∑' w, orderCharge m W Y w ≤ 2^m * (∑' i, Y i) * markedMoment m := by
  let Z := ∑' i, Y i
  have hZ : 0 ≤ Z := tsum_nonneg hY
  have hg := (marked_summable m).mul_left (2^m * Z)
  suffices Summable (orderCharge m W Y) ∧
      ∑' w, orderCharge m W Y w ≤
        ∑' n : ℕ, 2^m * Z * (((n:ℝ)+1)^m * (1/2:ℝ)^n) by
    rw [tsum_mul_left] at this
    exact this
  refine sigma_cost (orderCharge_nonneg m hW hY) hg fun n => ?_
  let F := fun v : Fin (n+1) → I => ∏ i, Y (v i)
  have h₀ (s : Finset (Fin (n+1) → I)) : ∑ v ∈ s, F v ≤ Z^(n+1) := by
    have h := tensor_box (W := fun _ : Fin (n+1) => Y) (b := fun _ => Z)
      (fun _ => hY) (fun _ => hs) (fun _ => le_rfl) s
    simpa only [prod_const,card_univ,Fintype.card_fin] using h
  have hf : Summable F := summable_of_sum_le (fun _ => prod_nonneg fun _ _ => hY _) h₀
  have h₁ := hf.tsum_le_of_sum_le h₀
  refine ⟨hf.mul_left (((n:ℝ)+2)^m * W^n),?_⟩
  change ∑' v, ((n:ℝ)+2)^m * W^n * F v ≤ _
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  have h₂ : ((n:ℝ)+2)^m ≤ (2*((n:ℝ)+1))^m :=
    pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) _
  have h₃ := pow_le_pow_left₀ (mul_nonneg hW hZ) hr n
  calc
    _ = ((n:ℝ)+2)^m * (W*Z)^n * Z := by rw [pow_succ,mul_pow]; ring
    _ ≤ (2*((n:ℝ)+1))^m * (1/2:ℝ)^n * Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₂ h₃ (by positivity) (by positivity)) hZ
    _ = _ := by rw [mul_pow]; ring

def commMass (B : ℝ) (j : I → ℕ) (Y : I → ℝ) (i : I) := (2*B)^(j i) * Y i

def commCharge (G : Grid) (a m : ℕ) (K ρ : ℝ) (C : ℤ → ℂ) (j : I → ℕ)
    (W R : ℝ) (Y : I → ℝ) (z : ShiftWord I) :=
  R * orderCharge m W Y z.1 *
    shiftMoment G (shiftWindows G a K ρ C (j ∘ z.1.2)) z.2

theorem commCharge_nonneg (G : Grid) (a m : ℕ) (K ρ : ℝ) (C : ℤ → ℂ) (j : I → ℕ)
    (hW : 0 ≤ W) (hR : 0 ≤ R) (hY : ∀ i, 0 ≤ Y i) (z : ShiftWord I) :
    0 ≤ commCharge G a m K ρ C j W R Y z :=
  mul_nonneg (mul_nonneg hR (orderCharge_nonneg m hW hY _))
    (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
      (prod_nonneg fun _ _ => windowCost_nonneg _ _ _ _ _ _))

set_option maxHeartbeats 480000 in
theorem comm_charge (m : ℕ) (hW : 0 ≤ W) (hR : 0 ≤ R) (hY : ∀ i, 0 ≤ Y i)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΔ : 0 < Δ)
    (hc : Summable (windowCost G a K ρ C)) (hb : ∑' k, windowCost G a K ρ C k ≤ B)
    (hc' : Summable (windowCost G a K ρ (freqWindow G C)))
    (hb' : ∑' k, windowCost G a K ρ (freqWindow G C) k ≤ B/Δ)
    (j : I → ℕ) (hs : Summable (commMass B j Y))
    (hr : W * ∑' i, commMass B j Y i ≤ 1/2) :
    let F := commCharge G a m K ρ C j W R Y
    Summable F ∧ ∑' z, F z ≤
      R / Δ * (2^m * (∑' i, commMass B j Y i) * markedMoment m) := by
  intro F
  have hB : 0 ≤ B := (tsum_nonneg (windowCost_nonneg _ _ _ _ _)).trans hb
  have hm (i) : 0 ≤ commMass B j Y i := mul_nonneg (by positivity) (hY i)
  obtain ⟨h₀,h₁⟩ := order_charge m hW hm hs hr
  rw [div_eq_mul_inv] at hb'
  have h (w : ModeWord I) :
      Summable (fun v => F ⟨w,v⟩) ∧
      ∑' v, F ⟨w,v⟩ ≤ R/Δ * orderCharge m W (commMass B j Y) w := by
    let J := ∑ i, j (w.2 i)
    have hj : (J:ℝ) ≤ 2^J := by exact_mod_cast J.lt_two_pow_self.le
    have hn := mul_nonneg hR (orderCharge_nonneg m hW hY w)
    obtain ⟨hu,hv⟩ := joint_moment hK hρ (inv_pos.mpr hΔ).le hc hb hc' hb' (j ∘ w.2)
    unfold F commCharge
    refine ⟨hu.mul_left (R * orderCharge m W Y w),?_⟩
    change ∑' v, R * orderCharge m W Y w *
      shiftMoment G (shiftWindows G a K ρ C (j ∘ w.2)) v ≤ _
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hv hn).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hj (inv_pos.mpr hΔ).le) (pow_nonneg hB J)) hn).trans_eq ?_
    unfold orderCharge commMass
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,mul_pow (2:ℝ) B,div_eq_mul_inv]
    unfold J
    ring
  have hh := sigma_cost (commCharge_nonneg G a m K ρ C j hW hR hY) (h₀.mul_left (R/Δ)) h
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

end GsqgSingular.PacketBudget
