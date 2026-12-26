/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetLattice

@[expose] public section

/-!
# Summing the slow lattice with the time supremum inside

Mode zero has one copy. Positive indices stand for both signs. The
number of indices retained for all times may grow exponentially,
but only its logarithm enters the gradient bound.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes Finset

def sample (B ξ lam : ℝ) (n : ℕ) : ℝ :=
  if lam * (n/B) ≤ 2*ξ then (if n = 0 then 1 else 2) * (lam/B) else 0

theorem sample_sum {T : Type*} [Nonempty T] {lam : T → ℝ} {B ξ lo : ℝ}
    (hB : 0 < B) (hξ : 0 < ξ) (hl : 0 < lo)
    (hlo : ∀ t, lo ≤ lam t) (hstep : ∀ t, lam t / B ≤ ξ) :
    let F (n : ℕ) := ⨆ t, sample B ξ (lam t) n
    let K := ⌈2*ξ*B/lo⌉₊
    (∀ n, BddAbove (Set.range fun t => sample B ξ (lam t) n)) ∧
      Summable F ∧ (∑' n, F n) ≤ ξ + 4*ξ*(1+log K) := by
  intro F K
  have h₀ (t : T) : sample B ξ (lam t) 0 ≤ ξ := by
    have hq : 0 ≤ 2*ξ := by positivity
    simpa [sample,hq] using hstep t
  have h₁ (n : ℕ) (hn : 1 ≤ n) (t : T) :
      sample B ξ (lam t) n ≤ 4*ξ * (n:ℝ)⁻¹ := by
    unfold sample
    split
    · rename_i h
      rw [ite_eq_right (by omega : n ≠ 0)]
      linarith only [mode_mesh hB hn h]
    · positivity
  have hv (n : ℕ) (hn : n ∉ insert 0 (Icc 1 K)) : F n = 0 := by
    have hn' : K < n := by simp only [mem_insert,mem_Icc] at hn; omega
    have hk : 2*ξ*B/lo < (n:ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hn')
    rw [div_lt_iff₀ hl] at hk
    have hz (t : T) : sample B ξ (lam t) n = 0 := by
      have hs : 2*ξ < lam t * (n/B) := by
        rw [← mul_div_assoc,lt_div_iff₀ hB]
        linarith only [hk,mul_le_mul_of_nonneg_right (hlo t) (Nat.cast_nonneg (α := ℝ) n)]
      exact ite_eq_right hs.not_ge
    simp [F,hz]
  refine ⟨?_,summable_of_ne_finset_zero hv,?_⟩
  · intro n
    by_cases h : n = 0
    · subst n
      exact ⟨ξ, by rintro _ ⟨t,rfl⟩; exact h₀ t⟩
    · exact ⟨4*ξ*(n:ℝ)⁻¹, by rintro _ ⟨t,rfl⟩; exact h₁ n (by omega) t⟩
  rw [tsum_eq_sum hv,sum_insert (by simp)]
  exact low_lattice hξ.le (ciSup_le h₀) (fun n hn => ciSup_le (h₁ n hn)) K

theorem common_modes {H lo : ℝ} (hH : 0 ≤ H) (hlo : 0 < lo) :
    ∀ᶠ l : ℝ in atTop, ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 →
      log (⌈2*ξ*(cells H l:ℝ)/(lo/l^2)⌉₊:ℝ) ≤ (4*H+23)*l := by
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (log (4/lo+1))]
    with l hl hlog ξ hp hu
  let x := (4*H+20)*l
  let y := (4*H+22)*l
  have hx : 1 ≤ exp x := Real.one_le_exp (mul_nonneg (by linarith) hl.le)
  have hy : 1 ≤ exp y := Real.one_le_exp (mul_nonneg (by linarith) hl.le)
  have hb : (cells H l : ℝ) ≤ 2*exp x := by
    have h := Nat.ceil_lt_add_one (exp_pos x).le
    change (⌈exp x⌉₊:ℝ) ≤ 2*exp x
    linarith
  have h₁ : l^2 ≤ exp (2*l) := by
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ hl.le (by linarith [Real.add_one_le_exp l]) _
  let Z := 2*ξ*(cells H l:ℝ)/(lo/l^2)
  have hZ : 0 < Z := by have := cells_pos H l; unfold Z; positivity
  have h₂ : Z ≤ 4/lo * exp y := by
    unfold Z
    rw [div_div_eq_mul_div]
    calc
      _ ≤ 2*1*(2*exp x)*exp (2*l)/lo := by gcongr
      _ = _ := by rw [show y = x+2*l by unfold y x; ring, Real.exp_add]; ring
  have h₃ : (⌈Z⌉₊:ℝ) ≤ (4/lo + 1)*exp y := by
    linarith only [Nat.ceil_lt_add_one hZ.le,h₂,hy]
  have h₄ := Real.log_le_log (hZ.trans_le (Nat.le_ceil Z)) h₃
  rw [Real.log_mul (by positivity) (exp_pos _).ne',Real.log_exp] at h₄
  change log (⌈Z⌉₊:ℝ) ≤ _
  unfold y at h₄
  linarith only [h₄,hlog]

theorem sample_growth {α H lo C G : ℝ} (ha : 1 < α) (hu : α < 2)
    (hH : 0 ≤ H) (hlo : 0 < lo) (hC : 0 ≤ C) (hG : 0 ≤ G) :
    ∀ᶠ l : ℝ in atTop, ∀ {T : Type} [Nonempty T] (lam : T → ℝ),
      (∀ t, lo/l^2 ≤ lam t) → (∀ t, lam t ≤ exp ((2*H+1)*l)) →
      let F (n : ℕ) := ⨆ t, sample (cells H l) (xi α C G l) (lam t) n
      Summable F ∧ (∑' n, F n) ≤ (16*H+100)*(1+l)*xi α C G l := by
  filter_upwards [lattice_room ha hu hH hC hG,common_modes hH hlo,
    eventually_gt_atTop 0] with l h hlog hl T hT lam hp hb
  have ht : 0 < lo/l^2 := by positivity
  obtain ⟨_,hs,hv⟩ := sample_sum (cells_pos H l) h.1 ht hp
    (fun t => h.2.2 (lam t) (ht.trans_le (hp t)) (hb t))
  refine ⟨hs,hv.trans ?_⟩
  have h₀ := hlog _ h.1 h.2.1
  linarith only [mul_le_mul_of_nonneg_left h₀ h.1.le,
    mul_nonneg hH h.1.le,mul_pos hl h.1,h.1]
end GsqgSingular.PacketBudget
