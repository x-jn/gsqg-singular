/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSeries
public import GsqgSingular.PacketBudgetCutoff

@[expose] public section

/-!
# A frequency-spreading estimate with a time supremum inside the lattice sum

Each input mode has a countable output envelope. Summing the rows first
is justified by a nonnegative majorant, and the actual vector-valued
series is absolutely convergent in the output column at every time.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter Finset

variable {U V T E : Type*} [Nonempty T]
    [NormedAddCommGroup E] [CompleteSpace E]

theorem row_spread {W : U → V → ℝ} {P : U → ℝ} (hp : Summable P)
    (hn : ∀ i n, 0 ≤ W i n) (hw : ∀ i, Summable (W i))
    (hrow : ∀ i, ∑' n, W i n ≤ P i) :
    (∀ n, Summable fun i => W i n) ∧
    Summable (fun n => ∑' i, W i n) ∧
    ∑' n, ∑' i, W i n ≤ ∑' i, P i := by
  have hs := Summable.of_nonneg_of_le (fun i => tsum_nonneg (hn i)) hrow hp
  have ht : Summable (Function.uncurry W) :=
    (summable_prod_of_nonneg (fun w => hn w.1 w.2)).mpr ⟨hw,hs⟩
  exact ⟨fun n => ht.prod_symm.prod_factor n, ht.prod_symm.prod,
    ht.tsum_comm.trans_le (hs.tsum_le_tsum hrow hp)⟩

def spreadPeak (Vw : V → ℝ) (F : U → V → T → E) (n : V) :=
  Vw n * ⨆ t, ‖∑' i, F i n t‖

theorem vector_spread {W : U → V → ℝ} {P : U → ℝ} {Vw : V → ℝ}
    {F : U → V → T → E}
    (hp : Summable P) (hv : ∀ n, 0 < Vw n)
    (hn : ∀ i n, 0 ≤ W i n) (hw : ∀ i, Summable (W i))
    (hrow : ∀ i, ∑' n, W i n ≤ P i)
    (hf : ∀ i n t, Vw n * ‖F i n t‖ ≤ W i n) :
    (∀ n t, Summable (fun i => ‖F i n t‖) ∧ Summable (fun i => F i n t)) ∧
    (∀ n, BddAbove (Set.range fun t => ‖∑' i, F i n t‖)) ∧
    Summable (spreadPeak Vw F) ∧ ∑' n, spreadPeak Vw F n ≤ ∑' i, P i := by
  obtain ⟨hc,hs,hcst⟩ := row_spread hp hn hw hrow
  have h₀ (n) (t) (i) : ‖F i n t‖ ≤ W i n / Vw n :=
    (le_div_iff₀ (hv n)).mpr ((mul_comm _ _).trans_le (hf i n t))
  have h₁ (n t) := Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (h₀ n t) ((hc n).div_const (Vw n))
  have h₂ (n t) : ‖∑' i, F i n t‖ ≤ (∑' i, W i n) / Vw n := by
    refine (norm_tsum_le_tsum_norm (h₁ n t)).trans ?_
    rw [← tsum_div_const]
    exact (h₁ n t).tsum_le_tsum (h₀ n t) ((hc n).div_const _)
  have hdd (n) : BddAbove (Set.range fun t => ‖∑' i, F i n t‖) :=
    ⟨(∑' i, W i n) / Vw n, by
      rintro _ ⟨t,rfl⟩
      exact h₂ n t⟩
  have h₃ (n) : spreadPeak Vw F n ≤ ∑' i, W i n :=
    (mul_comm _ _).trans_le ((le_div_iff₀ (hv n)).mp (ciSup_le (h₂ n)))
  have h₄ (n) : 0 ≤ spreadPeak Vw F n := by
    obtain ⟨t⟩ := ‹Nonempty T›
    exact mul_nonneg (hv n).le ((norm_nonneg _).trans (le_ciSup (hdd n) t))
  have hout := Summable.of_nonneg_of_le h₄ h₃ hs
  exact ⟨fun n t => ⟨h₁ n t,(h₁ n t).of_norm⟩,hdd,hout,
    (hout.tsum_le_tsum h₃ hs).trans hcst⟩

theorem shift_sum {X : ℤ → ℝ} (h : Summable X) (k : ℤ) (r : ℝ) :
    Summable (fun n => X (n-k)*r) ∧
    ∑' n, X (n-k)*r = (∑' n, X n)*r := by
  have he : HasSum (fun n => X (n-k)*r) ((∑' n, X n)*r) := by
    simpa only [Function.comp_def,Equiv.coe_addRight,sub_eq_add_neg] using
      (Equiv.addRight (-k)).hasSum_iff.mpr (h.hasSum.mul_right r)
  exact ⟨he.summable,he.tsum_eq⟩

end GsqgSingular.PacketBudget
