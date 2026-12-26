/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialInitialLift
public import GsqgSingular.GlobalEnergyFinite

@[expose] public section

/-! # Periodic derivative estimates with the physical width -/

noncomputable section
open Set Real
open scoped ContDiff
namespace GsqgSingular.TrialInitial
open StripMollify StripMap GlobalEnergy

variable {δ R ε : ℝ} {W : Field} {m : ℕ} {C : ℕ → ℝ}

/-- Finite-order version of the coordinate comparison. Each step costs
exactly the physical width. -/
theorem scaled_bound {f : Field} (hδ : 0 < δ) (u : Word)
    (hf : FinReg u.length f) (x : Point) :
    |jet δ u f x| ≤ δ^u.length * ‖iteratedFDeriv ℝ u.length f x‖ := by
  induction u using List.reverseRecOn generalizing f with
  | nil => simp [jet]
  | append_singleton v i ih =>
    rw [List.length_append, List.length_singleton] at hf
    rw [jet_snoc, List.length_append, List.length_singleton]
    refine (ih (hf.step_reg δ i)).trans ?_
    have hn : ‖δ • axis i‖ = δ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
      cases i <;> simp [axis, Prod.norm_def]
    have hb := norm_iteratedFDeriv_clm_apply_const (n := v.length) (x := x)
      (c := δ • axis i) (hf.1.fderiv_right (m := v.length) (by simp)).contDiffAt le_rfl
    rw [norm_iteratedFDeriv_fderiv, hn] at hb
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (pow_nonneg hδ.le _)

def Bounded (m : ℕ) (W : Field) (C : ℕ → ℝ) : Prop :=
  ContDiff ℝ m W ∧ ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i W x‖ ≤ C i

theorem Bounded.mono {k : ℕ} (h : Bounded m W C) (hk : k ≤ m) : Bounded k W C :=
  ⟨h.1.of_le (by exact_mod_cast hk),fun i hi => h.2 i (hi.trans hk)⟩

theorem lift_reg (a : Fit R ε δ) (h : Slice W) (hs : ContDiff ℝ m W) :
    FinReg m (lift R δ W) :=
  ⟨periodize_smooth one_pi (a.raw_support h) (raw_reg hs R δ),
    periodize_periodic one_pi (a.raw_support h)⟩

theorem lift_sup (a : Fit R ε δ) (h : Slice W) (hs : Bounded m W C)
    {A : ℝ} (hA : ∀ k ≤ m, uniformBound C k ≤ A) :
    SupBound δ m (lift R δ W) A := by
  intro u hu x
  have hb := hs.mono hu
  refine (scaled_bound a.width u (lift_reg a h hb.1) x).trans ?_
  rw [lift,periodize_derivatives one_pi (a.raw_support h)]
  exact (raw_bound hb.1 a.long a.width hb.2 _).trans (hA _ hu)

theorem pack_uniform (a : Fit R ε δ) (h : Slice W) (hs : Bounded m W C) (z : Point) :
    δ^m * ‖iteratedFDeriv ℝ m (pack a h).val z‖ ≤ uniformBound C m := by
  change δ^m * ‖iteratedFDeriv ℝ m (periodize (initial R ε δ W)) z‖ ≤ _
  rw [periodize_derivatives one_pi (a.smooth_support h)]
  exact initial_uniform_bound h hs.1 a.long a.width a.radius hs.2 m le_rfl _

theorem pack_fixed (a : Fit R ε δ) (h : Slice W) (k : ℕ) (z : Point) :
    δ^k * ‖iteratedFDeriv ℝ k (pack a h).val z‖ ≤ fixedBound k ε := by
  change δ^k * ‖iteratedFDeriv ℝ k (periodize (initial R ε δ W)) z‖ ≤ _
  rw [periodize_derivatives one_pi (a.smooth_support h)]
  exact initial_fixed_bound h R a.width a.radius k _

theorem diff_support (a : Fit R ε δ) (h : Slice W) :
    ∀ x, (initial R ε δ W - raw R δ W) x ≠ 0 → ‖x‖ ≤ 1 := by
  intro x hx
  by_cases hs : initial R ε δ W x = 0
  · apply a.raw_support h x
    intro hr
    exact hx (by rw [Pi.sub_apply,hs,hr,sub_self])
  exact a.smooth_support h x hs

theorem pack_error (a : Fit R ε δ) (h : Slice W) (hs : Bounded (m+1) W C)
    {A : ℝ} (hA : ∀ k ≤ m, uniformBound C (k+1) * ε ≤ A) :
    SupBound δ m ((pack a h).val - lift R δ W) A := by
  have hg := lift_reg a h hs.1
  intro u hu x
  have hreg := (FinReg.of_smooth (pack a h).regular u.length).sub (hg.mono (by omega))
  refine (scaled_bound a.width u hreg x).trans ?_
  have he : (pack a h).val - lift R δ W = periodize (initial R ε δ W - raw R δ W) := rfl
  rw [he,periodize_derivatives one_pi (diff_support a h)]
  have hb := hs.mono (Nat.succ_le_succ hu)
  exact (initial_raw_error h hb.1 a.long a.width a.radius hb.2 _).trans (hA _ hu)

end GsqgSingular.TrialInitial
