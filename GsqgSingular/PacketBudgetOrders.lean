/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetOrderSum
public import GsqgSingular.PacketBudgetPhysical

@[expose] public section

/-!
# Ordered words in a common family of physical graph modes

Only the unshifted input norm is charged to the carrier. The
factor measuring the number of vertical derivative distributions
is polynomial in the arity and stays outside the smallness condition.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory Finset
open GraphKernel (Tuple)

variable {I : Type*} {m a : ℕ} {K ρ d Ω R u W : ℝ}
    {G : Grid} {C : ℤ → ℂ} {Y : I → ℝ}

abbrev restrictModes (T : Tuple I m) {β : Type*} (v : β → I) : Tuple β m :=
  ⟨T.α,T.c,T.ε,T.ω,T.Q,T.χ,T.q,T.k ∘ v,T.u ∘ v,
   T.ha,T.hb,T.hc,T.small,T.upper,T.scale,T.order,T.cutoff,T.bound,T.weight⟩

def mainFactor (T : Tuple I m) (Ω : ℝ) :=
  Ω^m * T.ω * (m+1:ℝ) * T.c * T.Q * ∫ z, GraphKernel.majorant T.α z ∂GraphKernel.strip

def chargedInput (T : Tuple I m) (a : ℕ) (K ρ Ω : ℝ) (i : I) :=
  8 * Ω * multiplier a K ρ (T.k i) * A T.ω (T.k i) (T.u i)

theorem charged_nonneg (T : Tuple I m) (a : ℕ) (K ρ : ℝ) (hΩ : 1 ≤ Ω) (i : I) :
    0 ≤ chargedInput T a K ρ Ω i := by
  unfold chargedInput
  exact mul_nonneg (mul_nonneg (by positivity) (mult_pos _ _ _ _).le) (A_nonneg T.scale _ _)

theorem mainFactor_nonneg (T : Tuple I m) (hΩ : 1 ≤ Ω) : 0 ≤ mainFactor T Ω := by
  have hi : 0 ≤ ∫ z, GraphKernel.majorant T.α z ∂GraphKernel.strip :=
    integral_nonneg (GraphKernel.majorant_nonneg _)
  have hω := T.scale
  have hc := T.hc
  have hQ := T.profile.nonneg
  unfold mainFactor
  positivity

theorem scale_factor {β : Type*} [Fintype β] (T : Tuple β m)
    (hΩ : 1 ≤ Ω) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hd : 1 ≤ d) (a : ℕ) :
    tupleScale T a K ρ Ω d ≤ d * mainFactor T Ω *
      ((Fintype.card β:ℝ)+1)^m * ∏ i, chargedInput T a K ρ Ω i := by
  have hω := T.scale
  have h₀ := tupleBase_nonneg T
  have hh := multiplier_sum hK hρ a T.k univ
  unfold tupleScale
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
      (by positivity)) h₀).trans_eq ?_
  unfold chargedInput tupleBase mainFactor
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,mul_pow,pow_add]
  ring

theorem word_factor (T : Tuple I m) (hΩ : 1 ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hd : 1 ≤ d)
    (hR : mainFactor T Ω ≤ R) (hu : 0 < u) (hu₀ : u ≤ W)
    (hY : ∀ i, 0 ≤ Y i) (ht : ∀ i, chargedInput T a K ρ Ω i ≤ u * Y i)
    (w : ModeWord I) :
    u⁻¹ * tupleScale (restrictModes T w.2) a K ρ Ω d ≤
      d * R * orderCharge m W Y w := by
  have h₀ := mainFactor_nonneg T hΩ
  have h₁ := h₀.trans hR
  have h₂ := zero_le_one.trans hd
  have h₃ := scale_factor (restrictModes T w.2) hΩ hK hρ hd a
  have h₄ : (∏ i, chargedInput T a K ρ Ω (w.2 i)) ≤ u * W^w.1 * ∏ i, Y (w.2 i) := by
    refine (prod_le_prod₀ (fun _ _ => charged_nonneg T a K ρ hΩ _)
      (fun i _ => ht (w.2 i))).trans ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_succ',mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hu.le hu₀ _) (prod_nonneg fun _ _ => hY _)) hu.le
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at h₃
  refine (mul_le_mul_of_nonneg_left h₃ (inv_pos.mpr hu).le).trans ?_
  have h₅ := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR h₂)
      (by positivity : 0 ≤ ((w.1:ℝ)+2)^m)) h₄
    (prod_nonneg fun i _ => charged_nonneg T a K ρ hΩ (w.2 i)) (by positivity)
  refine (mul_le_mul_of_nonneg_left h₅ (inv_pos.mpr hu).le).trans_eq ?_
  unfold orderCharge
  field_simp

def wordPitch (k : I → ℤ) (w : ModeWord I) := ∑ i, k (w.2 i)

def commPitch (k : I → ℤ) (z : ShiftWord I) := totalShift (wordPitch k z.1) z.2

def commTerm (T : Tuple I m) (G : Grid) (C : ℤ → ℂ) (j : I → ℕ) (u : ℝ)
    (z : ShiftWord I) : Jet (domain T.ε) m :=
  ((u⁻¹ : ℝ) : ℂ) • tupleDifference (restrictModes T z.1.2) G C (j ∘ z.1.2) z.2

theorem word_pitch (T : Tuple I m) (k : I → ℤ) (hk : ∀ i, T.k i = G.freq (k i))
    (w : ModeWord I) : ∑ i, (restrictModes T w.2).k i = G.freq (wordPitch k w) := by
  simp only [wordPitch,G.freq_sum,Function.comp_apply,hk]

theorem commTerm_bound (T : Tuple I m) (hΩ : 1 ≤ Ω) (h : T.ω ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hd : 1 ≤ d)
    (hχ : ∀ r, T.χ r ≠ 0 → |r| ≤ d)
    (hR : mainFactor T Ω ≤ R) (hu : 0 < u) (hu₀ : u ≤ W)
    (hY : ∀ i, 0 ≤ Y i) (ht : ∀ i, chargedInput T a K ρ Ω i ≤ u * Y i)
    (k : I → ℤ) (hk : ∀ i, T.k i = G.freq (k i)) (j : I → ℕ) (C : ℤ → ℂ) (z : ShiftWord I) :
    gridWeight G a K ρ (commPitch k z) *
        A T.ω (G.freq (commPitch k z)) (commTerm T G C j u z) ≤
      commCharge G (a+m+1) m K ρ C j W (d*R) Y z := by
  let U := restrictModes T z.1.2
  have he : G.freq (commPitch k z) = (∑ i, U.k i) + ∑ i, jointShift G z.2 i := by
    rw [commPitch,totalShift,G.freq_add,G.freq_sum,← word_pitch T k hk z.1]
    rfl
  have h₁ := tupleCost_le U hΩ h hK hρ hd hχ G a C (j ∘ z.1.2) z.2
  have h₂ := word_factor T hΩ hK hρ hd hR hu hu₀ hY ht z.1
  unfold gridWeight commTerm
  rw [he,A_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hu).le,
    mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr hu).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (mul_nonneg
    (sum_nonneg fun _ _ => abs_nonneg _)
    (prod_nonneg fun _ _ => windowCost_nonneg _ _ _ _ _ _))

end GsqgSingular.PacketBudget
