/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierFamily
public import GsqgSingular.PacketBudgetSolve
public import GsqgSingular.PacketBudgetTail

@[expose] public section

/-!
# Closing the amplitude recursion

All envelopes below are independent of the small parameter and the
selected frequency. The analytic input is the pointwise inverse
at vertical order b+1, with the same input and output order.
-/

noncomputable section
namespace GsqgSingular.Carrier

open MeasureTheory GraphKernel Hyperplane PacketBudget
open Band (Scales density)

variable {α ε ω μ R Ω : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {p : ℕ} {Z : Coeff}
    {Q A C : ℕ → ℝ}

/-- The finite table of constants before choosing μ. -/
def budget (p : ℕ) (Ω α : ℝ) (Q A C : ℕ → ℝ) : coefficientData :=
  solvedCost p Ω α Q (fun b _ => C (b+1)) (fun b _ => A (b+1)) (fun b _ => b)

def Controlled (p : ℕ) (ε μ : ℝ) (Z : Coeff) (D : coefficientData) : Prop :=
  ∀ b, ∀ z ∈ pairs p,
    amplitudeSize ε Z (b+1) z ≤ D b z * μ⁻¹^spent z.1 z.2

theorem harmonic_inverse_loss (μ : ℝ) (k : ℤ) :
    harmonicWeight μ k = μ⁻¹ ^ inverseLoss k := by
  have he : |(k:ℝ)| = 1 ↔ |k| = 1 := by norm_cast
  unfold harmonicWeight inverseLoss
  by_cases hk : |k| = 1 <;> simp [he,hk,inv_pow]

theorem budget_nonneg (ha : 1 < α) (hb : α < 2)
    (hq : ∀ b, ProfileJet ε (b+1) (fun t => (GraphLevel.signedDensity φ t:ℂ)) (Q b))
    (hC : ∀ m, 0 ≤ A m ∧ 0 < C m) :
    ∀ b, ∀ z ∈ pairs p, 0 ≤ budget p Ω α Q A C b z :=
  solved_nonneg ha hb (fun b => ((hq b).profile (Nat.zero_le _)).nonneg)
    (fun b _ _ => (hC (b+1)).2.le) (fun b _ _ => (hC (b+1)).1) (fun b _ => b)

theorem Solution.controlled (s : Solution α ε ω μ φ f p Z)
    (H : Region α ε ω φ) (hω : ω ≤ Ω) (hμ : 0 < μ) (hu : μ ≤ 1)
    (hq : ∀ b, ProfileJet ε (b+1) (fun t => (GraphLevel.signedDensity φ t:ℂ)) (Q b))
    (hC : ∀ m, 0 ≤ A m ∧ 0 < C m)
    (hseed : ∀ m k, size ε m (seed ε f k) ≤ A m)
    (hI : InverseBound α ε ω μ φ C) :
    Controlled p ε μ Z (budget p Ω α Q A C) := by
  intro b
  apply solved_bound (K := fun m _ => C (m+1)) (base := fun m _ => A (m+1))
    (next := fun m _ => m) H hω hq (fun m _ _ => (hC _).2.le)
    (fun m _ _ => (hC _).1) hμ hu s.regular _ _ b
  · intro m z _ hz
    rw [amplitudeSize,hz,s.first]
    exact hseed _ _
  · intro m z hz hj
    have hu := mem_pairs.mp hz
    have he := s.equation z.1 (Finset.mem_Icc.mpr ⟨hu.1,hu.2.1⟩) z.2
    refine (hI z.1 hj z.2 _ _ (s.potential H z.1 z.2) (s.regular _ _) he (m+1)).trans_eq ?_
    rw [harmonic_inverse_loss,mul_comm (C (m+1)),mul_assoc]
    rfl

theorem controlled_family (s : Scales (α-1) R ε) (h : Band.Bump ε φ) (hp : 1 ≤ p) :
    ∃ (μ₀ Ω c : ℝ) (D : coefficientData), 0 < μ₀ ∧ 0 < Ω ∧ 0 < c ∧
      (∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) ∧
      ∀ μ ∈ Set.Ioo (0:ℝ) μ₀, ∃ (ω : ℝ) (f : ℝ → ℂ) (Z : Coeff),
        Region α ε ω φ ∧ 0 < ω ∧ ω ≤ Ω ∧ μ ≤ 1 ∧
        Band.SmoothWave ε φ (α-1) ω μ f ∧ Resolves α ε ω μ φ ∧
        Solution α ε ω μ φ f p Z ∧ Controlled p ε μ Z D ∧
        (∀ z ∈ Band.I ε, c ≤ (f z).re) ∧
        (letI := h.probability
         Tuned (density φ) (α-1) R μ ω ∧ Band.tauSq (density φ) (α-1) ω 0 = μ^2 ∧
           Band.sigma (density φ) (α-1) ω 0 = ω*μ) := by
  have hprob := h.probability
  obtain ⟨c,μ₀,A,C,hc,hμ₀,hC,hs⟩ := family s h
  choose Q hq using fun b : ℕ => signed_profileJet h (b+1)
  let Ω := Band.kc (density φ) (α-1) 0
  have hΩ : 0 < Ω := Band.kc_pos s h.profile le_rfl (Band.Bstar_pos s h.profile)
  have ha : 1 < α := by linarith [s.exponent.1]
  have hb : α < 2 := by linarith [s.exponent.2]
  refine ⟨μ₀,Ω,c,budget p Ω α Q A C,hμ₀,hΩ,hc,budget_nonneg ha hb hq hC,?_⟩
  intro μ hμ
  obtain ⟨ω,f,H,hω,hu,ht,hf,hpos,hseed,hr,hI,hZ⟩ := hs μ hμ
  have hu' : ω ≤ Ω := ht.1.upper
  obtain ⟨Z,hZ,_⟩ := hZ p hp
  exact ⟨ω,f,Z,H,hω,hu',hu,hf,hr,hZ,hZ.controlled H hu' hμ.1 hu hq hC hseed hI,hpos,ht⟩

variable {D : coefficientData} {a m : ℕ}

/-- The same envelope controls order zero by monotonicity. -/
theorem Controlled.at_order (h : Controlled p ε μ Z D) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hZ : ∀ j k, Regular ε (Z j k)) (m : ℕ) (z) (hz : z ∈ pairs p) :
    size ε m (Z z.1 z.2) ≤ D m z * μ⁻¹^spent z.1 z.2 :=
  (size_mono h₀ hε (hZ _ _) (Nat.le_succ m)).trans (h m z hz)

theorem Controlled.split (h : Controlled p ε μ Z D) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hZ : ∀ j k, Regular ε (Z j k)) (hμ : 0 < μ) (hu : μ ≤ 1)
    (hD : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) (m : ℕ) (z) (hz : z ∈ pairs p) :
    size ε m (Z z.1 z.2) ≤ D m z * μ⁻¹^(z.1-1) ∧
      (2 ≤ |z.2| → size ε m (Z z.1 z.2) ≤ D m z * μ⁻¹^(z.1-2)) := by
  have h₁ := h.at_order h₀ hε hZ m z hz
  have h₂ := split_power (j := z.1) (k := z.2) hμ hu
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left h₂.1 (hD _ _ hz)),
    fun hk => h₁.trans_eq (congrArg (D m z * ·) (h₂.2 hk))⟩

end GsqgSingular.Carrier
