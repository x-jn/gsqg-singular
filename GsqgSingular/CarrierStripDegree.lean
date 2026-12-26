/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripShell
public import GsqgSingular.CarrierStripRemainderWeight
public import GsqgSingular.CarrierActual

@[expose] public section

/-!
# Summable displacement and potential shells with degree costs

A factor B^j at degree j pays for localization by η^j. The quadratic
time weight is applied before summing the individual shells.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open PacketBudget Filter
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {α ε ω μ Ω ρ L Q B r₀ C : ℝ} {m p j : ℕ} {ν : Measure ℝ} {V : Weights T}
    {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ} {D : coefficientData} {r : C(T, ℝ)}

def markedMass (B : ℝ) (V : Weights T) (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (r : C(T, ℝ)) (i : ℕ) :=
  let j := i+(p+1)
  (1+(j:ℝ)) * B^j * ‖omitted V hν m s H r i‖

theorem markedMass_nonneg (hB : 0 ≤ B) (V : Weights T) (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (r : C(T, ℝ)) (i : ℕ) :
    0 ≤ markedMass B V hν m s H r i := by unfold markedMass; dsimp only; positivity


theorem priced_degree (hν : Integers ν) (m : ℕ) {j : ℕ}
    (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hω : ∀ t, V.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, V.ρ t ≤ ρ)
    (hB : 0 ≤ B) (hr₀ : 0 < r₀) (hw : ∀ t, |r t|^2 ≤ V.w t)
    (hr : ∀ t, |r t| ≤ r₀) (hj : 2 ≤ j) :
    (1+(j:ℝ)) * B^j * ‖shellWave V hν m hZ r j‖ ≤ (1+Ω)^m * (r₀^2)⁻¹ *
      (r₀^j * weighted B (formNorm ε ρ m m Z) j) := by
  have ha := norm_shellWave hν m hZ h₀ hε hω hΩ hρ (by positivity)
    (quadratic_envelope hr₀ hr hw j hj)
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (1+(j:ℝ)) * B^j)).trans_eq ?_
  unfold weighted
  ring

theorem marked_sum (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (hp : 1 ≤ p)
    (hω : ∀ t, V.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, V.ρ t ≤ ρ)
    (hB : 0 ≤ B) (hr₀ : 0 < r₀) (hw : ∀ t, |r t|^2 ≤ V.w t)
    (hr : ∀ t, |r t| ≤ r₀)
    (hs : Summable (remainderMass p ε ρ B r₀ m m (form α ε ω φ p Z)))
    (hu : ∑' i, remainderMass p ε ρ B r₀ m m (form α ε ω φ p Z) i ≤ C * r₀^2) :
    Summable (markedMass B V hν m s H r) ∧
      ∑' i, markedMass B V hν m s H r i ≤ (1+Ω)^m * C := by
  let a := remainderMass p ε ρ B r₀ m m (form α ε ω φ p Z)
  have hb (i : ℕ) : markedMass B V hν m s H r i ≤ (1+Ω)^m * (r₀^2)⁻¹ * a i :=
    priced_degree hν m (s.potential H) H.small H.upper hω hΩ hρ hB hr₀ hw hr
      (by omega : 2 ≤ i+(p+1))
  have hsum := hs.mul_left ((1+Ω)^m * (r₀^2)⁻¹)
  have hi := Summable.of_nonneg_of_le (markedMass_nonneg hB V hν m s H r) hb hsum
  refine ⟨hi,(hi.tsum_le_tsum hb hsum).trans ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  rw [mul_assoc,mul_left_comm ((r₀^2)⁻¹),inv_mul_cancel₀ (by positivity),mul_one]


theorem quadratic_member (hν : Integers ν) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hV : ∀ t, V.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, V.ρ t ≤ ρ)
    (hB : 0 < B) (hw : ∀ t, |r t|^2 ≤ V.w t) (hr : ∀ t, |r t| ≤ B)
    (hj : j ∈ Finset.Icc 2 p) :
    ‖shellWave V hν m hZ r j‖ * B^2 ≤
      (1+Ω)^m * finiteCost 2 p (1*B) (formNorm ε ρ m m Z) := by
  have ha := norm_shellWave hν m hZ h₀ hε hV hΩ hρ (by positivity)
    (quadratic_envelope hB hr hw j (Finset.mem_Icc.mp hj).1)
  refine (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans ?_
  rw [one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (price_one hZ h₀ hε hB.le hj)
    (by positivity : 0 ≤ (1+Ω)^m))
  field_simp; exact le_rfl

section
variable (hν : Integers ν) (m : ℕ) (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z)
    (H : Region α ε ω φ) (res : Resolves α ε ω (L^(-40:ℝ)) φ)
    (hΩ : ω ≤ Ω) (hL : 1 ≤ L)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) (hc : Entries p ε (L^(-40:ℝ)) Z D)
    (hV : ∀ t, V.ω t ≤ Ω) (hρ : ∀ t, V.ρ t ≤ ρ)
    (hw : ∀ t, |r t|^2 ≤ V.w t) (hr : ∀ t, |r t| ≤ L^(-78:ℝ))
    (hj : j ∈ Finset.Icc 2 p)

include H res hΩ hL hd hc hV hρ hw hr hj

theorem degree_wave :
    ‖shellWave V hν m s.regular r j‖ ≤ tailCost Ω ρ p D m * L^2 := by
  have h₀ := (scale_budget hL).2.1
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h₀)
  exact (quadratic_member hν m s.regular H.small H.upper hV (H.scale.trans hΩ) hρ h₀ hw hr hj).trans
    (member_series m s H res hΩ hL hd hc ρ)


theorem degree_pair (hω : 0 < ω)
    (hq : GraphKernel.ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q) :
    ‖shellWave V hν m (s.bundle_regular H) r j‖ +
        L^(-40:ℝ) * ‖shellWave V hν m (s.prim_regular H) r j‖ ≤
      primitiveCharge p α Ω Q ρ D m := by
  have hΩ₀ := hω.le.trans hΩ
  obtain ⟨hμ,h₀,hm,_⟩ := scale_budget hL
  have hu : L^(-40:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hb := s.primitive_tail H res hω hΩ hμ hu hd hc hq ρ m zero_le_one h₀.le hm
  have hx := quadratic_member hν m (s.bundle_regular H) H.small H.upper hV hΩ₀ hρ h₀ hw hr hj
  have hy := quadratic_member hν m (s.prim_regular H) H.small H.upper hV hΩ₀ hρ h₀ hw hr hj
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h₀)
  rw [add_mul,mul_assoc (L^(-40:ℝ))]
  refine (add_le_add hx (mul_le_mul_of_nonneg_left hy hμ.le)).trans ?_
  rw [mul_left_comm (L^(-40:ℝ)),← mul_add,← finiteCost_add_mul,primitiveCharge,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem degree_primitive (hω : 0 < ω)
    (hq : GraphKernel.ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q) :
    ‖shellWave V hν m (s.prim_regular H) r j‖ ≤
      primitiveCharge p α Ω Q ρ D m * L^40 := by
  have h := degree_pair hν m s H res hΩ hL hd hc hV hρ hw hr hj hω hq
  have hb := (le_add_of_nonneg_left (norm_nonneg _)).trans h
  have he : L^(-40:ℝ) = ((L:ℝ)^40)⁻¹ := by
    rw [Real.rpow_neg (zero_le_one.trans hL),show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  refine ((le_div_iff₀' (scale_budget hL).1).mpr hb).trans_eq ?_
  rw [div_eq_mul_inv,he,inv_inv]

end


theorem uniform_marked (α Ω : ℝ) (b : Band.Bump ε φ) (m : ℕ) (hp : 1 ≤ p)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {ω : ℝ} {f : ℝ → ℂ} {Z : Coeff}
        (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ),
      Entries p ε (L^(-40:ℝ)) Z D → ω ≤ Ω →
      ∀ {U : Type*} [TopologicalSpace U] [CompactSpace U] {σ : Measure ℝ} (hσ : Integers σ)
        (V : Weights U) (r : C(U, ℝ)),
        (∀ t, V.ω t ≤ 1) → (∀ t, V.ρ t ≤ Ω) →
        (∀ t, |r t|^2 ≤ V.w t) → (∀ t, |r t| ≤ L^(-78:ℝ)) →
        Summable (markedMass B V hσ m s H r) ∧
          ∑' i, markedMass B V hσ m s H r i ≤ C * (1/L^38)^(p-1) := by
  obtain ⟨Q,hq⟩ := GraphKernel.signed_profileJet b (m+1)
  refine ⟨2^m * waveConstant p m m α Ω Q Ω B D,?_⟩
  filter_upwards [wave_threshold p (B*Real.exp Ω) Ω D] with L hL
  intro ω f Z s H hsize hω U _ _ σ hσ V r hV hρ hw hr
  have h₀ := (scale_budget hL.1).2.1
  obtain ⟨hi,he,hf⟩ := marked_defect H hω s.regular hB (H.scale.trans hω)
    hp hL.1 hd hL.2 hsize m hq h₀.le le_rfl
  have hu := he.trans hf
  rw [mul_right_comm _ ((L^(-78:ℝ))^2),loss_eq (zero_lt_one.trans_le hL.1)] at hu
  obtain ⟨ha,hb⟩ := marked_sum hσ m s H hp hV zero_le_one hρ hB h₀ hw hr hi hu
  exact ⟨ha,by rwa [one_add_one_eq_two,← mul_assoc] at hb⟩

end GsqgSingular.Carrier.Lift
