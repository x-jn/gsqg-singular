/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierAnalytic

@[expose] public section

/-!
# The full Fourier mass at detuning scale

All vertical orders and horizontal polynomial weights use the same
smallness threshold. This controls the coefficients even before the
degree is cut off. We can then estimate the error for an arbitrary
positive truncation order q, which may differ from the carrier degree p.
-/

noncomputable section
namespace GsqgSingular.Carrier
open Finset Filter Horizontal Horizontal.VerticalJet GraphKernel PacketBudget

variable {p a m : ℕ} {α ε ω μ Ω ρ Q B r L : ℝ} {φ : ℝ → ℝ}
    {Z : Coeff} {R : coefficientData}

theorem marked_nonneg (H : Region α ε ω φ) (hZ : ∀ j k, Regular ε (Z j k))
    (hB : 0 ≤ B) (j : ℕ) :
    0 ≤ weighted B (formNorm ε ρ a m (form α ε ω φ p Z)) j :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    mul_nonneg (spatial_nonneg ..)
      ((H.form_regular (fun i _ l => hZ i l)).size_nonneg H.small H.upper))

theorem marked_le (H : Region α ε ω φ) (hZ : ∀ j k, Regular ε (Z j k))
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (a m p j : ℕ) :
    weighted B (formNorm ε ρ a m (form α ε ω φ p Z)) j ≤
      weighted (B*Real.exp ρ) (column (wordMass p (normWord α ε ω φ Z a (m+1)))) j := by
  unfold weighted
  have hm := formNorm_mono (ρ := ρ) H
    (Z := form α ε ω φ p Z) (fun _ _ => H.form_regular (fun i _ l => hZ i l))
    (Nat.le_succ m) a j
  refine (mul_le_mul_of_nonneg_left (hm.trans (norm_shell H hZ hρ p a (m+1) j))
    (by positivity : 0 ≤ (1+(j:ℝ))*B^j)).trans_eq ?_
  rw [mul_pow]
  ring

theorem marked_mass (H : Region α ε ω φ) (hω : ω ≤ Ω)
    (hZ : ∀ j k, Regular ε (Z j k)) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hμ : 0 < μ) (hu : μ ≤ 1)
    (hR : ∀ b, ∀ z ∈ pairs p, 0 ≤ R b z)
    (hs : waveRadius p (B*Real.exp ρ) Ω R * μ ≤ 1/2)
    (hc : Controlled p ε μ Z R)
    (a : ℕ) (hq : ProfileJet ε (m+1) (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q) :
    let g := weighted B (formNorm ε ρ a m (form α ε ω φ p Z))
    Summable (fun j => μ^j * g j) ∧
    ∑' j, μ^j * g j ≤ waveConstant p a m α Ω Q ρ B R * μ^2 := by
  intro g
  let D := B*Real.exp ρ
  let t := highFactor p D Ω R m
  let d := H.data (Nat.succ_pos m) hq
  have hD : 0 ≤ D := by unfold D; positivity
  have ht : 1 ≤ t := one_le_high p D Ω R m
  choose u hval using fun z : ℕ × ℤ => hZ z.1 z.2 (m+1)
  have hv (z) (_ : z ∈ pairs p) : value 0 (u z) = Z z.1 z.2 := hval z
  have hsmall := wave_input H hω hD hR hμ hu hc hv
  have hT : 0 ≤ waveRadius p D Ω R :=
    firstRadius_nonneg hD (lifted_nonneg Ω hR 0)
  have hC : 0 ≤ (1+(p:ℝ))^a * tameConstant d t :=
    mul_nonneg (by positivity) (tameConstant_nonneg d ht)
  have h₀ : ∀ n ≥ 2, ∀ v ∈ tuples p n, 0 ≤ normWord α ε ω φ Z a (m+1) n v :=
    fun n hn v _ => normWord_nonneg H hZ a (m+1) n hn v
  obtain ⟨h₁,h₂⟩ := regroup hμ.le hD hC hT hs (wordMass_nonneg h₀) (wordMass_support p _)
    (word_row_bound hμ.le hD hC (fun z _ => mixed_nonneg (Nat.succ_pos m) ht H.scale u z)
      (normWord_bound H (Nat.succ_pos m) hq ht hv a) hsmall)
  have he : tameConstant d t = kernelScale α (m+1) Q * t^(m+1) := by
    simp only [tameConstant,d,Region.data,kernelScale]
    exact mul_right_comm _ _ _
  rw [he] at h₂
  have h₃ (j) := mul_le_mul_of_nonneg_left (marked_le H hZ hB hρ a m p j)
    (pow_nonneg hμ.le j)
  have hg : Summable (fun j => μ^j * g j) := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (pow_nonneg hμ.le j) (marked_nonneg H hZ hB j)) h₃ h₁
  exact ⟨hg,(hg.tsum_le_tsum h₃ h₁).trans h₂⟩

theorem marked_arbitrary (H : Region α ε ω φ) (hω : ω ≤ Ω)
    (hZ : ∀ j k, Regular ε (Z j k)) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hμ : 0 < μ) (hu : μ ≤ 1)
    (hR : ∀ b, ∀ z ∈ pairs p, 0 ≤ R b z)
    (hs : waveRadius p (B*Real.exp ρ) Ω R * μ ≤ 1/2)
    (hc : Controlled p ε μ Z R)
    (a : ℕ) (hq : ProfileJet ε (m+1) (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    {q : ℕ} (hq' : 1 ≤ q) (hr : 0 ≤ r) (hr' : r ≤ μ) :
    let g := remainderMass q ε ρ B r a m (form α ε ω φ p Z)
    Summable g ∧
    ∑' i, g i ≤ waveConstant p a m α Ω Q ρ B R * r^2 * (r/μ)^(q-1) := by
  obtain ⟨h₁,h₂⟩ := marked_mass H hω hZ hB hρ hμ hu hR hs hc a hq
  exact absolute_tail hq' hμ hr le_rfl ((div_le_one hμ).mpr hr')
    (waveConstant_nonneg H.ha H.hb (hq.profile (Nat.zero_le _)).nonneg _ _ _ _ _ _ _)
    (marked_nonneg H hZ hB) h₁ h₂

/-- One threshold works for every order q of the Taylor polynomial of
the potential and all space derivatives, with the carrier degree fixed. -/
theorem masses {R₀ c : ℝ} {h : Band.Bump ε φ} {C₂ C₁ CQ : ℕ → ℕ → ℝ}
    (hR : ∀ b, ∀ z ∈ pairs p, 0 ≤ R b z)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) :
    ∃ C : ℕ → ℕ → ℝ, ∀ᶠ L : ℝ in atTop,
    ∀ ω f Z, WaveAt α ε R₀ ρ B L Ω c φ h p R C₂ C₁ CQ ω f Z →
    ∀ a m, ∀ q ≥ 1, ∀ r ∈ Set.Icc (0:ℝ) (L^(-40:ℝ)),
      let g := remainderMass q ε ρ B r a m (form α ε ω φ p Z)
      Summable g ∧ ∑' i, g i ≤ C a m * r^2 * (r/L^(-40:ℝ))^(q-1) := by
  choose Q hq using fun m : ℕ => signed_profileJet h (m+1)
  refine ⟨fun a m => waveConstant p a m α Ω (Q m) ρ B R,?_⟩
  filter_upwards [PacketBudget.threshold (waveRadius p (B*Real.exp ρ) Ω R)]
    with L hL ω f Z w a m q hp r hr
  obtain ⟨H,_,hω,_,_,_,_,_,_,s,hc,_⟩ := w
  have hμ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL.1) (-40:ℝ)
  have hu : L^(-40:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL.1 (by norm_num)
  exact marked_arbitrary H hω s.regular hB hρ hμ hu hR hL.2 hc a (hq m) hp hr.1 hr.2

end GsqgSingular.Carrier
