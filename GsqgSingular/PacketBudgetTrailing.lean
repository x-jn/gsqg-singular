/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSelect

@[expose] public section

/-!
# Extraction after the first linear mode has been set aside

The estimate has the same constant as the all-order estimate.
Only one ordered word for each fundamental harmonic is omitted.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphKernel (Tuple ProfileJet)

variable {S : Type*} [Nonempty S] {p a m : ℕ} {α ε ω Ω Q K ρ B W μ d Δ : ℝ}
    {φ χ η : ℝ → ℝ} {Z : Carrier.Coeff} {D : coefficientData}
    {G : Grid} {C : ℤ → ℂ} {σ r : S → ℝ}

set_option maxHeartbeats 750000 in
theorem trailing_extract (hp : 1 ≤ p) (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hz : ∀ j, Z j 0 = 0)
    (hreal : ∀ b x y, (Carrier.displacement p Z b (x,y) : ℂ) =
      Carrier.polynomial p Z b x y)
    (hm : 0 < m) (hQ : ProfileJet ε m (fun y => (GraphLevel.signedDensity φ y:ℂ)) Q)
    (hχ : Measurable χ) (hχb : ∀ s, |χ s| ≤ 1)
    (hχ₀ : ∀ s, |s| ≤ 1/2 → χ s = 1) (hχ₁ : ∀ s, χ s ≠ 0 → |s| ≤ 1)
    (hΩ : 1 ≤ Ω) (hσ : ∀ t, 0 ≤ σ t) (h : ∀ t, σ t ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΔ : 1 ≤ Δ) (hd : 8 ≤ d)
    (hc : Summable (windowCost G (a+m+1) K ρ C))
    (hb : ∑' k, windowCost G (a+m+1) K ρ C k ≤ B)
    (hc' : Summable (windowCost G (a+m+1) K ρ (freqWindow G C)))
    (hb' : ∑' k, windowCost G (a+m+1) K ρ (freqWindow G C) k ≤ B/Δ)
    (hη : expansion G C = fun x => (η x:ℂ))
    (hD : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) (hsize : Carrier.Controlled p ε μ Z D)
    (hμ : 0 < μ) (hμ₀ : μ ≤ 1) (hr : ∀ t, 0 < r t) (hu : ∀ t, r t ≤ μ)
    (hu₀ : ∀ t, r t ≤ W) (hs : W * packetMass p a m ρ Ω B D ≤ 1/8) :
    UniformError G a m K ρ ε σ r (fun s b => trailingError χ d α φ s Z p b η)
      (d/Δ * (Ω^(m+1)*kernelScale α m Q*2^m*packetMass p a m ρ Ω B D*markedMoment m)) := by
  let T := fun t => packetTable H hZ hm hQ hχ hχb d p (hσ t) (r t)
  have h₁ (t) := packet_base H hZ hm hQ hχ hχb d p (hσ t) (r t) hΩ (h t)
  have h₂ (t) := packet_input H hZ hm hQ hχ hχb d (hσ t) hΩ (h t) hρ a K
    hD hsize hμ hμ₀ (hr t).le (hu t)
  have h₃ (t) := packet_pitch H hZ hm hQ hχ hχb d p (hσ t) (r t) G
  have h₄ (t) := packet_real H hZ hm hQ hχ hχb d p (hσ t) (r t) hz hreal
  have he (x) : (expansion G C x).im = 0 := by rw [hη]; rfl
  obtain ⟨hterm,_,_,_,hrep⟩ := cutoff_commutator T hΩ h hK hρ hΔ hd
    χ hχ₀ hχ₁ (fun _ _ => rfl) hc hb hc' hb' h₁ (pairPitch p G) h₃ hr hu₀
    (packetCharge_nonneg a m ρ hΩ hD) h₂ (pairDegree p) hs h₄ he (fun _ _ => rfl)
  have hd₁ : 1 ≤ d := by linarith only [hd]
  have hχd (t s) (hn : (T t).χ s ≠ 0) : |s| ≤ d := by
    have hh := hχ₁ (s/d) hn
    have hd₀ := zero_lt_one.trans_le hd₁
    rwa [abs_div,abs_of_pos hd₀,div_le_iff₀ hd₀,one_mul] at hh
  have hR : W * ∑' i, commMass B (pairDegree p) (packetCharge p a m ρ Ω D) i ≤ 1/2 := by
    rw [tsum_fintype]
    exact hs.trans (by norm_num)
  let O := leadSet hp
  let X : S → ShiftWord (Pair p) → Jet (domain ε) m := fun t => selected O (commTerm (T t) G C (pairDegree p) (r t))
  let V := fun t => pushValue (commPitch (pairPitch p G)) (X t)
  obtain ⟨_,hdd,hsm,hcst⟩ := selected_cost O T hΩ h hK hρ (zero_lt_one.trans_le hΔ)
    hd₁ hχd hc hb hc' hb' h₁ (pairPitch p G) h₃ hr hu₀
    (packetCharge_nonneg a m ρ hΩ hD) h₂ (pairDegree p) (hasSum_fintype _).summable hR
  have hmass : ∑' i, commMass B (pairDegree p) (packetCharge p a m ρ Ω D) i =
      packetMass p a m ρ Ω B D := by
    rw [tsum_fintype]
    rfl
  rw [hmass] at hcst
  refine ⟨V,?_,hdd,hsm,hcst,?_⟩
  · intro _ _ hsc hrc n
    obtain ⟨M,hM,hbM⟩ := uniform_charge T hΩ h hK hρ (zero_lt_one.trans_le hΔ)
      hd₁ hχd hc hb hc' hb' h₁ (pairPitch p G) h₃ hr hu₀
      (packetCharge_nonneg a m ρ hΩ hD) h₂ (pairDegree p) (hasSum_fintype _).summable hR
    exact push_continuous (E := Jet (domain ε) m) (X := X) (commPitch (pairPitch p G)) hM
      (fun t z => (selected_norm O _ z).trans (hbM t z))
      (selected_continuous (V := Jet (domain ε) m)
        (X := fun t => commTerm (T t) G C (pairDegree p) (r t))
        (packet_word_continuous H hZ hm hQ hχ hχb d p hσ hr hsc hrc G C) O) n
  intro t x y
  obtain ⟨_,hL⟩ := hrep t x y
  let L := coordCLM (domain ε) m 0 y
  have hv (f : ℝ → ℝ) := packet_potential_eq H hZ hz hm hQ hχ hχb d p (hσ t) (r t) f
  change L _ = (((r t)⁻¹:ℝ):ℂ) *
    ((actualPotential (T t) (GraphKernel.cutoff χ d α (GraphKernel.greenConstant α))
        (expansion G C) (pairDegree p) (x,y) -
      actualPotential (T t) (GraphKernel.cutoff χ d α (GraphKernel.greenConstant α))
        (fun _ => expansion G C x) (pairDegree p) (x,y) : ℝ) : ℂ) at hL
  rw [hη,hv η,hv (fun _ => η x)] at hL
  have hi := (extracted_all (T t) (pairPitch p G) (h₃ t) (pairDegree p) (hr t)
    (by omega) hK hρ hc (hterm t) x y).1
  have hsum := select_series (T t) (pairPitch p G) (h₃ t) (pairDegree p) (hr t)
    (by omega) hK hρ hc (hterm t) x y (leadSet hp)
  have hlin := (linear_integral H hZ (hz 1) hm hQ hχ hχb d hp (hσ t) (r t) η hη x y hi).2
  unfold trailingError
  rw [mul_sub]
  have transfer {f : ℤ → ℂ} {a b : ℂ} (ha : HasSum f a) (he : a = b) : HasSum f b :=
    he ▸ ha
  exact transfer hsum (congrArg₂ (fun x y : ℂ => x - y) hL hlin)

end GsqgSingular.PacketBudget
