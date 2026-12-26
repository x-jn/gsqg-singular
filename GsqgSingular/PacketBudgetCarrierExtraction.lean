/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCarrierContinuity

@[expose] public section

/-!
# Extracting the window from the finite carrier potential

The error is defined directly by two evaluations of the real
graph potential. Its normalized Fourier coefficients are constructed
as vertical jets. The bound is uniform in the time index and is
valid for every scale up to Ω.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphKernel (Tuple ProfileJet)

variable {S : Type*} [Nonempty S] {p a m : ℕ} {α ε ω Ω Q K ρ B W μ d Δ : ℝ}
    {φ χ η : ℝ → ℝ} {Z : Carrier.Coeff} {D : coefficientData}
    {G : Grid} {C : ℤ → ℂ} {σ r : S → ℝ}

def packetPotential (χ : ℝ → ℝ) (d α : ℝ) (φ : ℝ → ℝ) (s : ℝ)
    (Z : Carrier.Coeff) (p : ℕ) (b : ℝ) (η : ℝ → ℝ) :=
  GraphLevel.graphPotential (GraphKernel.cutoff χ d α (GraphKernel.greenConstant α)) s
    (GraphLevel.signedDensity φ) (fun z => Carrier.displacement p Z (b * η z.1) z)

def packetError (χ : ℝ → ℝ) (d α : ℝ) (φ : ℝ → ℝ) (s : ℝ)
    (Z : Carrier.Coeff) (p : ℕ) (b : ℝ) (η : ℝ → ℝ) (x y : ℝ) :=
  packetPotential χ d α φ s Z p b η (x,y) -
    packetPotential χ d α φ s Z p b (fun _ => η x) (x,y)

def outputMass (G : Grid) (a : ℕ) (K ρ : ℝ) (σ : S → ℝ)
    (V : S → ℤ → Jet (domain ε) m) (n : ℤ) :=
  gridWeight G a K ρ n * ⨆ t, A (σ t) (G.freq n) (V t n)

def UniformError (G : Grid) (a m : ℕ) (K ρ ε : ℝ)
    (σ r : S → ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℂ) (R : ℝ) : Prop :=
  ∃ V : S → ℤ → Jet (domain ε) m,
    (∀ [TopologicalSpace S] [FirstCountableTopology S], Continuous σ → Continuous r →
      ∀ n, Continuous (fun t => V t n)) ∧
    (∀ n, BddAbove (Set.range fun t => A (σ t) (G.freq n) (V t n))) ∧
    Summable (outputMass G a K ρ σ V) ∧ ∑' n, outputMass G a K ρ σ V n ≤ R ∧
    ∀ t x (y : domain ε),
      HasSum (fun n => GraphKernel.phase (G.freq n*x) * coordCLM (domain ε) m 0 y (V t n))
        ((((r t)⁻¹:ℝ):ℂ) * F (σ t) (r t) x y)

omit [Nonempty S] in
theorem UniformError.mono {R R' : ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℂ}
    (h : UniformError G a m K ρ ε σ r F R) (hR : R ≤ R') :
    UniformError G a m K ρ ε σ r F R' := by
  obtain ⟨V,hc,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨V,hc,h₁,h₂,h₃.trans hR,h₄⟩

def Extracted (G : Grid) (a m : ℕ) (K ρ : ℝ) (χ η : ℝ → ℝ) (d α ε : ℝ)
    (φ : ℝ → ℝ) (σ r : S → ℝ) (Z : Carrier.Coeff) (p : ℕ) (R : ℝ) : Prop :=
  UniformError G a m K ρ ε σ r
    (fun s b x y => (packetError χ d α φ s Z p b η x y : ℂ)) R

omit [Nonempty S] in
theorem Extracted.mono {R R' : ℝ}
    (h : Extracted G a m K ρ χ η d α ε φ σ r Z p R) (hR : R ≤ R') :
    Extracted G a m K ρ χ η d α ε φ σ r Z p R' := by
  obtain ⟨V,hc,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨V,hc,h₁,h₂,h₃.trans hR,h₄⟩

theorem packet_potential_eq (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hz : ∀ j, Z j 0 = 0)
    (hm : 0 < m) (hQ : ProfileJet ε m (fun y => (GraphLevel.signedDensity φ y:ℂ)) Q)
    (hχ : Measurable χ) (hb : ∀ s, |χ s| ≤ 1) (d : ℝ) (p : ℕ) {s : ℝ}
    (hs : 0 ≤ s) (b : ℝ) (η : ℝ → ℝ) :
    actualPotential (packetTable H hZ hm hQ hχ hb d p hs b)
      (GraphKernel.cutoff χ d α (GraphKernel.greenConstant α))
      (fun x => (η x:ℂ)) (pairDegree p) = packetPotential χ d α φ s Z p b η := by
  unfold actualPotential
  rw [packet_graph H hZ hm hQ hχ hb d p hs b hz η]
  rfl

theorem packet_extract (H : Carrier.Region α ε ω φ)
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
    Extracted G a m K ρ χ η d α ε φ σ r Z p
      (d/Δ * (Ω^(m+1)*kernelScale α m Q*2^m*packetMass p a m ρ Ω B D*markedMoment m)) := by
  let T := fun t => packetTable H hZ hm hQ hχ hχb d p (hσ t) (r t)
  have h₁ (t) := packet_base H hZ hm hQ hχ hχb d p (hσ t) (r t) hΩ (h t)
  have h₂ (t) := packet_input H hZ hm hQ hχ hχb d (hσ t) hΩ (h t) hρ a K
    hD hsize hμ hμ₀ (hr t).le (hu t)
  have h₃ (t) := packet_pitch H hZ hm hQ hχ hχb d p (hσ t) (r t) G
  have h₄ (t) := packet_real H hZ hm hQ hχ hχb d p (hσ t) (r t) hz hreal
  have he (x) : (expansion G C x).im = 0 := by rw [hη]; rfl
  obtain ⟨_,hdd,hsm,hcst,hrep⟩ := cutoff_commutator T hΩ h hK hρ hΔ hd
    χ hχ₀ hχ₁ (fun _ _ => rfl) hc hb hc' hb' h₁ (pairPitch p G) h₃ hr hu₀
    (packetCharge_nonneg a m ρ hΩ hD) h₂ (pairDegree p) hs h₄ he (fun _ _ => rfl)
  let V := fun t => pushValue (commPitch (pairPitch p G)) (commTerm (T t) G C (pairDegree p) (r t))
  refine ⟨V,?_,hdd,hsm,hcst,?_⟩
  · intro _ _ hsc hrc n
    have hd₁ : 1 ≤ d := by linarith only [hd]
    have hχd (t s) (hn : (T t).χ s ≠ 0) : |s| ≤ d := by
      have hh := hχ₁ (s/d) hn
      have hd₀ := zero_lt_one.trans_le hd₁
      rwa [abs_div,abs_of_pos hd₀,div_le_iff₀ hd₀,one_mul] at hh
    have hR : W * ∑' i, commMass B (pairDegree p) (packetCharge p a m ρ Ω D) i ≤ 1/2 := by
      rw [tsum_fintype]
      exact hs.trans (by norm_num)
    obtain ⟨M,hM,hbM⟩ := uniform_charge T hΩ h hK hρ (zero_lt_one.trans_le hΔ)
      hd₁ hχd hc hb hc' hb' h₁ (pairPitch p G) h₃ hr hu₀
      (packetCharge_nonneg a m ρ hΩ hD) h₂ (pairDegree p) (hasSum_fintype _).summable hR
    exact push_continuous (E := Jet (domain ε) m) (X := fun t => commTerm (T t) G C (pairDegree p) (r t))
      (commPitch (pairPitch p G)) hM hbM
      (packet_word_continuous H hZ hm hQ hχ hχb d p hσ hr hsc hrc G C) n
  intro t x y
  obtain ⟨hU,hL⟩ := hrep t x y
  let L := coordCLM (domain ε) m 0 y
  have hv (f : ℝ → ℝ) := packet_potential_eq H hZ hz hm hQ hχ hχb d p (hσ t) (r t) f
  change L _ = (((r t)⁻¹:ℝ):ℂ) *
    ((actualPotential (T t) (GraphKernel.cutoff χ d α (GraphKernel.greenConstant α))
        (expansion G C) (pairDegree p) (x,y) -
      actualPotential (T t) (GraphKernel.cutoff χ d α (GraphKernel.greenConstant α))
        (fun _ => expansion G C x) (pairDegree p) (x,y) : ℝ) : ℂ) at hL
  rw [hη,hv η,hv (fun _ => η x)] at hL
  have hz' := L.hasSum hU.hasSum
  rw [hL] at hz'
  refine hz'.congr_fun fun n => ?_
  exact (map_smul L (GraphKernel.phase (G.freq n*x)) (V t n)).symm

end GsqgSingular.PacketBudget
