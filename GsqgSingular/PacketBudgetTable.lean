/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCutKernel
public import GsqgSingular.CarrierWave
public import GsqgSingular.CarrierStripPulse

@[expose] public section

/-!
# The finite wave as a graph-kernel family

The frozen wave speed and the current horizontal scale are distinct.
The latter is allowed to vary in time. Every value below uses the
actual signed density of the two strips and the Green normalization.
The polynomial is evaluated at the spatially varying amplitude.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphKernel (Tuple ProfileJet greenConstant)

abbrev Pair (p : ℕ) := ↥(Carrier.pairs p)

variable {m a : ℕ} {α ε ω σ Q B K ρ Ω μ : ℝ}
    {φ χ : ℝ → ℝ} {Z : Carrier.Coeff} {D : coefficientData}

def pairDegree (p : ℕ) (i : Pair p) := i.val.1

def pairPitch (p : ℕ) (G : Grid) (i : Pair p) : ℤ := i.val.2 * G.N

def packetTable (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k))
    (hm : 0 < m) (hQ : ProfileJet ε m (fun y => (GraphLevel.signedDensity φ y:ℂ)) Q)
    (hχ : Measurable χ) (hb : ∀ s, |χ s| ≤ 1)
    (d : ℝ) (p : ℕ) (hs : 0 ≤ σ) (r : ℝ) : Tuple (Pair p) m where
  α := α
  c := greenConstant α
  ε := ε
  ω := σ
  Q := Q
  χ := fun s => χ (s/d)
  q := fun y => (GraphLevel.signedDensity φ y : ℂ)
  k := fun i => i.val.2
  u := fun i => (r:ℂ)^(i.val.1) • Carrier.Lift.jet m (hZ i.val.1 i.val.2)
  ha := H.ha
  hb := H.hb
  hc := (GraphKernel.greenConstant_pos H.ha H.hb).le
  small := H.small
  upper := H.upper
  scale := hs
  order := hm
  cutoff := hχ.comp (measurable_id.div_const d)
  bound := fun _ => hb _
  weight := hQ

variable (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k))
    (hm : 0 < m) (hQ : ProfileJet ε m (fun y => (GraphLevel.signedDensity φ y:ℂ)) Q)
    (hχ : Measurable χ) (hb : ∀ s, |χ s| ≤ 1)
    (d : ℝ) (p : ℕ) (hs : 0 ≤ σ) (r : ℝ)

theorem packet_pitch (G : Grid) (i : Pair p) :
    (packetTable H hZ hm hQ hχ hb d p hs r).k i = G.freq (pairPitch p G i) :=
  (G.harmonic i.val.2).symm

theorem packet_polynomial (hz : ∀ j, Z j 0 = 0) (η : ℝ → ℝ) (x y : ℝ) :
    let T := packetTable H hZ hm hQ hχ hb d p hs r
    (∑ i, slot (fun s => (η s:ℂ)) (pairDegree p i) (T.k i) (T.u i) x y) =
      Carrier.polynomial p Z (r * η x) x y := by
  intro T
  rw [Carrier.polynomial_pairs hz,← Finset.sum_coe_sort (Carrier.pairs p)]
  apply Finset.sum_congr rfl
  intro i _
  change GraphKernel.phase ((i.val.2:ℝ) * x) * (η x:ℂ)^i.val.1 *
    value 0 ((r:ℂ)^i.val.1 • Carrier.Lift.jet m (hZ i.val.1 i.val.2)) y =
    ((r * η x:ℝ):ℂ)^i.val.1 * (GraphKernel.phase ((i.val.2:ℝ) * x) * Z i.val.1 i.val.2 y)
  rw [value_smul,Carrier.Lift.jet_value,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_pow]
  ring

theorem packet_real (hz : ∀ j, Z j 0 = 0)
    (hreal : ∀ s x y, (Carrier.displacement p Z s (x,y) : ℂ) =
      Carrier.polynomial p Z s x y) :
    realTable (packetTable H hZ hm hQ hχ hb d p hs r) (pairDegree p) := by
  intro b x y
  have he := packet_polynomial H hZ hm hQ hχ hb d p hs r hz (fun _ => b) x y
  rw [← hreal] at he
  exact (congrArg Complex.im he).trans (Complex.ofReal_im _)

theorem packet_graph (hz : ∀ j, Z j 0 = 0) (η : ℝ → ℝ) :
    maskedGraph (packetTable H hZ hm hQ hχ hb d p hs r)
      (fun s => (η s:ℂ)) (pairDegree p) =
    fun z => Carrier.displacement p Z (r * η z.1) z := by
  funext z
  unfold maskedGraph
  rw [packet_polynomial H hZ hm hQ hχ hb d p hs r hz η]
  rfl

end GsqgSingular.PacketBudget
