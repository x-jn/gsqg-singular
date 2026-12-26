/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCarrierExtraction

@[expose] public section

/-!
# The first linear word of the physical commutator

Extracting the first power from the order-one operator produces just
the translated input times the difference of the cutoff. Its sign here
is live minus frozen, as for the complete packet error.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory
open GraphKernel (Tuple ProfileJet greenConstant strip)
open Finset

variable {m p : ℕ} {α ε ω σ Q d r : ℝ} {φ χ η : ℝ → ℝ}
    {Z : Carrier.Coeff}

def linearDensity (χ : ℝ → ℝ) (d α : ℝ) (φ : ℝ → ℝ) (σ : ℝ)
    (Z : Carrier.Coeff) (r : ℝ) (η : ℝ → ℝ) (x y : ℝ) (z : Point) :=
  GraphKernel.coefficient 0 α (greenConstant α) (fun s => χ (s/d))
    (fun v => (GraphLevel.signedDensity φ v:ℂ)) y z *
  ((r:ℂ) * ((η x:ℂ) - η (x-σ*z.1)) * Carrier.synth Z 1 (x-σ*z.1) (y-z.2))

def linearPacketError (χ : ℝ → ℝ) (d α : ℝ) (φ : ℝ → ℝ) (σ : ℝ)
    (Z : Carrier.Coeff) (r : ℝ) (η : ℝ → ℝ) (x y : ℝ) :=
  ∫ z, linearDensity χ d α φ σ Z r η x y z ∂strip

def trailingError (χ : ℝ → ℝ) (d α : ℝ) (φ : ℝ → ℝ) (σ : ℝ)
    (Z : Carrier.Coeff) (p : ℕ) (r : ℝ) (η : ℝ → ℝ) (x y : ℝ) :=
  (packetError χ d α φ σ Z p r η x y : ℂ) - linearPacketError χ d α φ σ Z r η x y

abbrev Fundamental := ↥(Carrier.harmonics 1)

def firstPair (hp : 1 ≤ p) (k : Fundamental) : Pair p :=
  ⟨(1,k),Carrier.mem_pairs.mpr ⟨le_rfl,hp,k.property⟩⟩

def firstWord (hp : 1 ≤ p) (k : Fundamental) : ModeWord (Pair p) :=
  ⟨0,fun _ => firstPair hp k⟩

theorem firstWord_injective (hp : 1 ≤ p) : Function.Injective (firstWord hp) := by
  intro i j h
  apply Subtype.ext
  exact congrArg (fun w : ModeWord (Pair p) => (w.2 0).val.2) h

open scoped Classical in
def leadSet (hp : 1 ≤ p) : Finset (ModeWord (Pair p)) := univ.image (firstWord hp)

def wordDensity {I : Type*} (T : Tuple I m) (η : ℝ → ℂ) (j : I → ℕ)
    (x y : ℝ) (w : ModeWord I) (z : Point) :=
  let U := restrictModes T w.2
  maskedDensity U η (j ∘ w.2) x y z -
    maskedDensity U (fun _ => η x) (j ∘ w.2) x y z

theorem word_integral {I : Type*} (T : Tuple I m) {G : Grid} {C : ℤ → ℂ}
    (k : I → ℤ) (hk : ∀ i, T.k i = G.freq (k i)) (j : I → ℕ)
    (u x : ℝ) (y : domain T.ε) (w : ModeWord I)
    (hi : Integrable (maskedDensity (restrictModes T w.2) (expansion G C) (j ∘ w.2) x y)
      strip) :
    Integrable (wordDensity T (expansion G C) j x y w) strip ∧
    wordError T G C k j u x y w =
      ((u⁻¹:ℝ):ℂ) * ∫ z, wordDensity T (expansion G C) j x y w z ∂strip := by
  let U := restrictModes T w.2
  obtain ⟨hf,he⟩ := frozen_integral U (j ∘ w.2) (expansion G C x) x y
  rw [word_pitch T k hk w] at he
  refine ⟨hi.sub hf,?_⟩
  unfold wordDensity
  rw [integral_sub hi hf,he]
  rfl

theorem linear_density_sum (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hz : Z 1 0 = 0)
    (hm : 0 < m) (hQ : ProfileJet ε m (fun y => (GraphLevel.signedDensity φ y:ℂ)) Q)
    (hχ : Measurable χ) (hb : ∀ s, |χ s| ≤ 1) (d : ℝ) (hp : 1 ≤ p)
    (hs : 0 ≤ σ) (r : ℝ) (η : ℝ → ℝ) (x y : ℝ) (z : Point) :
    let T := packetTable H hZ hm hQ hχ hb d p hs r
    (∑ w ∈ leadSet hp, wordDensity T (fun s => (η s:ℂ)) (pairDegree p) x y w z) =
      linearDensity χ d α φ σ Z r η x y z := by
  classical
  intro T
  rw [leadSet,Finset.sum_image (firstWord_injective hp).injOn,linearDensity,Carrier.synth,
    ← Carrier.sum_harmonics 1 (F := fun k =>
      GraphKernel.phase (k*(x-σ*z.1)) * Z 1 k (y-z.2)) (by simp [hz]),
    ← Finset.sum_coe_sort (Carrier.harmonics 1),mul_sum,mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let k := i.val
  let a := (r:ℂ)^1 • Carrier.Lift.jet m (hZ 1 k)
  let R := fun n => GraphKernel.coefficient n α (greenConstant α) (fun s => χ (s/d))
    (fun v => (GraphLevel.signedDensity φ v:ℂ)) y z
  let F := fun u : ℝ → ℂ => slot u 1 k a x y - slot u 1 k a (x-σ*z.1) (y-z.2)
  change R (Fintype.card (Fin 1)-1) * (∏ _ : Fin 1, F (fun s => (η s:ℂ))) -
      R (Fintype.card (Fin 1)-1) * (∏ _ : Fin 1, F (fun _ => (η x:ℂ))) =
    R 0 * (((r:ℂ) * ((η x:ℂ) - η (x-σ*z.1))) *
      (GraphKernel.phase (k*(x-σ*z.1)) * Z 1 k (y-z.2)))
  simp only [Fintype.card_fin,Nat.sub_self,Fin.prod_univ_one,F,slot,a,pow_one,
    value_smul,Carrier.Lift.jet_value,Pi.smul_apply,smul_eq_mul]
  ring

theorem linear_integral (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hz : Z 1 0 = 0)
    (hm : 0 < m) (hQ : ProfileJet ε m (fun y => (GraphLevel.signedDensity φ y:ℂ)) Q)
    (hχ : Measurable χ) (hb : ∀ s, |χ s| ≤ 1) (d : ℝ) (hp : 1 ≤ p)
    (hs : 0 ≤ σ) (r : ℝ) (η : ℝ → ℝ) {G : Grid} {C : ℤ → ℂ}
    (hη : expansion G C = fun x => (η x:ℂ)) (x : ℝ) (y : domain ε) :
    let T := packetTable H hZ hm hQ hχ hb d p hs r
    (∀ w : ModeWord (Pair p), Integrable
      (maskedDensity (restrictModes T w.2) (expansion G C) (pairDegree p ∘ w.2) x y) strip) →
    Integrable (linearDensity χ d α φ σ Z r η x y) strip ∧
    ∑ w ∈ leadSet hp, wordError T G C (pairPitch p G) (pairDegree p) r x y w =
      ((r⁻¹:ℝ):ℂ) * linearPacketError χ d α φ σ Z r η x y := by
  intro T hi
  have ht (w) := word_integral T (pairPitch p G)
    (packet_pitch H hZ hm hQ hχ hb d p hs r G) (pairDegree p) r x y w (hi w)
  have he : linearDensity χ d α φ σ Z r η x y =
      fun z => ∑ w ∈ leadSet hp, wordDensity T (expansion G C) (pairDegree p) x y w z := by
    rw [hη]
    exact funext fun z => (linear_density_sum H hZ hz hm hQ hχ hb d hp hs r η x y z).symm
  unfold linearPacketError
  rw [he,integral_finsetSum _ (fun w _ => (ht w).1),mul_sum]
  exact ⟨integrable_finsetSum _ (fun w _ => (ht w).1),
    sum_congr rfl (fun w _ => (ht w).2)⟩

end GsqgSingular.PacketBudget
