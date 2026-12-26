/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierRegular
public import GsqgSingular.CarrierIndex
public import GsqgSingular.GraphKernelLinear
public import GsqgSingular.GraphKernelSymmetry
public import GsqgSingular.Horizontal.GraphOperator

@[expose] public section

/-!
# Actual nonlinear graph coefficients

We use the full (uncut) potential and the signed profile of the frozen
strip. A word is ordered. In particular there is no multinomial factor
when summing over words.
-/

noncomputable section

namespace GsqgSingular.Carrier

open Horizontal Horizontal.VerticalJet GraphKernel MeasureTheory Finset
open scoped ComplexConjugate

/-- Physical parameter restrictions for graph integration. -/
structure Region (α ε ω : ℝ) (φ : ℝ → ℝ) : Prop where
  ha : 1 < α
  hb : α < 2
  small : 0 < ε
  upper : ε ≤ 1/10
  scale : 0 ≤ ω
  profile : Band.Bump ε φ

variable {α ε ω y : ℝ} {φ : ℝ → ℝ} {p j n : ℕ} {k : ℤ}
  {Z V : Coeff} {v : Word n}

def pitches (v : Word n) : Fin n → ℝ := fun i => (v i).2

def inputs (Z : Coeff) (v : Word n) : Fin n → ℝ → ℂ := fun i => Z (v i).1 (v i).2

def integrand (α ω : ℝ) (φ : ℝ → ℝ) (Z : Coeff) (v : Word n) :=
  modeDensity α (greenConstant α) (fun _ => 1) (fun t => (GraphLevel.signedDensity φ t : ℂ))
    ω (pitches v) (inputs Z v)

/-- A multilinear term in the Taylor expansion. -/
def term (α ε ω : ℝ) (φ : ℝ → ℝ) (Z : Coeff) (v : Word n) :=
  cut ε (mode α (greenConstant α) (fun _ => 1) (fun t => (GraphLevel.signedDensity φ t : ℂ))
    ω (pitches v) (inputs Z v))

/-- Amplitude and frequency coefficient of the nonlinear potential. -/
def form (α ε ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) : Coeff :=
  fun j k => ∑ n ∈ Icc 2 j, ∑ v ∈ fiber p n j k, term α ε ω φ Z v

theorem term_integral (hy : y ∈ domain ε) :
    term α ε ω φ Z v y = ∫ z, integrand α ω φ Z v y z ∂strip :=
  cut_inside hy

theorem term_congr (h : ∀ i, Z (v i).1 (v i).2 = V (v i).1 (v i).2) :
    term α ε ω φ Z v = term α ε ω φ V v := by
  have he : inputs Z v = inputs V v := funext h
  rw [term,term,he]

theorem form_congr (h : ∀ i < j, ∀ l, Z i l = V i l) :
    form α ε ω φ p Z j k = form α ε ω φ p V j k := by
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro v hv
  exact term_congr fun i => h _ (fiber_lt hv (mem_Icc.mp hn).1 i) _

theorem form_stable (hp : j - 1 ≤ p) :
    form α ε ω φ p Z j k = form α ε ω φ (j-1) Z j k := by
  apply sum_congr rfl
  intro n hn
  rw [fiber_stable (mem_Icc.mp hn).1 hp]

theorem form_zero (hk : k ∉ shell j) : form α ε ω φ p Z j k = 0 :=
  sum_eq_zero fun _ _ => sum_eq_zero fun _ hv => (hk (fiber_shell hv)).elim

theorem form_low (hj : j < 2) : form α ε ω φ p Z j k = 0 :=
  sum_eq_zero fun _ hn => (not_le.mpr hj ((mem_Icc.mp hn).1.trans (mem_Icc.mp hn).2)).elim

namespace Region

variable (H : Region α ε ω φ)

/-- The concrete kernel package used to construct a representative. -/
def data {m : ℕ} (hm : 0 < m) {Q : ℝ}
    (hq : ProfileJet ε m (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q) :
    KernelData ε m :=
  ⟨α, greenConstant α, Q, fun _ => 1, fun t => (GraphLevel.signedDensity φ t:ℂ),
    H.ha, H.hb, (greenConstant_pos H.ha H.hb).le, H.small, H.upper, hm,
    measurable_const, by simp, hq⟩

include H

theorem integrable (hn : 0 < n) (hZ : ∀ i, Regular ε (inputs Z v i))
    (hy : y ∈ domain ε) : Integrable (integrand α ω φ Z v y) strip := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  choose u hu using fun i => hZ i 1
  obtain ⟨Q,hq⟩ := signed_profileJet H.profile 1
  have he : inputs Z v = fun i => value 0 (u i) := (funext hu).symm
  rw [integrand, he]
  exact (H.data (by decide : 0 < 1) hq).integrand_integrable H.scale
    (pitches v) u ⟨y,hy⟩

theorem term_value (hn : 0 < n) {m : ℕ} (hm : 0 < m) {Q : ℝ}
    (hq : ProfileJet ε m (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)
    (u : Fin n → Jet (domain ε) m) (hu : ∀ i, value 0 (u i) = inputs Z v i) :
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    value 0 ((H.data hm hq).result H.scale (pitches v) u) = term α ε ω φ Z v := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have he : inputs Z v = fun i => value 0 (u i) := (funext hu).symm
  rw [term,he]
  apply value_eq_cut
  intro y hy
  rw [value_inside _ hy]
  exact (H.data hm hq).output_apply H.scale (pitches v) u ⟨y,hy⟩

theorem term_regular (hn : 0 < n) (hZ : ∀ i, Regular ε (inputs Z v i)) :
    Regular ε (term α ε ω φ Z v) := by
  apply Regular.of_pos
  intro m hm
  choose u hu using fun i => hZ i m
  obtain ⟨Q,hq⟩ := signed_profileJet H.profile m
  exact ⟨_,H.term_value hn hm hq u hu⟩

theorem form_regular (hZ : ∀ i < j, ∀ l, Regular ε (Z i l)) :
    Regular ε (form α ε ω φ p Z j k) := by
  apply Regular.sum
  intro n hn
  apply Regular.sum
  intro v hv
  have h2 := (mem_Icc.mp hn).1
  exact H.term_regular (by omega) fun i => hZ _ (fiber_lt hv h2 i) _

theorem term_conj (hn : 0 < n) (hZ : ∀ i, Regular ε (inputs Z v i))
    (h : ∀ i t, Z (v i).1 (-(v i).2) t = conj (Z (v i).1 (v i).2 t)) (y : ℝ) :
    term α ε ω φ Z (reverseFreq v) y = conj (term α ε ω φ Z v y) := by
  by_cases hy : y ∈ domain ε
  · have he : pitches (reverseFreq v) = -pitches v := by
      funext i
      simp [pitches,reverseFreq]
    have hu : inputs Z (reverseFreq v) = fun i t => conj (inputs Z v i t) :=
      funext fun i => funext (h i)
    rw [term,term,cut_inside hy,cut_inside hy,he,hu]
    exact (mode_conj (H.integrable hn hZ hy)).2
  · rw [term,term,cut_outside hy,cut_outside hy,map_zero]

theorem term_reflect (hn : 0 < n) (hZ : ∀ i, Regular ε (inputs Z v i))
    (h : ∀ i t, inputs Z v i (-t) = -conj (inputs Z v i t)) (y : ℝ) :
    term α ε ω φ Z v (-y) = conj (term α ε ω φ Z v y) := by
  by_cases hy : y ∈ domain ε
  · let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    rw [term,cut_inside (neg_mem_domain.mpr hy),cut_inside hy]
    exact (velocity_odd (fun _ => rfl) (GraphLevel.signedDensity_odd φ)
      h (H.integrable hn hZ hy) 0).1
  · rw [term,cut_outside (mt neg_mem_domain.mp hy),cut_outside hy,map_zero]

theorem form_conj (hZ : ∀ i < j, ∀ l, Regular ε (Z i l))
    (h : ∀ i < j, ∀ l t, Z i (-l) t = conj (Z i l t)) (k : ℤ) (y : ℝ) :
    form α ε ω φ p Z j (-k) y = conj (form α ε ω φ p Z j k y) := by
  simp only [form,Finset.sum_apply,map_sum]
  apply sum_congr rfl
  intro n hn
  rw [sum_fiber_neg]
  apply sum_congr rfl
  intro v hv
  have h2 := (mem_Icc.mp hn).1
  exact H.term_conj (by omega) (fun i => hZ _ (fiber_lt hv h2 i) _)
    (fun i => h _ (fiber_lt hv h2 i) _) y

theorem form_reflect (hZ : ∀ i < j, ∀ l, Regular ε (Z i l))
    (h : ∀ i < j, ∀ l t, Z i l (-t) = -conj (Z i l t)) (k : ℤ) (y : ℝ) :
    form α ε ω φ p Z j k (-y) = conj (form α ε ω φ p Z j k y) := by
  simp only [form,Finset.sum_apply,map_sum]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro v hv
  have h2 := (mem_Icc.mp hn).1
  exact H.term_reflect (by omega) (fun i => hZ _ (fiber_lt hv h2 i) _)
    (fun i => h _ (fiber_lt hv h2 i) _) y

end Region

end GsqgSingular.Carrier
