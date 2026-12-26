/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierTruncated
public import GsqgSingular.GraphKernelExpansion

@[expose] public section

/-!
# The actual integrated Taylor series on the polynomial

Expansion takes place before the kernel is integrated. Ordered words
record all factors, including repeated modes. Only finite sums are
interchanged with integration in the proof of each row identity.
-/

noncomputable section
namespace GsqgSingular.Carrier

open MeasureTheory Horizontal Horizontal.VerticalJet GraphKernel Finset

def jump (ω : ℝ) (p : ℕ) (Z : Coeff) (r x y : ℝ) :=
  GraphKernel.displacement ω (displacement p Z r) (x,y)

def densityTerm (α ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff)
    (r x y : ℝ) (n : ℕ) :=
  GraphKernel.term α (greenConstant α) (fun _ => 1)
    (fun t => (GraphLevel.signedDensity φ t : ℂ)) y (jump ω p Z r x y) n

def row (α ε ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff)
    (r x y : ℝ) (n : ℕ) : ℂ :=
  ∑ v ∈ tuples p (n+1), (r:ℂ)^degree v * (phase (freq v*x) * term α ε ω φ Z v y)

def potentialChange (α ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff)
    (r x y : ℝ) : ℝ :=
  let D := GraphLevel.graphPotential (potential α (greenConstant α)) ω
    (GraphLevel.signedDensity φ)
  D (displacement p Z r) (x,y) - D 0 (x,y)

variable {α ε ω μ r x y : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {p j n : ℕ} {k : ℤ} {Z : Coeff}

theorem displacement_measurable (hZ : ∀ j k, Regular ε (Z j k)) (p : ℕ) (r : ℝ) :
    Measurable (displacement p Z r) := by
  unfold displacement polynomial synth
  apply Complex.continuous_re.measurable.comp
  apply Finset.measurable_sum
  intro j _
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro k _
  obtain ⟨u,hu⟩ := hZ j k 0
  apply Measurable.mul
  · unfold phase; fun_prop
  · rw [←hu]
    exact (value_measurable 0 u).comp measurable_snd

theorem pitch_sum (n : ℕ) (v : Word n) : (freq v:ℝ) = ∑ i, pitches v i := by
  simp only [freq,Int.cast_sum,pitches]

theorem jump_sum (hZ : ∀ j k, Regular ε (Z j k)) (hz : ∀ j, Z j 0 = 0)
    (hr : ∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y)
    (ω r x y : ℝ) (z : Point) :
    (jump ω p Z r x y z : ℂ) =
      ∑ a ∈ pairs p, (r:ℂ)^a.1 * (phase (a.2*x) * delta ω a.2 y (Z a.1 a.2) z) := by
  change (↑(displacement p Z r (x,y) - displacement p Z r (x-ω*z.1,y-z.2)) : ℂ) = _
  rw [Complex.ofReal_sub,hr,hr,polynomial_pairs hz,polynomial_pairs hz,←sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  obtain ⟨u,hu⟩ := hZ a.1 a.2 0
  rw [←mul_sub,←hu]
  exact congrArg ((r:ℂ)^a.1 * ·)
    (phased_eq ω x y 0 (fun _ => u) a.2 z)

theorem densityTerm_eq (hZ : ∀ j k, Regular ε (Z j k)) (hz : ∀ j, Z j 0 = 0)
    (hr : ∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y)
    (α ω : ℝ) (φ : ℝ → ℝ) (r x y : ℝ) (n : ℕ) (z : Point) :
    densityTerm α ω φ p Z r x y n z =
      ∑ v ∈ tuples p (n+1), (r:ℂ)^degree v *
        (phase (freq v*x) * integrand α ω φ Z v y z) := by
  rw [densityTerm,GraphKernel.term,jump_sum hZ hz hr,sum_pow',mul_sum]
  apply sum_congr rfl
  intro v _
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_mul_distrib,pitch_sum,
    phase_sum,integrand,modeDensity,Fintype.card_fin,Nat.add_sub_cancel]
  unfold degree pitches inputs
  ring

theorem row_integral (H : Region α ε ω φ) (hZ : ∀ j k, Regular ε (Z j k))
    (hz : ∀ j, Z j 0 = 0)
    (hr : ∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y)
    (hy : y ∈ domain ε) (r x : ℝ) (n : ℕ) :
    (∫ z, densityTerm α ω φ p Z r x y n z ∂strip) = row α ε ω φ p Z r x y n := by
  simp_rw [densityTerm_eq hZ hz hr]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro v _
    rw [integral_const_mul,integral_const_mul,term_integral hy]
  · intro v _
    exact ((H.integrable (v := v) (Nat.zero_lt_succ n) (fun _ => hZ _ _) hy).const_mul
      (phase (freq v*x))).const_mul ((r:ℂ)^degree v)

theorem line_zero (hz : ∀ j, Z j 0 = 0) (α ε ω : ℝ) (φ : ℝ → ℝ) (j : ℕ) :
    line α ε ω φ Z j 0 = 0 := by
  funext y
  by_cases hy : y ∈ domain ε
  · rw [line,term_integral hy]
    simp [integrand,modeDensity,delta,inputs,singleton,hz]
  · exact cut_outside hy

theorem row_zero (hz : ∀ j, Z j 0 = 0) (α ε ω : ℝ) (φ : ℝ → ℝ) (p : ℕ)
    (r x y : ℝ) :
    row α ε ω φ p Z r x y 0 = polynomial p (line α ε ω φ Z) r x y := by
  rw [row,Nat.zero_add,polynomial_pairs (line_zero hz α ε ω φ)]
  have h (v : Word 1) : singleton (v 0).1 (v 0).2 = v := by
    funext i
    exact congrArg v (Subsingleton.elim 0 i)
  apply sum_bij' (fun v _ => v 0) (fun a _ => singleton a.1 a.2)
  · exact fun _ hv => mem_tuples.mp hv 0
  · exact fun _ ha => mem_tuples.mpr fun _ => ha
  · exact fun v _ => h v
  · exact fun _ _ => rfl
  · intro v _
    rw [line,h v,degree,freq,Fintype.sum_unique,Fintype.sum_unique]
    rfl

theorem potential_series (H : Region α ε ω φ) (hZ : ∀ j k, Regular ε (Z j k))
    (hz : ∀ j, Z j 0 = 0)
    (hr : ∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y)
    (hy : y ∈ domain ε) {B L : ℝ} (hB : B ≤ 1)
    (h : Small (domain ε) y B L (jump ω p Z r x y)) :
    HasSum (fun n => row α ε ω φ p Z r x y (n+1))
      ((potentialChange α ω φ p Z r x y : ℂ) -
        polynomial p (line α ε ω φ Z) r x y) := by
  obtain ⟨Q,hQ⟩ := signed_profile H.profile
  have hb (t : ℝ) : |GraphLevel.signedDensity φ t| ≤ Q := by
    simpa using hQ.bound t
  have hE (t : ℝ) (ht : t ∈ domain ε) : |y-t| ≤ 3 := by
    have hε := H.upper
    rcases hy with hy|hy <;> rcases ht with ht|ht <;>
      exact abs_le.mpr ⟨by linarith [hy.1,ht.2],by linarith [hy.2,ht.1]⟩
  have hh := (graph_series H.ha H.hb (greenConstant_pos H.ha H.hb).le
    (agrees_full α (greenConstant α)) measurable_const (by simp)
    (GraphLevel.signedDensity_smooth H.profile).continuous hb
    (fun _ hh => signed_support H.profile hh) (x := (x,y)) hE
    (displacement_measurable hZ p r) (ω := ω) h hB).2.2.1
  change HasSum (fun n => ∫ z, densityTerm α ω φ p Z r x y n z ∂strip)
    (potentialChange α ω φ p Z r x y : ℂ) at hh
  simp_rw [row_integral H hZ hz hr hy] at hh
  simpa only [sum_range_one,row_zero hz] using (hasSum_nat_add_iff' 1).mpr hh

end GsqgSingular.Carrier
