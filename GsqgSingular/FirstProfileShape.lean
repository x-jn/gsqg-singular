/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WaveClockTorus
public import GsqgSingular.GraphLevelTransfer

@[expose] public section

/-!
# Geometry and time regularity of the first scalar

The central cell uses the physical coordinate z₂ and contains
[-π,π]. The profile here has amplitude one. Its Fourier velocity
is multiplied by the amplitude of the first strip in the equation.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter MeasureTheory GraphLevel FirstScale
open scoped Real ContDiff

variable {T P δ e t f : ℝ} {Z : Event → ℝ} {p : ℝ → ℝ}

def scalar (hP : 0 < P) (T f δ : ℝ) (p : ℝ → ℝ) (Z : Event → ℝ) : Path :=
  fun t x => firstPath hP T f p Z t (δ⁻¹ • x)

theorem scalar_eq (hP : 0 < P) (T f δ : ℝ) (p : ℝ → ℝ) (Z : Event → ℝ) :
    firstTorus hP T f 1 δ p Z = scalar hP T f δ p Z := by
  funext t x
  simp only [firstTorus,physical,scalar,one_mul]

theorem amplitude (hP : 0 < P) (T f a δ : ℝ) (p : ℝ → ℝ) (Z : Event → ℝ) :
    firstTorus hP T f a δ p Z = a • scalar hP T f δ p Z := rfl

theorem scalar_C1 (hP : 0 < P) (hw : 5/2 < P) (hT : 0 < T)
    (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p) (f δ : ℝ) :
    ContDiffOn ℝ 1 (Function.uncurry (scalar hP T f δ p Z)) (Icc 0 T ×ˢ (univ : Set Point)) := by
  let Q (z : ℝ × Point) : ℝ × Point := (z.1,δ⁻¹ • z.2)
  have hQ : ContDiff ℝ 1 Q := contDiff_fst.prodMk (contDiff_snd.const_smul δ⁻¹)
  exact (first_path_C1 hP hw hT A hn f).comp hQ.contDiffOn (fun _ h => ⟨h.1,trivial⟩)

theorem scalar_period {N : ℕ} (hP : 0 < P) (hδ : 0 < δ) (hs : δ * P = 2*π)
    (hT : 0 < T) (A : Admissible e (Icc (-T) 0) p Z) (hN : f * P = 2*π*N)
    (hZ : ∀ y ∈ bands e, Function.Periodic (fun x => Z ((t-T,x),y)) (2*π*N)) :
    Periodic (scalar hP T f δ p Z t) := by
  obtain ⟨hx,hy⟩ := first_periods hP hT A hN hZ
  exact scalar_periodic hδ hs hx hy

theorem scalar_even (hP : 0 < P) (hw : 5/2 < P) (hT : 0 < T)
    (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p) (ht : t ∈ Icc 0 T)
    (hZ : ∀ x, ∀ y ∈ bands e, Z ((t-T,-x),-y) = -Z ((t-T,x),y)) (f δ : ℝ) :
    Function.Even (scalar hP T f δ p Z t) := by
  rw [← scalar_eq]
  exact (first_admissible hT A).torus_even (lam := fun _ => f) (uniqueDiffOn_Icc hT)
    hn ht hP hw hZ 1 δ

theorem scalar_range (hP : 0 < P) (hT : 0 < T)
    (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p) (ht : t ∈ Icc 0 T)
    (f δ : ℝ) (z : Point) : scalar hP T f δ p Z t z ∈ Icc 0 1 := by
  let q := wrap hP (δ⁻¹ • z)
  exact ((first_admissible hT A).W_bounds (lam := fun _ => f) ht q.1 q.2 hn.upper hn.mass).1

theorem scalar_chart (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hs : δ * P = 2*π)
    (hT : 0 < T) (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p)
    (ht : t ∈ Icc 0 T) (f : ℝ) {z : Point} (hz : |z.2| ≤ π) :
    scalar hP T f δ p Z t z = W p (fun _ => f) Z ((t-T,δ⁻¹ * z.1),δ⁻¹ * z.2) := by
  have hc : |(δ⁻¹ • z).2| < P - 5/4 := by
    rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hδ),inv_mul_lt_iff₀ hδ]
    linarith [mul_lt_mul_of_pos_left hw hδ]
  have h0 (q : Point) : 5/4 ≤ |q.2| →
      scalarPath p (fun _ => f) (firstGraph T Z) t q = 0 :=
    ((first_admissible hT A).W_bounds ht q.1 q.2 hn.upper hn.mass).2.2
  exact periodize_chart hP hw h0 hc

theorem raw_shape {I : Set ℝ} {s : ℝ} (A : Admissible e I p Z)
    (hn : Normalized e p)
    (hsmall : ∀ x, ∀ y ∈ bands e, |Z ((s,x),y)| ≤ 1/32) (f X Y : ℝ) :
    (|Y| ≤ 17/20 → W p (fun _ => f) Z ((s,X),Y) = 1) ∧
    (23/20 ≤ |Y| → W p (fun _ => f) Z ((s,X),Y) = 0) := by
  let H (y : ℝ) := y + Z ((s,f*X),y)
  let F := {y | Y < H y}.indicator p
  have h (y : ℝ) (hy : y ∈ plus e) : 17/20 < H y ∧ H y < 23/20 := by
    obtain ⟨a,b⟩ := abs_le.mp (hsmall (f*X) y (Or.inl hy))
    unfold H
    constructor <;> linarith [A.narrow,show 1-e ≤ y from hy.1,show y ≤ 1+e from hy.2]
  have h' (y : ℝ) (hy : y ∈ minus e) : -(23/20) < H y ∧ H y < -(17/20) := by
    obtain ⟨a,b⟩ := abs_le.mp (hsmall (f*X) y (Or.inr hy))
    unfold H
    constructor <;> linarith [A.narrow,show -1-e ≤ y from hy.1,show y ≤ -1+e from hy.2]
  have he : W p (fun _ => f) Z ((s,X),Y) = ∫ y, F y := W_eq_profile _ _ _ _ _ _
  rw [he]
  constructor
  · intro hy
    have heq : F = (plus e).indicator p := by
      funext y
      by_cases h₁ : y ∈ plus e
      · have hm := (abs_le.mp hy).2.trans_lt (h y h₁).1
        simp only [F,indicator_of_mem h₁,indicator_of_mem (show y ∈ {y | Y < H y} from hm)]
      rw [indicator_of_notMem h₁]
      by_cases h₂ : y ∈ minus e
      · exact indicator_of_notMem (show y ∉ {y | Y < H y} from
          not_lt.mpr ((h' y h₂).2.le.trans (abs_le.mp hy).1)) _
      · simp [F,indicator,A.support_bands (show y ∉ bands e from fun hh => hh.elim h₁ h₂)]
    rw [heq,integral_indicator (show MeasurableSet (plus e) from measurableSet_Icc),hn.mass]
  · intro hy
    rcases le_total 0 Y with hy₀ | hy₀
    · rw [abs_of_nonneg hy₀] at hy
      have heq : F = 0 := by
        funext y
        by_cases h₁ : y ∈ bands e
        · have hY : H y < Y := by
            rcases h₁ with h₁ | h₁
            · exact (h y h₁).2.trans_le hy
            · linarith [(h' y h₁).2]
          exact indicator_of_notMem (show y ∉ {y | Y < H y} from not_lt.mpr hY.le) _
        · simp [F,indicator,A.support_bands h₁]
      rw [heq]
      exact integral_zero _ _
    · rw [abs_of_nonpos hy₀] at hy
      have heq : F = p := by
        funext y
        by_cases h₁ : y ∈ bands e
        · have hY : Y < H y := by
            rcases h₁ with h₁ | h₁
            · linarith [(h y h₁).1]
            · linarith [(h' y h₁).1]
          exact indicator_of_mem (show y ∈ {y | Y < H y} from hY) _
        · simp [F,indicator,A.support_bands h₁]
      rw [heq,A.zero]

theorem scalar_shape (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hs : δ * P = 2*π)
    (hT : 0 < T) (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p)
    (ht : t ∈ Icc 0 T) (hsmall : ∀ x, ∀ y ∈ bands e, |Z ((t-T,x),y)| ≤ 1/32)
    (f : ℝ) (z : Point) :
    (|z.2| ≤ 17/20*δ → scalar hP T f δ p Z t z = 1) ∧
    (23/20*δ ≤ |z.2| → |z.2| ≤ π → scalar hP T f δ p Z t z = 0) := by
  have h := raw_shape A hn hsmall f (δ⁻¹*z.1) (δ⁻¹*z.2)
  constructor
  · intro hz
    have hz' : |z.2| ≤ π := by linarith [mul_lt_mul_of_pos_left hw hδ]
    rw [scalar_chart hP hw hδ hs hT A hn ht f hz']
    apply h.1
    rw [abs_mul,abs_of_pos (inv_pos.mpr hδ),inv_mul_le_iff₀ hδ,mul_comm]
    exact hz
  · intro hz hz'
    rw [scalar_chart hP hw hδ hs hT A hn ht f hz']
    apply h.2
    rw [abs_mul,abs_of_pos (inv_pos.mpr hδ),le_inv_mul_iff₀ hδ,mul_comm]
    exact hz

end GsqgSingular.FirstProfile
