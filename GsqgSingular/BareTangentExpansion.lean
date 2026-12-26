/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentEquation

@[expose] public section

/-!
# A finite expansion with quantitative remainder

The velocity, first-order propagator and geometry can be tested directly
in the hypotheses. All coefficients are the actual retarded integrals,
and all time-independent constants bound the entire interval.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.BareTangent
open TorusFlow
open PV.Convolution (component)

variable {T h R B A C ε η J P : ℝ} {U : Velocity} {K : Parameters} {D : Set Point}
variable {f : Field} {L i n : ℕ} {V : ℝ → Point → Set Point} {σ : ℝ → ℝ}

theorem transport_small (hT : 0 ≤ T) (he : 0 ≤ ε)
    (hs : T * (4 * (L:ℝ)^2 * ε * (1+ε)^L) ≤ 1) (hi : i ≤ L) :
    T * (4 * (i:ℝ)^2 * ε * (1+ε)^i) ≤ 1 := by
  have h₁ : (i:ℝ) ≤ (L:ℝ) := Nat.cast_le.mpr hi
  have h₂ := pow_le_pow_right₀ (show 1 ≤ 1+ε by linarith) hi
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) (by norm_num)) he)
      h₂ (by positivity) (by positivity)) hT).trans hs

theorem terms_bound (hK : K.Valid T) (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f)
    (hd : IsClosed D) (hs : tsupport f ⊆ D)
    (hA : 1 ≤ A) (hC : 0 < C) (hR : 0 ≤ R) (hscale : C*R ≤ A)
    (hext : ExteriorEstimate K.α C) (hh : 0 < h) (hB : 0 ≤ B)
    (hr : ∀ s ∈ Icc 0 T, K.δ s * h ≤ K.r s)
    (hσ : ∀ s ∈ Icc 0 T, 0 < σ s)
    (hin : ∀ s ∈ Icc 0 T, ∀ z ∈ transported u D s, ∀ v, PV.radius v ≤ σ s → v ∈ V s z)
    (hout : ∀ s ∈ Icc 0 T, ∀ z ∈ transported u D s, ∀ v ∈ V s z, ‖v‖ ≤ h*R*K.δ s)
    (hframe : ∀ s ∈ Icc 0 T, HasFrame (transported u D s) (V s) (K.δ s) h B)
    (hgeo : ∀ t s : Icc 0 T, s ≤ t → ∀ z ∈ transported u D t,
      ∀ v ∈ V t z, fderiv ℝ (flow u t s) z v ∈ V s (flow u t s z))
    (hε : 0 ≤ ε) (hsmall : T * (4 * (L:ℝ)^2 * ε * (1+ε)^L) ≤ 1)
    (hhigh : ∀ s ∈ Icc 0 T, ∀ z ∈ transported u D s, ∀ i : Bool,
      Higher (V s z) z L (fun y => component i (U s y)) (σ s) ε)
    (hη : 0 ≤ η) (ht : (1+η)^L ≤ 2)
    (hp : ∀ s ∈ Icc 0 T, Parallel (transported u D s) (V s) (K.δ s*h) η)
    (hJ : 0 ≤ J) (hcost : ∀ s ∈ Icc 0 T, |K.ν s| * price K.α h B A L ≤ J)
    (hP : 2*T*J ≤ P)
    (hbase : Bound (transported u D 0) (V 0) A L f 1) :
    ∀ i ≤ L, ∀ q : Icc 0 T, Bound (transported u D q) (V q) A (L-i)
      (terms K u f i q) (coefficient P i) := by
  have hgeo' (t s : Icc 0 T) (hst : s ≤ t) (z : Point) (hz : z ∈ transported u D t) :
      flow u t s z ∈ transported u D s ∧ ∀ v ∈ V t z,
        fderiv ℝ (flow u t s) z v ∈ V s (flow u t s z) :=
    ⟨(transported_flow u D t s z).mpr hz,hgeo t s hst z hz⟩
  have hT := u.positive.le
  have hP₀ := (show 0 ≤ 2*T*J by positivity).trans hP
  have hsup := terms_support K u hu hd hs
  have hreg := terms_regular hK u hu hf
  have hknown := terms_family hK u hu hf
  have hrows (i : ℕ) : Family (fun s : Icc 0 T => row K (terms K u f) i s) :=
    row_family hK (fun j _ => (hknown j).1) (fun j _ => (hknown j).2)
  obtain ⟨ha,hb,hδ,_,_,_,_,hO,_⟩ := hK
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi q
    cases i with
    | zero =>
      rw [terms_zero, pull_eq u _ _ q.property, coefficient_zero, Nat.sub_zero]
      have hq : start u ≤ q := q.property.1
      have h₀ := pull_bound (S := transported u D) (V := V) u hu (start u) q hq hA
        zero_le_one hε hsmall hf.1 hbase hσ hin hhigh hgeo'
      simpa only [mul_one] using h₀
    | succ i =>
      rw [terms_succ, coefficient_succ]
      let W := ∑ p ∈ Finset.antidiagonal i, coefficient P p.1 * coefficient P p.2
      have hw : 0 ≤ W := Finset.sum_nonneg (fun _ _ =>
        mul_nonneg (coefficient_nonneg hP₀ _) (coefficient_nonneg hP₀ _))
      have hs' (p : Icc 0 T) : Bound (transported u D p) (V p) A (L-(i+1))
          (row K (terms K u f) i p) (J*W) :=
        diagonal_bound (F := fun j => terms K u f j p) (i := i) ha hb (hδ _ p.property)
          hh hR hC hP₀ hscale (hr _ p.property) hB (hO _ p.property) hext (hout _ p.property)
          hη ht (hp _ p.property) (hframe _ p.property) (hcost _ p.property) hi
          (fun j _ => hreg j p) (fun j _ => hsup j p)
          (fun j hj => ih j (by omega) (by omega) p)
      have hl : L-(i+1) ≤ L := Nat.sub_le _ _
      have hh' (s : ℝ) (hst : s ∈ Icc 0 T) (z : Point) (hz : z ∈ transported u D s)
          (e : Bool) : Higher (V s z) z (L-(i+1)) (fun y => component e (U s y)) (σ s) ε :=
        fun r hr₁ hr₂ => hhigh s hst z hz e r hr₁ (hr₂.trans hl)
      refine (duhamel_bound u hu hA (mul_nonneg hJ hw) hε (transport_small hT hε hsmall hl)
        (hrows i) hs' hσ hin hh' hgeo' q).weaken (zero_le_one.trans hA) ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hP hw

/-- Explicit performance of the finite approximation. The two estimates
are respectively at derivative orders k and k−1. -/
theorem expansion_bound (hK : K.Valid T) (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f)
    (hd : IsClosed D) (hs : tsupport f ⊆ D)
    (hA : 1 ≤ A) (hC : 0 < C) (hR : 0 ≤ R) (hscale : C*R ≤ A)
    (hext : ExteriorEstimate K.α C) (hh : 0 < h) (hB : 0 ≤ B)
    (hr : ∀ s ∈ Icc 0 T, K.δ s * h ≤ K.r s)
    (hσ : ∀ s ∈ Icc 0 T, 0 < σ s)
    (hin : ∀ s ∈ Icc 0 T, ∀ z ∈ transported u D s, ∀ v, PV.radius v ≤ σ s → v ∈ V s z)
    (hout : ∀ s ∈ Icc 0 T, ∀ z ∈ transported u D s, ∀ v ∈ V s z, ‖v‖ ≤ h*R*K.δ s)
    (hframe : ∀ s ∈ Icc 0 T, HasFrame (transported u D s) (V s) (K.δ s) h B)
    (hgeo : ∀ t s : Icc 0 T, s ≤ t → ∀ z ∈ transported u D t,
      ∀ v ∈ V t z, fderiv ℝ (flow u t s) z v ∈ V s (flow u t s z))
    (hε : 0 ≤ ε) (hsmall : T * (4 * (L:ℝ)^2 * ε * (1+ε)^L) ≤ 1)
    (hhigh : ∀ s ∈ Icc 0 T, ∀ z ∈ transported u D s, ∀ i : Bool,
      Higher (V s z) z L (fun y => component i (U s y)) (σ s) ε)
    (hη : 0 ≤ η) (ht : (1+η)^L ≤ 2)
    (hp : ∀ s ∈ Icc 0 T, Parallel (transported u D s) (V s) (K.δ s*h) η)
    (hJ : 0 ≤ J) (hcost : ∀ s ∈ Icc 0 T, |K.ν s| * price K.α h B A L ≤ J)
    (hP : 2*T*J ≤ P)
    (hbase : Bound (transported u D 0) (V 0) A L f 1)
    (hp₀ : 8*P ≤ 1/2) {k : ℕ} (hk : 1 ≤ k) (hL : L = k+n)
    (q : Icc 0 T) :
    Bound (transported u D q) (V q) A k (profile K u f n q) 4 ∧
    Bound (transported u D q) (V q) A (k-1) (remainder K (terms K u f) n q)
      (4 * J * ((n:ℝ)+1)^2 * (8*P)^n) := by
  have hT := u.positive.le
  have hP₀ := (show 0 ≤ 2*T*J by positivity).trans hP
  have hcoef (j : ℕ) (hj : j ≤ n) :=
    terms_bound hK u hu hf hd hs hA hC hR hscale hext hh hB hr hσ hin hout hframe hgeo
      hε hsmall hhigh hη ht hp hJ hcost hP hbase j (by omega) q
  have hreg (j : ℕ) (_ : j ≤ n) := terms_regular hK u hu hf j q
  have hsup (j : ℕ) (_ : j ≤ n) := terms_support K u hu hd hs j q
  constructor
  · exact profile_bound (F := fun j => terms K u f j q) (zero_le_one.trans hA)
      hP₀ hp₀ hreg (fun j hj => by rw [← hL]; exact hcoef j hj)
  obtain ⟨ha,hb,hδ,_,_,_,_,hO,_⟩ := hK
  exact discarded_bound (F := fun j => terms K u f j q) ha hb (hδ _ q.property)
    hh hR hC hP₀ hscale (hr _ q.property) hB (hO _ q.property) hext (hout _ q.property)
    hη ht (hp _ q.property) (hframe _ q.property) (hcost _ q.property)
    hJ (by linarith) hk hL.ge hreg hsup hcoef

end GsqgSingular.BareTangent
