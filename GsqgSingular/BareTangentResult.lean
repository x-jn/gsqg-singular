/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentInitial
public import GsqgSingular.BareTangentRates
public import GsqgSingular.BareTangentBudget

@[expose] public section

/-!
# The finite bare profile in the physical variables

The rate in this statement is the actual two-sided interior derivative,
with its one-sided values at zero and at the final time. The estimate is
on the residual of the equation with the moving compact kernel.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff
namespace GsqgSingular.BareTangent
open TorusFlow
open OldFlow (CommonGrowth)
open MovingFrame (Mat)
open PV.Convolution.Growth (Gevrey)
open Band (Bump)

variable {T a w r q h ρ ε η e B C : ℝ} {U : Velocity} {K : Parameters}
variable {φ : ℝ → ℝ} {m n : ℕ} {g : ℝ → ℝ} {D : ℝ → Set Mat}

def bareEstimate (K : Parameters) (u : Regular T U) (a q : ℝ) (m : ℕ)
    (f : Field) (S : Set Point) (F : Path) : Prop :=
  F 0 = f ∧
  Family (fun s : Icc 0 T => F s) ∧ Family (fun s : Icc 0 T => timeRate T F s) ∧
  (∀ s : Icc 0 T, ∀ k : ℕ, ∀ x, ∀ v : Fin k → Point,
    HasDerivWithinAt (fun t => iteratedFDeriv ℝ k (F t) x v)
      (iteratedFDeriv ℝ k (timeRate T F s) x v) (Icc 0 T) s) ∧
  (∀ V : Set Point, IsOpen V → ∀ c, (∀ x ∈ V, f x = c) →
    ∀ s : Icc 0 T, ∀ x ∈ transported u V s, F s x = c) ∧
  ∀ s : Icc 0 T,
    SmoothPeriodic (F s) ∧ Function.Even (F s) ∧ tsupport (F s) ⊆ transported u S s ∧
    scaled (K.δ s) 41 (F s) (q^493) ∧
    scaled (K.δ s) 40 (residual T a K U F s) (exp (-50000*q^m))

theorem bare (hK : K.Valid T) (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (ho : ∀ t ∈ Icc 0 T, ∀ x, U t (-x) = -U t x)
    (hφ : Bump e φ) (he : e ≤ 1/10) (hgev : Gevrey univ φ)
    (hG : CommonGrowth D g 0 T (q^5))
    (hg : ∀ t ∈ Icc 0 T, 0 < g t) (hg₀ : g 0 = 1)
    (hδ : ∀ s ∈ Icc 0 T, K.δ s = w / g s)
    (hν : ∀ s ∈ Icc 0 T, K.ν s = -(a / (K.δ s)^K.α))
    (hN : ∀ s ∈ Icc 0 T, |K.ν s| ≤ q^4)
    (hmask : ∀ s ∈ Icc 0 T, K.δ s * h ≤ K.r s)
    (hw : 0 < w) (hr : 2 ≤ r) (hs : w*r ≤ 1) (hh : 1 ≤ h) (hR : h*q^5 ≤ r)
    (hq : 2 ≤ q) (hm : 1 ≤ m) (hn : n = ⌈q^m⌉₊) (hT : T ≤ q)
    (hρ : 0 ≤ ρ) (hΩ : 1 ≤ q^6*((41+n:ℕ):ℝ)^2*(h*q^5))
    (hc : Chords u (copies (Metric.closedBall 0 (w*r))) D g w h (4*(q^6)^2*ρ))
    (hj : ∀ s ∈ Icc 0 T, ∀ z ∈ transported u (copies (Metric.closedBall 0 (w*r))) s,
      ScaledJets (U s) z (K.δ s) (q^6) ρ (41+n))
    (hε : 0 ≤ ε) (hε' : (1+q^5)*(q^6*((41+n:ℕ):ℝ)^2*(h*q^5))^2*ρ ≤ ε)
    (hsmall : T * (4 * ((41+n:ℕ):ℝ)^2 * ε * (1+ε)^(41+n)) ≤ 1)
    (hη : 0 ≤ η) (hη' : T*((q^5)^2*(4*h*q^5*(4*(q^6)^2*ρ)))*(h*q^5) ≤ η)
    (ht : (1+η)^(41+n) ≤ 2)
    (hB : 0 < B) (hB' : B ≤ q) (hext : ExteriorEstimate K.α B)
    (hC : 1 ≤ C) (hC' : C ≤ q)
    (hcore : ∀ k : ℕ, ∀ x, ‖iteratedFDeriv ℝ k (core φ) x‖ ≤ weight C k)
    (hconv : ((41:ℕ).factorial:ℝ)^4 * 4 ≤ q)
    (hgrowth : 8 * growthCost K.α q h n ≤ exp (-51000)) :
    bareEstimate K u a q m (seed φ w r) (copies (Metric.closedBall 0 (w*r)))
      (profile K u (seed φ w r) n) := by
  have hf := seed_regular hφ he hgev hw hr hs
  have heven := seed_even hφ he hw hr hs
  have hd := copies_closed (isCompact_closedBall (0:Point) (w*r))
  have hsup := seed_support hφ he hw hr
  refine ⟨initial K u _ _, profile_family hK u hu hf n,timeRate_family hK u hu hf n,
    profile_rate_jet hK u hu hf n,
    fun V hV c hcv s x hx => profile_plateau K u hu hV hcv n s hx,?_⟩
  intro s
  refine ⟨profile_regular hK u hu hf n s, profile_even hK u hu ho hf heven n s,
    profile_support K u hu hd hsup n s,?_⟩
  have hq' : 1 ≤ q := by linarith
  have hA : 1 ≤ q^6 := one_le_pow₀ hq'
  have hscale : B*q^5 ≤ q^6 := (mul_le_mul_of_nonneg_right hB' (by positivity :
      0 ≤ q^5)).trans_eq (pow_succ' q 5).symm
  have hCA : C ≤ q^6 := hC'.trans (le_self_pow₀ hq' (by decide))
  have hJ := unitCost_nonneg hK.2.1 (zero_le_one.trans hq') (zero_lt_one.trans_le hh) n
  have hcost (t) (ht : t ∈ Icc 0 T) :
      |K.ν t| * price K.α h (q^5) (q^6) (41+n) ≤ unitCost K.α q h n :=
    mul_le_mul_of_nonneg_right (hN t ht) (price_nonneg hK.2.1
      (zero_lt_one.trans_le hh) (by positivity) _ _)
  have hP : 2*T*unitCost K.α q h n ≤ growthCost K.α q h n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT zero_le_two) hJ
  obtain ⟨h₁,h₂⟩ := concrete_bound (k := 41) (n := n) hK u hu hf hd hsup hG
    (by positivity) hw hh hg hg₀ hδ hν hmask (by positivity) hc (by positivity) hρ hΩ hj
    hε hε' hsmall hη hη' ht hA hB hscale hext
    (seed_bound hφ he hgev hw hr hs hR hC hCA hcore _ _) hJ hcost hP
    (hgrowth.trans growth_half) (by decide) rfl s
  exact ⟨h₁.mono (low_conversion hq hconv le_rfl),
    h₂.mono (residual_upper hq hconv hJ rfl hgrowth hm hn)⟩

end GsqgSingular.BareTangent
