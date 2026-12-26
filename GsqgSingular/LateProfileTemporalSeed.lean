/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileDiagonal
public import GsqgSingular.CarrierPrincipalDynamics
public import GsqgSingular.CarrierPrincipalClock
public import GsqgSingular.CarrierPrincipalMotion
public import GsqgSingular.CarrierStripMasses
public import GsqgSingular.LateStartMask

@[expose] public section

/-!
# The derivative of the initial packet in the moving clock

The principal primitive is evaluated with the genuine generator.
For the tail one estimates the differentiated coefficients directly.
This retains the small factor from the quadratic amplitude.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 165000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
open Set Filter Real
open scoped ENNReal
namespace GsqgSingular.LateProfile.Lattice.Instant
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator
open Carrier Carrier.Lift Carrier.Lift.Allowance
open PreparedYoung.Packet (win series predicted norm_win norm_series)
open PacketBudget (coefficientData)
open scoped LateGraph.Moving

variable {P : Moving} {α e L E K B c Q Δ R M : ℝ} {φ : ℝ → ℝ}
    {G : Grid} {p m a b i : ℕ} {D : coefficientData}
    {f : ℝ → ℂ} {Z : Coeff}

theorem bundle_price (hφ : Band.Bump e φ) (hB : 0 ≤ B)
    (hd : ∀ j, ∀ z ∈ pairs p, 0 ≤ D j z) (α R : ℝ) (m : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (P : Moving), P.f ≤ R → P.r₀ ≤ P.L^(-78:ℝ) →
      ∀ {f : ℝ → ℂ} {Z : Coeff} (s : Solution α e P.f (P.L^(-40:ℝ)) φ f p Z)
        (r : Region α e P.f φ), Resolves α e P.f (P.L^(-40:ℝ)) φ →
        Entries p e (P.L^(-40:ℝ)) Z D →
      ∀ {G : Grid} {K c Δ : ℝ}, ∀ hK : 0 ≤ K,
        CutBound G Δ 0 m K P.base B c →
        ‖series (P.admissible hK) Δ p
          (fun j => (P.f:ℂ) • shellPath P G K m (s.bundle_regular r) j)‖ ≤ H := by
  obtain ⟨Q₁,hq⟩ := GraphKernel.signed_profileJet hφ (m+1)
  let W := max 1 R
  let V := primitiveCharge p α W Q₁ W D m
  have h₁ : 1 ≤ W := le_max_left _ _
  have hW := zero_le_one.trans h₁
  have hV : 0 ≤ V := primitiveCharge_nonneg p α Q₁ W D m hW
  let X := powers (B * log 2) p * (W * V)
  refine ⟨max 0 X,le_max_left _ _,?_⟩
  intro P hP hr f Z s r res hc G K c Δ hK hb
  have hw := hP.trans (le_max_right 1 R)
  have hμ := Real.rpow_pos_of_pos P.Lpos (-40)
  have hu : P.r₀ ≤ 1 := hr.trans
    (Real.rpow_le_one_of_one_le_of_nonpos P.large (by norm_num))
  have hq₁ : 0 ≤ B * log 2 := mul_nonneg hB (log_nonneg (by norm_num))
  refine (norm_series _ hb hB p _).trans (le_trans ?_ (le_max_right _ _))
  refine price_sum (p := p) (u := W * V) (a := fun j => (B*log 2)^j) (fun _ => pow_nonneg hq₁ _) ?_
  intro j hj
  have hpair := degree_pair (integers G) m s r res hw P.large hd hc (V := square P)
    (fun _ => h₁) (radius_le P hw) (amp_weight P) (amp_limit P hr) hj P.fpos hq
  have hprice := (shell_prices P G K m (s.bundle_regular r)
    ((le_add_of_nonneg_right (mul_nonneg hμ.le (norm_nonneg _))).trans hpair)).1
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg P.fpos.le]
  exact mul_le_mul hw (hprice.trans (mul_le_of_le_one_left hV hu)) (norm_nonneg _) hW

variable (w : StripProfile α e φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet e m (signedProfile φ) Q)
    (I : Range) (A₀ : Motion L E) (a b : ℕ)

theorem principal_price (hK : 0 ≤ K)
    (hb : CutBound G Δ 0 m K (A₀.clock α a b).base B c)
    (hB : 0 ≤ B) (hf : A₀.f ∈ Icc I.lo I.hi)
    {u : Jet (domain e) m} {U : C((A₀.clock α a b).Time,Jet (domain e) m)}
    (h : Principal.InTime (A₀.clock α a b) i u U) (hu : ‖u‖ ≤ M) :
    let P := A₀.clock α a b
    let V := Principal.rate w A₀.scalePath A₀.shearPath U
    P.sliceMass P.J (win (P.admissible hK) Δ
      (Principal.primitive G (ENNReal.ofReal K) P.W w.width w.thin V)) ≤
      (B*log 2) * (I.ceiling * operatorPrice w hm hp I.ceiling *
        (2*exp I.hi*2^m*(1+M))) := by
  intro P V
  let d := LateStart.Clip.late P
  let A := Principal.ell G (ENNReal.ofReal K) P.W w.width w.thin U
  let T := Principal.primitive G (ENNReal.ofReal K) P.W w.width w.thin V
  have hM := (norm_nonneg _).trans hu
  have hC := zero_le_one.trans I.one_le_ceiling
  have hD := operatorPrice_nonneg w hm hp hC
  have hA : P.sliceMass P.J A ≤ 2 * exp I.hi * 2^m * (1+M) := by
    refine Principal.slice_bound w.width w.thin G P U hf.2 (by positivity) ?_
    intro t ht
    rw [P.allowance_late ht.1]
    exact h.late (Hyperplane.scaleQ_ge_one L) hu t ht
  have hT : P.sliceMass P.J T ≤
      I.ceiling * operatorPrice w hm hp I.ceiling * P.sliceMass P.J A := by
    refine P.sliceMass_transfer _ (mul_nonneg hC hD) _ _ fun j t ht => ?_
    obtain ⟨hl,hf'⟩ := terminal w hm hp I A₀ hf a b t ht
    have hk := Principal.derivative_coefficient w.width w.thin G K (A₀.stretch α a b)
      w hm hp A₀.shearPath U j t
    change coeff T j t = _ at hk
    rw [hk,A_smul,Complex.norm_real,Real.norm_of_nonneg ((A₀.stretch α a b).pos t).le,
      Moving.Diagonal.coefficient,mul_assoc]
    exact mul_le_mul hl (hf' _ _) (A_nonneg zero_le_one ..) hC
  have hwin : P.sliceMass P.J (win (P.admissible hK) Δ T) ≤ B * log 2 * P.sliceMass P.J T := by
    rw [← d.exact_norm,← d.exact_norm,win,d.mask_commute hK hb.summable]
    exact norm_win _ hb _
  exact hwin.trans (mul_le_mul_of_nonneg_left
    (hT.trans (mul_le_mul_of_nonneg_left hA (mul_nonneg hC hD)))
    (mul_nonneg hB (Real.log_nonneg (by norm_num))))

include hm hp in
theorem seed_price (hB : 0 ≤ B) (hd : ∀ j, ∀ z ∈ pairs p, 0 ≤ D j z) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L E : ℝ} (A₀ : Motion L E) (a b : ℕ),
      let P := A₀.clock α a b
      A₀.f ∈ Icc I.lo I.hi →
      ∀ {f : ℝ → ℂ} {Z : Coeff} (s : Solution α e P.f (P.L^(-40:ℝ)) φ f p Z)
        (r : Region α e P.f φ), Resolves α e P.f (P.L^(-40:ℝ)) φ →
        Entries p e (P.L^(-40:ℝ)) Z D →
      ∀ {G : Grid} {K c Δ : ℝ}, ∀ hK : 0 ≤ K,
        CutBound G Δ 0 m K P.base B c →
      ∀ {u : Jet (domain e) m} {U : C(P.Time,Jet (domain e) m)} {i : ℕ},
        Principal.InTime P i u U → ‖u‖ ≤ M →
        let V := Principal.rate w A₀.scalePath A₀.shearPath U
        P.sliceMass P.J
          (predicted (P.admissible hK) Δ p
            (Principal.primitive G (ENNReal.ofReal K) P.W w.width w.thin V)
            (fun j => (P.f:ℂ) • shellPath P G K m (s.bundle_regular r) j)) ≤ C := by
  obtain ⟨H,_,hb⟩ := bundle_price w.bump hB hd α I.hi m
  let X := B*log 2 * (I.ceiling * operatorPrice w hm hp I.ceiling *
    (2*exp I.hi*2^m*(1+M)))
  refine ⟨max 0 (X+H),le_max_left _ _,?_⟩
  intro L E A₀ a b P hf f Z s r res hc G K c Δ hK hcut u U i hi hu V
  have hh := hb P hf.2 (Principal.terminal A₀ a b α).le s r res hc hK hcut
  have hl := principal_price w hm hp I A₀ a b hK hcut hB hf hi hu
  have hsum (x y : P.Paths G K (domain e) m) :
      P.sliceMass P.J (x+y) ≤ P.sliceMass P.J x + P.sliceMass P.J y := by
    simp only [← (LateStart.Clip.late P).exact_norm,LateStart.Clip.apply,map_add]
    exact norm_add_le _ _
  unfold predicted
  exact (hsum _ _).trans ((add_le_add hl ((P.sliceMass_le _ _).trans hh)).trans
    (le_max_right _ _))

end GsqgSingular.LateProfile.Lattice.Instant
