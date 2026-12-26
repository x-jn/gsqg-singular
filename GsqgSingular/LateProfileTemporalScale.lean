/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileTemporal
public import GsqgSingular.LateProfileRatio
public import GsqgSingular.PacketBudgetScale

@[expose] public section

/-!
# Uniform temporal estimate on the actual moving scale

The precursor contribution is compared with the terminal amplitude
before discarding the early exponential. Thus the large jet price
does not multiply the active part.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set Filter Real
namespace GsqgSingular.LateProfile.Lattice.Instant
open Horizontal Horizontal.Capped LateGraph LateIteration Propagator StripTimes
open PacketBudget (linear_decay ballPower ballPower_ge updateCost_small rounds)

variable {α β l E B M d C b D : ℝ} {m c a : ℕ}

theorem active_cost (hd : 0 < d) (hβ : ballPower α m ≤ β) (c : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving, P.L = nextScale l → P.B = q l ^ c →
      P.η = jetRatio α P.L → d*nextScale l ≤ P.h*P.S →
      ∀ s : P.Time, P.w m s * P.L^(-β) ≤ 2*P.r₀ := by
  filter_upwards [linear_decay hd ((c*(m+1):ℕ):ℝ)] with l h
  intro P hL hB hη hh s
  have hε : epsilon l ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (show 0 ≤ nextScale l from P.Lpos.le.trans_eq hL) _))
  have h₀ := h.trans (pow_le_one₀ (epsilon_pos _).le hε)
  rw [Real.rpow_natCast,pow_mul,← hB] at h₀
  have h₁ : P.B^(m+1) * P.re ≤ P.r₀ := by
    change P.B^(m+1) * (P.r₀ * exp (P.h * -P.S)) ≤ _
    rw [mul_left_comm, mul_neg]
    rw [neg_mul] at h₀
    exact mul_le_of_le_one_right P.rpos.le
      ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hh))
        (pow_nonneg P.Bpos.le _)).trans h₀)
  have h₂ : P.L^(-77:ℝ)*P.r s ≤ P.r₀ := by
    refine (mul_le_of_le_one_left (P.r_pos _).le
      (rpow_le_one_of_one_le_of_nonpos P.large (by norm_num))).trans ?_
    exact (P.r_mono s.property.2).trans (by simp [Moving.r,amplitude])
  rw [two_mul]
  exact (graph_discount hβ hη s).trans (add_le_add h₁ h₂)

theorem total_cost (hd : 0 < d) (hβ : ballPower α m ≤ β)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M) (c : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving, P.L = nextScale l → P.B = q l ^ c →
      P.η = jetRatio α P.L → d*nextScale l ≤ P.h*P.S → ∀ s : P.Time,
        let N := rounds (PacketBudget.mass M l)
        2 * (B * log ((N:ℝ)+2)) * C * (P.w m s * P.L^(-2*β)) ≤ P.r₀ := by
  filter_upwards [active_cost hd hβ c,
    updateCost_small hM (by positivity : 0 ≤ 4*B*C) zero_lt_one] with l ha hu
  intro P hL hB' hη hh s N
  have hW := ha P hL hB' hη hh s
  have hlog : 0 ≤ log ((N:ℝ)+2) := log_nonneg
    (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have hu' : 4*B*log ((N:ℝ)+2)*C ≤ P.L := by
    rw [hL]
    unfold PacketBudget.updateCost at hu
    dsimp only [N]
    linarith only [hu,mul_nonneg hB hC]
  have hx : P.L^(-β) ≤ P.L⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le P.large (by linarith only [hβ,ballPower_ge α m])
  have hh' := Real.rpow_pos_of_pos P.Lpos (-β)
  calc
    _ = (2 * (B * log ((N:ℝ)+2)) * C * P.L^(-β)) * (P.w m s * P.L^(-β)) := by
      rw [show -2*β = -β + -β by ring,Real.rpow_add P.Lpos]
      ring
    _ ≤ (2 * (B * log ((N:ℝ)+2)) * C * P.L^(-β)) * (2*P.r₀) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (4*B*log ((N:ℝ)+2)*C * P.L^(-β)) * P.r₀ := by ring
    _ ≤ _ := mul_le_of_le_one_left P.rpos.le
      ((mul_le_mul hu' hx hh'.le P.Lpos.le).trans_eq (mul_inv_cancel₀ P.Lpos.ne'))

variable {e Q R : ℝ} {φ : ℝ → ℝ} {T : Type*}
  [NormedAddCommGroup T] [NormedSpace ℂ T]

theorem actual (hd : 0 < d) (hβ : ballPower α m ≤ β)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (I : Range) (w : StripProfile α e φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet e m (signedProfile φ) Q)
    (a c : ℕ) (E : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {G : Grid} {K Δ δ : ℝ} {hK : 0 ≤ K}
      (A₀ : Motion (nextScale l) E)
      (O : Observation (VerticalJet.domain e) m T)
      (S : Scheme (A₀.clock α a c) G (VerticalJet.domain e) m hK Δ)
      (r : Row (A₀.clock α a c) G K (VerticalJet.domain e) m),
      let P := A₀.clock α a c
      let N := rounds (PacketBudget.mass M l)
      A₀.c₀ = d → A₀.f ∈ Icc I.lo I.hi →
      S.scale = A₀.stretch α a c → S.full = A₀.full w hm hp a c →
      (∀ u, (P.Z O).mass (S.X u) ≤ C*P.Y O u) →
      (∀ i < N, CutBound G Δ (i+1) m K P.base B δ) →
      (∀ i < N, P.Y O (S.run r i).f ≤ (1/2:ℝ)^i * P.L^(-2*β)) →
      ∀ s : P.Time, s.val ∈ P.J →
      mass s (S.run r N).d ≤ mass s r.d + P.r₀ := by
  have hR := zero_le_one.trans I.one_le_ceiling
  have hD := operatorPrice_nonneg w hm hp hR
  filter_upwards [total_cost hd hβ hB (fee_nonneg hR hD hC) hM c] with l hu
  intro G K Δ δ hK A₀ O S r P N he hf hl hF hx hcut hy s hs
  have htime : d * nextScale l ≤ P.h * P.S := by
    rw [show P.h * P.S = A₀.c₀ * nextScale l from A₀.growth_duration α a c,he]
  have h₀ : P.r₀ * P.L^37 ≤ 1 := by
    change 1/P.L^78 * P.L^37 ≤ 1
    rw [one_div,inv_mul_eq_div,div_le_one (pow_pos P.Lpos _)]
    exact pow_le_pow_right₀ P.large (by decide)
  obtain ⟨hl',hF'⟩ := terminal w hm hp I A₀ hf a c s hs
  rw [← hl] at hl'
  rw [← hF] at hF'
  exact (iterates O s hs S r hl' hD hC (Real.rpow_pos_of_pos P.Lpos _).le hF' hx
    h₀ hB hcut hy).trans (add_le_add le_rfl (hu P rfl rfl rfl htime s))

end GsqgSingular.LateProfile.Lattice.Instant
