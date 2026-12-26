/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowClock
public import GsqgSingular.OldFlowPhysical

@[expose] public section

/-!
# Comparison with the old central stretching on a physical prefix

One may stop on either side of the entry time. The matrix hypotheses
are imposed only on the two spatial families, before averaging, and
only through the prescribed stopping time.
-/

noncomputable section
namespace GsqgSingular.OldFlow
set_option maxRecDepth 4096
open Set Real MeasureTheory Filter Stretch MovingFrame

variable {T a b t f K β β₁ κ ε B : ℝ} {s ν : ℝ → ℝ}
  {M D A : ℝ → Mat} {S : ℝ → Set Mat}

theorem LateClock.restrict (h : LateClock a T t f K s ν) (hb : b ∈ Icc a T) :
    LateClock a b t f K s ν := by
  have hs : Icc a b ⊆ Icc a T := Icc_subset_Icc_right hb.2
  exact ⟨hb.1,h.large,h.pos,h.small,h.rate,h.lower,fun _ hr => h.range _ (hs hr),
    fun _ hr => h.speed _ (hs hr),h.cont.mono hs,fun _ hr => (h.deriv _ (hs hr)).mono hs⟩

theorem LateClock.weight_bounds (h : LateClock a b t f K s ν)
    (hk : 0 ≤ κ) (hk' : κ ≤ K) (hsmall : (K+1)*t ≤ 1) :
    ∀ r ∈ Icc a b, t^100 ≤ weightAt κ t f s r ∧ weightAt κ t f s r ≤ 1 := by
  intro r hr
  obtain ⟨h₁,h₂,_⟩ := h.rho hr
  have hu := pow_le_of_le_one h.pos.le h.small (by decide : (39:ℕ) ≠ 0)
  have hv := pow_le_of_le_one h.pos.le h.small (by decide : (100:ℕ) ≠ 0)
  have hk₀ := zero_lt_one.trans_le h.large
  unfold weightAt scale
  refine ⟨le_add_of_nonneg_left (mul_nonneg hk h₁),?_⟩
  linarith only [mul_le_mul hk' (h₂.trans hu) h₁ hk₀.le,hv,hsmall]

theorem LateClock.relative_floor (h : LateClock a b t f K s ν)
    {η : ℝ} {x y : ℝ} (hη : t^100 ≤ η) (hsmall : t ≤ 1/2)
    (hx : 0 < x) (hy : -(t^350) ≤ y/x) : -η*x/2 ≤ y := by
  have hi : t^350 ≤ t^250*t^100 := by rw [← pow_add]
  have hle := (pow_le_of_le_one h.pos.le h.small (by decide : (250:ℕ) ≠ 0)).trans hsmall
  have ht := h.pos
  have he : t^350 ≤ η/2 := by
    linarith only [hi,mul_le_mul_of_nonneg_right hle (show 0 ≤ t^100 by positivity),hη]
  linarith only [(le_div_iff₀ hx).mp hy,mul_le_mul_of_nonneg_right he hx.le]

variable (F : Frame T M) (G : Frame T D)

/-- The entrywise tests of the old plateau, in physical time. -/
def WaveEntry (r t f K β β₁ ξ : ℝ) (s ν : ℝ → ℝ) (P : Mat) : Prop :=
  Expansion (localEntry F r P) K β β₁ (ν r) (wave t f (s r)) (t^30) (t^100) ξ

theorem wave_entry_iff {r ξ : ℝ} {P : Mat} (ht : 0 < t) :
    WaveEntry F r t f K β β₁ ξ s ν P ↔
      Expansion (localEntry F r P) K β β₁ (ν r) (ripple t f s r ^ 2) (t^30) (t^100) ξ := by
  unfold WaveEntry ripple
  rw [sq_sqrt (by unfold wave; positivity : 0 ≤ wave t f (s r))]

/-- The bound before invoking the asymptotic comparison of parameters. -/
def lateLoss (t : ℝ) : ℝ := 6 * exp 8 / (t^100)^2

theorem late_wave (ht : Icc a b ⊆ Icc 0 T) (hm : ContinuousOn M (Icc a b))
    (hd : ContinuousOn D (Icc a b)) (h : LateClock a b t f K s ν)
    (hp : Coefficients K β β₁ κ)
    (h₁ : (K+1)*t ≤ 1) (h₂ : t ≤ 1/2) (h₃ : 12*K^3*t^29 ≤ 1)
    (hs : ∀ r ∈ Icc a b, 0 < (relative F G r).1 ∧
      -(t^350) ≤ (relative F G r).2/(relative F G r).1)
    (hc : ∀ r ∈ Icc a b, WaveEntry F r t f K β β₁ 1 s ν (D r))
    (hw : ∀ r ∈ Icc a b, ∀ P ∈ S r, ∃ ξ, |ξ| ≤ 1 ∧ WaveEntry F r t f K β β₁ ξ s ν P) :
    CommonGrowth S G.g a b (lateLoss t) := by
  intro A hA
  have he := h.weight_bounds hp.pos.le hp.upper h₁
  have hpos := h.pos
  have hi : IntervalIntegrable (errorAt K t f s ν) volume a b :=
    h.error_cont.intervalIntegrable_of_Icc h.time
  unfold lateLoss
  rw [show (8:ℝ) = 8*1 by norm_num]
  refine growth_late F G (H := 1) (e := t^100) (η := weightAt κ t f s)
    (E := errorAt K t f s ν) (A := A) (z := fun r => ν r * β * weightAt κ t f s r)
    ht hm hd (h.weight_ac κ) (pow_pos hpos 100) he
    (fun r hr => ⟨(hs _ hr).1,h.relative_floor (he _ hr).1 h₂ (hs _ hr).1 (hs _ hr).2⟩)
    hi (fun _ _ hu huv hv => (h.integrated_error hu huv hv).trans h₃) ?_
  filter_upwards [h.monotone_weight hp.pos.le,hA] with r hη hD hr
  obtain ⟨hρ,hρ',hδ⟩ := h.rho hr
  have hδ' : t^30 ≤ 1 := pow_le_one₀ hpos.le h.small
  have hσ := pow_nonneg hpos.le 100
  have hσ' : t^100 ≤ 1 := pow_le_one₀ hpos.le h.small
  refine ⟨hη hr,?_,((wave_entry_iff F hpos).mp (hc r hr)).central
    hp (h.speed _ hr) hρ (hρ'.trans hδ) hδ' hσ hσ'⟩
  apply channel_hull F r (hD hr)
  intro P hP
  obtain ⟨ξ,hξ,hx⟩ := hw r hr P hP
  exact ((wave_entry_iff F hpos).mp hx).channel hp (h.speed _ hr) hρ
    (hρ'.trans hδ) hδ' hσ hσ' hξ

theorem early_wave (ht : Icc 0 a ⊆ Icc 0 T) (hm : ContinuousOn M (Icc 0 a))
    (hr : ∀ r s, 0 ≤ r → r ≤ s → s ≤ a → F.g r ≤ 2*F.g s)
    (hc : ∀ r ∈ Icc 0 a, ‖relative F G r - (1,0)‖ ≤ 1/2)
    (hb : 0 ≤ B) (he : 0 ≤ ε)
    (hs : ∀ r ∈ Ioo 0 a, ∀ P ∈ S r, Shear (localEntry F r P)
      (chi (M r) (F.e r)) B ε)
    (hsmall : shearCost B a*a*ε ≤ 1/2) :
    CommonGrowth S G.g 0 a (16*shearCost B a) := by
  intro A hA
  have h₁ := growth_early F G (A := A) ht hm hr hc hb he
  simp only [sub_zero] at h₁
  refine h₁ ?_ hsmall
  filter_upwards [hA,ae_interior 0 a] with r h' hi h
  exact shear_hull F r (h' h) (hs r (hi h))

end GsqgSingular.OldFlow
end
