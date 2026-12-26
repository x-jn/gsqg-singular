/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartInputs
public import GsqgSingular.LateStartLinearBudget

@[expose] public section

/-!
# Uniform bounds for the clock and the finite list of coefficients
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open Moving.Stretch (data changeCost)
open StripTimes PacketBudget Filter Propagator

variable {P : Moving} {α ε Q E Ω R J A U : ℝ} {φ : ℝ → ℝ} {m i : ℕ}

structure ClockCosts (P : Moving) (S : P.Stretch) (D : KernelData ε m)
    (R : ℝ) (y z : ℝ) : Prop where
  scale : S.maxScale^m ≤ R
  source : P.yCost m ≤ R
  shift : S.shiftCost m D.cost 1 ≤ R
  tail : S.oneCost m (D.cutoffCost (1/2)) ≤ R
  full : y ≤ R
  shear : z + 1 ≤ R

structure ConstantCosts (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (I : LateGraph.Range) (J : ℝ) : Prop where
  scale : I.ceiling^m ≤ J
  lower : I.lo⁻¹ ≤ J
  outer : outerCost m ≤ J
  product : productCost m ≤ J
  kernel : (data w hm hp).cost ≤ J
  cutoff : (data w hm hp).cutoffCost (1/2) ≤ J
  quadratic : quadCost (data w hm hp) ≤ J
  variation : changeCost w hm hp I.ceiling ≤ J
  major : majorCost m ≤ J
  jet : (2:ℝ)^(m+1)-1 ≤ J
  height : ‖w.heightJet m‖ ≤ J
  frozen : I.ceiling^m * ((data w hm hp).cost * 2^m * 8) * I.ceiling^m ≤ J

variable (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (I : LateGraph.Range)

theorem constant_costs :
    ∀ᶠ l : ℝ in atTop, ConstantCosts w hm hp I (nextScale l^2) := by
  have h := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_next
  filter_upwards [h.eventually_ge_atTop (I.ceiling^m),h.eventually_ge_atTop (I.lo⁻¹),
    h.eventually_ge_atTop (outerCost m),h.eventually_ge_atTop (productCost m),
    h.eventually_ge_atTop (data w hm hp).cost,
    h.eventually_ge_atTop ((data w hm hp).cutoffCost (1/2)),
    h.eventually_ge_atTop (quadCost (data w hm hp)),
    h.eventually_ge_atTop (changeCost w hm hp I.ceiling),
    h.eventually_ge_atTop (majorCost m),h.eventually_ge_atTop ((2:ℝ)^(m+1)-1),
    h.eventually_ge_atTop ‖w.heightJet m‖,
    h.eventually_ge_atTop (I.ceiling^m * ((data w hm hp).cost * 2^m * 8) * I.ceiling^m)]
    with l a b c d e f g j k p q r
  exact ⟨a,b,c,d,e,f,g,j,k,p,q,r⟩

theorem clock_costs (b c : ℕ) :
    ∃ n : ℕ, ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi →
      ∀ R : ℝ, q l ^ n ≤ R →
        ClockCosts (A.clock α b c) (A.stretch α b c) (data w hm hp)
          R (A.full w hm hp b c).cost ‖A.shearPath‖ := by
  obtain ⟨i,hi⟩ := (I.bound_scale (E := E) α b c).pow m
  obtain ⟨j,hj⟩ := I.bound_source (E := E) α b c m
  obtain ⟨k,hk⟩ := I.bound_shift (E := E) α b c m (data w hm hp).cost_nonneg
  obtain ⟨p,hp'⟩ := I.bound_one (E := E) α b c m
    ((data w hm hp).cutoffCost_nonneg (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨r,hr⟩ := I.bound_operator (E := E) w hm hp b c
  obtain ⟨s,hs⟩ := (I.bound_shear (E := E)).add (I.bound_const zero_le_one)
  let n := i+j+k+p+r+s
  refine ⟨n,?_⟩
  filter_upwards [hi,hj,hk,hp',hr,hs] with l hi hj hk hp' hr hs A hA R hR
  have mono {x : ℝ} {a : ℕ} (hx : 0 ≤ x ∧ x ≤ q l^a) (ha : a ≤ n) : x ≤ R :=
    hx.2.trans ((pow_le_pow_right₀ (q_ge_one l) ha).trans hR)
  exact ⟨mono (hi A hA) (by unfold n; omega),mono (hj A hA) (by unfold n; omega),
    mono (hk A hA) (by unfold n; omega),mono (hp' A hA) (by unfold n; omega),
    mono (hr A hA) (by unfold n; omega),mono (hs A hA) (by unfold n; omega)⟩

variable {θ e δ y z : ℝ} {S : P.Stretch} {D : KernelData ε m}

theorem ClockCosts.early (hc : ClockCosts P S D R y z) : P.D ≤ R :=
  (le_add_of_nonneg_left (mul_nonneg (inv_pos.mpr P.rpos).le (outerCost_pos m).le)).trans hc.source

theorem ClockCosts.double (hc : ClockCosts P S D R y z) (h : Margins P R J e δ θ) :
    outerCost m + P.D * P.re ≤ R := by
  have hr := (one_le_inv₀ P.rpos).mpr h.small_late
  have he := h.earlyRadius.trans h.small
  exact (add_le_add (le_mul_of_one_le_left (outerCost_pos _).le hr)
    (mul_le_of_le_one_right P.Dpos.le he)).trans hc.source

variable {d Δ B : ℝ}

theorem shear_bounds {L : ℝ} (A : Motion L E) (b c : ℕ)
    (Bhat : C(Icc A.s (0:ℝ),ℝ))
    (h : Margins (A.clock α b c) R J e δ θ) (h₀ : Motion.distance L ≤ δ)
    (ha : ‖A.shearPath‖ + 1 ≤ R) (hb : ‖A.shearPath - Bhat‖ ≤ e^2) :
    ‖A.shearPath - Bhat‖ ≤ e ∧ ‖Bhat‖ ≤ R ∧
      ∀ t : (A.clock α b c).Time, (t:ℝ) ∈ (A.clock α b c).J → |Bhat t| ≤ J*δ := by
  have hd := hb.trans (pow_le_of_le_one h.early.2.1 h.small (by decide))
  refine ⟨hd,?_,?_⟩
  · have hh := norm_sub_le A.shearPath (A.shearPath - Bhat)
    rw [sub_sub_cancel] at hh
    exact hh.trans ((add_le_add le_rfl (hd.trans h.small)).trans ha)
  · intro t ht
    have he : |A.B t - Bhat t| ≤ δ :=
      ((A.shearPath-Bhat).norm_coe_le_norm t).trans (hd.trans h.tiny')
    have hf := (A.terminal_point (α := α) b c t ht).2.trans h₀
    have hh := abs_sub (A.B t) (A.B t - Bhat t)
    rw [sub_sub_cancel] at hh
    exact hh.trans ((add_le_add hf he).trans ((two_mul δ).symm.le.trans
      (mul_le_mul_of_nonneg_right h.two h.late.2.1)))

theorem remote_bounds (α : ℝ) (hd : 1 ≤ d) (hΔ : 0 < Δ) (hB : 0 ≤ B)
    (hR : B ≤ R) (ht : d/Δ + d^(-(α-1)) ≤ e) :
    B/Δ ≤ R*e ∧ d^(-(α-1)) ≤ e := by
  have hd₀ := zero_lt_one.trans_le hd
  have hu := Real.rpow_pos_of_pos hd₀ (-(α-1))
  refine ⟨?_,(le_add_of_nonneg_left (div_nonneg hd₀.le hΔ.le)).trans ht⟩
  rw [div_eq_mul_one_div]
  exact mul_le_mul hR ((div_le_div_of_nonneg_right hd hΔ.le).trans
    ((le_add_of_nonneg_right hu.le).trans ht)) (by positivity) (hB.trans hR)

theorem clock_distance {L : ℝ} (hQ : Hyperplane.scaleQ L ^ (-(1/4):ℝ) ≤ δ) :
    Motion.distance L ≤ δ :=
  (Real.rpow_le_rpow_of_exponent_le (Hyperplane.scaleQ_ge_one L)
    (by norm_num : (-(1/2):ℝ) ≤ -(1/4))).trans hQ

end GsqgSingular.LateStart
