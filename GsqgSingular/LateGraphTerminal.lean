/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphVariation
public import GsqgSingular.LateGraphScale

@[expose] public section

/-!
# Frozen linear term at the terminal frequency

The estimate on J includes both the prefactor f/λ and the signed shear.
The full-to-finite range error and the coarse bound also work on I.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter Real
open scoped ENNReal
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet Capped StripTimes Propagator Hyperplane PacketBudget

variable {P : Moving} {α ε Q M K d η : ℝ} {φ χ : ℝ → ℝ} {m : ℕ} {G : Grid}
  (w : StripProfile α ε φ) (hm : 0 < m)
  (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)

namespace Moving.Stretch

def changeCost (M : ℝ) :=
  (variation (data w hm hp) M + ordinary (data w hm hp).full M) * M +
    (2^(m+1)-1) * ‖w.heightJet m‖

theorem changeCost_nonneg (hM : 0 ≤ M) : 0 ≤ changeCost w hm hp M :=
  add_nonneg (mul_nonneg (add_nonneg (variation_nonneg _ hM) (ordinary_nonneg _ hM)) hM)
    (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (norm_nonneg _))

variable (S T : Stretch P) (B : C(P.Time,ℝ))

theorem drop_shear (k : ℝ) (u : Path P ε m) (t : P.Time) :
    (T.full w hm hp 0).atMode k u t = (T.kernel (data w hm hp).full).atMode k u t := by
  rw [full,T.operator_at]
  have h : shear w m (0 : C(P.Time,ℝ)) t = 0 := by
    change ((0:ℝ):ℂ) • w.heightJet m = 0
    rw [Complex.ofReal_zero,zero_smul]
  rw [h,map_zero,zero_apply,sub_zero]

theorem single_change (k : ℝ) (u : Path P ε m) (t : P.Time) (hM : 1 ≤ M)
    (h₁ : S.lam t ≤ M) (h₂ : 1 ≤ M*S.lam t)
    (h₃ : T.lam t ≤ M) (h₄ : 1 ≤ M*T.lam t)
    (hr : T.lam t / S.lam t ∈ Icc (1/2:ℝ) 2)
    (hη : 0 ≤ η) (hd : |T.lam t - S.lam t| ≤ η) (hB : |B t| ≤ η) :
    A 1 k ((S.full w hm hp B).atMode k u t -
      S.ratio T t • (T.full w hm hp 0).atMode k u t) ≤
      changeCost w hm hp M * η * A 1 k (u t) := by
  have hd' : |T.lam t - S.lam t| ≤ M*η * S.lam t :=
    hd.trans ((le_mul_of_one_le_left hη h₂).trans_eq (by ring))
  rw [T.drop_shear w hm hp,full,S.operator_at,sub_right_comm]
  refine (A_minus _ _ _).trans ?_
  have hh := S.ratios T (data w hm hp) k u t hM h₁ h₂ h₃ h₄ hr
    (mul_nonneg (zero_le_one.trans hM) hη) hd'
  have hb : ‖shear w m B t‖ ≤ η * ‖w.heightJet m‖ := by
    change ‖(B t:ℂ) • w.heightJet m‖ ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  have hs := A_prod zero_le_one 0 k (shear w m B t) (u t)
  rw [zero_add,A_zero_freq] at hs
  have hv := hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) (A_nonneg zero_le_one ..))
  exact (add_le_add hh hv).trans_eq (by rw [changeCost]; ring)

theorem finite_slice {χ : ℝ → ℝ} (hχ : GraphKernel.Window χ) (hd : 0 < d)
    (U : Set ℝ) (u : P.Paths G K (domain ε) m) :
    P.sliceMass U
      ((S.truncated w hm hp B hχ d).act G K u - (S.full w hm hp B).act G K u) ≤
      S.oneCost m ((data w hm hp).cutoffCost (1/2)) * d ^ (-(α-1)) * P.sliceMass U u := by
  have h := Diagonal.close_slice U _ _
    (S.oneCost_nonneg ((data w hm hp).cutoffCost_nonneg (half_pos hd)) m)
    (S.operator_close (data w hm hp) (shear w m B) hχ hd) u
  rw [S.tailCost_power (data w hm hp) hd] at h
  exact h

end Moving.Stretch

namespace Range

def ceiling (I : Range) := 1 + I.hi + I.lo⁻¹

theorem one_le_ceiling (I : Range) : 1 ≤ I.ceiling :=
  (le_add_of_nonneg_right (I.pos.le.trans I.upper)).trans
    (le_add_of_nonneg_right (inv_nonneg.mpr I.pos.le))

theorem ceiling_lower (I : Range) {x : ℝ} (hx : I.lo ≤ x) : 1 ≤ I.ceiling * x := by
  have h : 1 ≤ I.lo⁻¹ * x := by
    rw [inv_mul_eq_div,one_le_div I.pos]
    exact hx
  exact h.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (add_nonneg zero_le_one (I.pos.le.trans I.upper))) (I.pos.le.trans hx))

theorem ceiling_upper (I : Range) : I.hi + 1 ≤ I.ceiling := by
  rw [add_comm]
  exact le_add_of_nonneg_right (inv_nonneg.mpr I.pos.le)

end Range

namespace Motion
open Moving (Stretch)

variable {L E : ℝ} (I : Range) (A : Motion L E) (b c : ℕ)
  (T : Stretch (A.clock α b c))

def distance (L : ℝ) := (scaleQ L) ^ (-(1/2):ℝ)

theorem distance_pos (L : ℝ) : 0 < distance L :=
  Real.rpow_pos_of_pos (scaleQ_pos _) _

theorem distance_small (L : ℝ) : distance L ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (scaleQ_ge_one _) (by norm_num)

theorem distance_eventually : ∀ᶠ L : ℝ in atTop, distance L ≤ I.lo :=
  ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp scaleQ_tendsto).eventually
    (ge_mem_nhds I.pos)

theorem terminal_point (t : (A.clock α b c).Time) (ht : (t:ℝ) ∈ (A.clock α b c).J) :
    |A.lam t - A.f| ≤ distance L ∧ |A.B t| ≤ distance L := by
  have hs : -FirstScale.duration A.c₀ A.f L ≤ (t:ℝ) := ht.1
  have h := A.law.terminal t ⟨by linarith only [hs,A.time_pos],ht.2⟩
  have hp := (A.law.pos t t.property).2
  rw [abs_of_pos hp]
  exact ⟨(le_add_of_nonneg_right hp.le).trans h,
    (le_add_of_nonneg_left (abs_nonneg _)).trans h⟩

theorem late_slice (hf : A.f ∈ Icc I.lo I.hi) (hd : distance L ≤ I.lo)
    (ht : ∀ t, T.lam t = A.f) (u : (A.clock α b c).Paths G K (domain ε) m) :
    (A.clock α b c).sliceMass (A.clock α b c).J
      ((A.full w hm hp b c).act G K u -
        (Capped.clock G (ENNReal.ofReal K) (A.clock α b c).W (domain ε) m
          ((A.stretch α b c).ratio T)).map ((T.full w hm hp 0).act G K u)) ≤
      Stretch.changeCost w hm hp I.ceiling * distance L *
        (A.clock α b c).sliceMass (A.clock α b c).J u := by
  have h₀ := zero_le_one.trans I.one_le_ceiling
  refine Moving.Diagonal.clock_slice (A.clock α b c).J (A.full w hm hp b c)
    (T.full w hm hp 0) ((A.stretch α b c).ratio T)
    (mul_nonneg (Stretch.changeCost_nonneg w hm hp h₀) (distance_pos L).le) ?_ u
  intro k v t ht'
  obtain ⟨h₁,h₂⟩ := A.terminal_point (α := α) b c t ht'
  have ha : A.lam t ≤ A.f + distance L := by linarith only [(abs_le.mp h₁).2]
  have hb := A.lower t
  have hc : A.lam t ≤ I.ceiling :=
    ha.trans ((add_le_add hf.2 (distance_small L)).trans I.ceiling_upper)
  have hq : A.f / A.lam t ∈ Icc (1/2:ℝ) 2 := by
    have hv := (A.law.pos t t.property).1
    rw [mem_Icc,le_div_iff₀ hv,div_le_iff₀ hv]
    constructor <;> linarith only [hb,ha,hf.1,hd,hv]
  apply (A.stretch α b c).single_change w hm hp T A.shearPath k v t I.one_le_ceiling
    hc (I.ceiling_lower (hf.1.trans hb))
  · rw [ht]
    exact hb.trans hc
  · rw [ht]
    exact I.ceiling_lower hf.1
  · rw [ht]
    exact hq
  · exact (distance_pos L).le
  · rw [ht,abs_sub_comm]
    exact h₁
  · exact h₂

end Motion
end GsqgSingular.LateGraph
