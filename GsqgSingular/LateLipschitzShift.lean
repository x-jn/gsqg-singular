/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphCompare
public import GsqgSingular.PacketBudgetGeometry
public import GsqgSingular.GraphKernelStrong
public import GsqgSingular.Horizontal.LatticeGraph
public import GsqgSingular.Horizontal.LatticeTau

@[expose] public section

/-!
# Energy transfer in the moving packet

For one background factor within a quarter of either carrier, the free
slot cannot be discounted when the output is in the narrow band. For
each additional factor the whole loss L⁵ fits inside its small amplitude.
This permits summing all orders with a single scalar majorant, without
removing any tuples from the full frequency lattice.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateLipschitz
open scoped LateGraph.Moving
open LateGraph Propagator Horizontal.Capped

variable {P : Moving} {m : ℕ} {L k x : ℝ}

/-- Loss on the background frequency of a single interaction. -/
def fee (L x : ℝ) := if abs (|x|-1) ≤ 1/4 then 1 else L^5

theorem fee_range (hL : 1 ≤ L) (x : ℝ) : 1 ≤ fee L x ∧ fee L x ≤ L^5 := by
  have h : 1 ≤ L^5 := one_le_pow₀ hL
  unfold fee
  split
  · exact ⟨le_rfl,h⟩
  · exact ⟨h,le_rfl⟩

theorem separation (hμ : 1/L^40 < 1/4) (hk : abs (|k+x|-1) ≤ 1/L^40)
    (hx : abs (|x|-1) ≤ 1/4) :
    2/L^40 ≤ abs (|k|-1) := by
  obtain ⟨e,he,hd⟩ : ∃ e : ℝ, |e| = 1 ∧ |x+e| ≤ 1/4 := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h] at hx
      exact ⟨-1,by norm_num,by rwa [← sub_eq_add_neg]⟩
    · rw [abs_of_nonpos h] at hx
      exact ⟨1,abs_one,by rwa [show -x-1 = -(x+1) by ring,abs_neg] at hx⟩
  obtain ⟨ha,hb⟩ := PacketBudget.shifted_input hμ hk hd he
  rw [show k+x+e-(x+e) = k by ring] at hb
  exact (show 2/L^40 = 2*(1/L^40) by ring).trans_le (ha.le.trans hb)

theorem energy_transfer (hL : 1 ≤ L) (hμ : 1/L^40 < 1/4) (k x : ℝ) :
    L * energyRate L (k+x) ≤ fee L x * discount L k := by
  have hp := zero_lt_one.trans_le hL
  have hd := (discount_range hL k).1
  rw [energyRate]
  split
  · rename_i hk
    rw [mul_one_div,div_self hp.ne',fee]
    split
    · rename_i hx
      rw [discount_far hL (separation hμ hk hx),mul_one]
    · exact (show 1 = L^5 * (1/L^5) by field_simp).trans_le
        (mul_le_mul_of_nonneg_left hd (by positivity))
  calc
    _ = 1/L^16 := by field_simp
    _ ≤ 1/L^5 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hL (by decide : 5 ≤ 16))
    _ ≤ _ := hd.trans (le_mul_of_one_le_left (discount_pos hL k).le (fee_range hL x).1)

def growth (P : Moving) := P.L^5 * P.r₀

theorem growth_pos (P : Moving) : 0 < growth P := mul_pos (pow_pos P.Lpos _) P.rpos

theorem amplitude_le (P : Moving) : P.r₀ ≤ growth P :=
  le_mul_of_one_le_left P.rpos.le (one_le_pow₀ P.large)

/-- The three comparisons needed of a background coefficient. Here h
already includes the analytic multiplier and the strong vertical norm. -/
def Charge (P : Moving) (m : ℕ) (t x h g : ℝ) : Prop :=
  0 ≤ h ∧ 0 ≤ g ∧ h ≤ P.r₀ * g ∧
  (t ∈ P.I → P.L * P.D * P.jetCost m * h ≤ P.Γ * g) ∧
  (t ∈ P.J → fee P.L x * P.v t * h ≤ P.r₀ * P.r t * g)

namespace Charge
variable {t h g y d a : ℝ}

theorem mono (H : Charge P m t x h g) {h' g' : ℝ}
    (hh' : 0 ≤ h') (hb : h' ≤ h) (hg : g ≤ g') : Charge P m t x h' g' := by
  have hL := P.Lpos
  have hD := P.Dpos
  have hj := P.jetCost_pos m
  exact ⟨hh',H.2.1.trans hg,hb.trans (H.2.2.1.trans
      (mul_le_mul_of_nonneg_left hg P.rpos.le)),
    fun ht => (mul_le_mul_of_nonneg_left hb (by positivity)).trans ((H.2.2.2.1 ht).trans
      (mul_le_mul_of_nonneg_left hg P.Γpos.le)),
    fun ht => (mul_le_mul_of_nonneg_left hb (mul_nonneg
      (zero_le_one.trans (fee_range P.large _).1) (P.v_pos _).le)).trans
        ((H.2.2.2.2 ht).trans (mul_le_mul_of_nonneg_left hg
          (mul_nonneg P.rpos.le (P.r_pos _).le)))⟩

theorem add (H : Charge P m t x h g) (A : Charge P m t x d a) :
    Charge P m t x (h+d) (g+a) := by
  refine ⟨add_nonneg H.1 A.1,add_nonneg H.2.1 A.2.1,?_,fun ht => ?_,fun ht => ?_⟩
  · rw [mul_add]
    exact add_le_add H.2.2.1 A.2.2.1
  · rw [mul_add,mul_add]
    exact add_le_add (H.2.2.2.1 ht) (A.2.2.2.1 ht)
  · rw [mul_add,mul_add]
    exact add_le_add (H.2.2.2.2 ht) (A.2.2.2.2 ht)

/-- The first slot may be any small background coefficient. The second
keeps its sharp energy bound. -/
theorem mul (H : Charge P m t x h g) (A : Charge P m t y d a) :
    Charge P m t (x+y) (h*d) (growth P * g * a) := by
  have hh := H.2.2.1.trans (mul_le_mul_of_nonneg_right (amplitude_le P) H.2.1)
  have hp := mul_nonneg (growth_pos P).le H.2.1
  refine ⟨mul_nonneg H.1 A.1,mul_nonneg hp A.2.1,?_,fun ht => ?_,fun ht => ?_⟩
  · exact (mul_le_mul hh A.2.2.1 A.1 hp).trans_eq (by ring)
  · have hn := mul_nonneg (mul_nonneg (mul_nonneg P.Lpos.le P.Dpos.le)
      (P.jetCost_pos m).le) A.1
    rw [mul_left_comm]
    exact (mul_le_mul hh (A.2.2.2.1 ht) hn hp).trans_eq (by ring)
  · have hfee : fee P.L (x+y) * h ≤ growth P * g * fee P.L y := by
      refine (mul_le_mul (fee_range P.large _).2 H.2.2.1 H.1
        (pow_nonneg P.Lpos.le _)).trans ?_
      rw [← mul_assoc]
      exact le_mul_of_one_le_right hp (fee_range P.large _).1
    calc
      _ = (fee P.L (x+y)*h) * (P.v t*d) := by ring
      _ ≤ (growth P * g * fee P.L y) * (P.v t*d) :=
        mul_le_mul_of_nonneg_right hfee (mul_nonneg (P.v_pos t).le A.1)
      _ = (growth P * g) * (fee P.L y * P.v t * d) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (A.2.2.2.2 ht) hp).trans_eq (by ring)

theorem prod {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x h g : ι → ℝ)
    (H : ∀ i ∈ s, Charge P m t (x i) (h i) (g i)) :
    Charge P m t (∑ i ∈ s, x i) (∏ i ∈ s, h i)
      (growth P ^ (s.card-1) * ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Finset.prod_insert hi,
      Finset.card_insert_of_notMem hi,Nat.add_sub_cancel]
    have h₀ := H i (Finset.mem_insert_self i s)
    rcases s.eq_empty_or_nonempty with he|he
    · subst s
      simpa using h₀
    have h₁ := ih he fun j hj => H j (Finset.mem_insert_of_mem hj)
    have hcard := Finset.card_pos.mpr he
    have hp : growth P ^ s.card = growth P ^ (s.card-1) * growth P :=
      (congrArg (fun n : ℕ => growth P ^ n)
        (show s.card = (s.card-1)+1 by omega)).trans (pow_succ _ _)
    rw [hp,show growth P ^ (s.card - 1) * growth P * (g i * ∏ j ∈ s, g j) =
      growth P * g i * (growth P ^ (s.card - 1) * ∏ j ∈ s, g j) by ring]
    exact h₀.mul h₁

end Charge

section Mode
open Horizontal VerticalJet GraphKernel

variable {K ε : ℝ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {E : Set ℝ} [CompactSpace E]

def multiplier (P : Moving) (K k t : ℝ) := exp (P.radius t * height (ENNReal.ofReal K) k)

theorem multiplier_pos (P : Moving) (K k t : ℝ) : 0 < multiplier P K k t := exp_pos _

theorem num_eq (P : Moving) (K k : ℝ) (t : P.Time) (m : ℕ) :
    P.num K k m t = multiplier P K k t * Horizontal.P 1 k ^ m := by
  simp only [Moving.num,multiplier,Horizontal.P,one_mul]

theorem num_sum (P : Moving) (K k : ℝ) (t : P.Time) (u : Jet E m) :
    multiplier P K k t * A 1 k u = ∑ j ∈ Finset.range (m+1),
      P.num K k (m-j) t * ‖component E m j u‖ := by
  rw [Moving.A_components,Finset.mul_sum]
  simp only [Moving.num,multiplier,mul_assoc]

theorem w_inc (P : Moving) {i j : ℕ} (h : i ≤ j) (t : ℝ) :
    P.w i t ≤ P.w j t := by
  unfold Moving.w jetWeight
  exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.jet (Nat.succ_le_succ h))
    P.re_pos.le) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.ηinv (Nat.succ_le_succ h))
      (activeAmplitude_nonneg P.rpos.le _ _ _))

theorem free_partial (P : Moving) (O : Observation (domain ε) m H)
    (K k : ℝ) (u : C(P.Time,Jet (domain ε) m)) (t : P.Time) {r : ℕ} (hr : r ≤ m) :
    multiplier P K k t * partialCost k (u t) r ≤ P.w r t * (P.Z O).mode K k u := by
  have h₀ := (P.w_pos r t).le
  rw [partialCost,Finset.mul_sum,GraphNorm.mode]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (discount_pos P.large _).le ((P.Z O).energy.value_nonneg ..))) h₀)
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hr))
    (fun i _ _ => mul_nonneg h₀ (((P.Z O).jet i).value_nonneg ..)))
  exact Finset.sum_le_sum fun i hi => by
    have he := ((P.Z O).jet i).point_le K k u t
    rw [P.Z_jet,num_eq,div_le_iff₀ (P.w_pos _ _),mul_comm _ (P.w i _)] at he
    rw [← mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_right
      (w_inc P (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _) (((P.Z O).jet i).value_nonneg ..))

theorem free_full (P : Moving) (O : Observation E m H) (K k : ℝ)
    (u : C(P.Time,Jet E m)) (t : P.Time) :
    multiplier P K k t * A 1 k (u t) ≤ P.w m t * (P.Z O).mode K k u := by
  have h₀ := (P.w_pos m t).le
  rw [num_sum,GraphNorm.mode]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (discount_pos P.large _).le ((P.Z O).energy.value_nonneg ..))) h₀)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    have he := ((P.Z O).jet i).point_le K k u t
    rw [P.Z_jet,div_le_iff₀ (P.w_pos _ _),mul_comm _ (P.w i _)] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (w_inc P (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _) (((P.Z O).jet i).value_nonneg ..))

theorem free_energy (P : Moving) (O : Observation E m H) (K k : ℝ)
    (u : C(P.Time,Jet E m)) (t : P.Time) :
    discount P.L k * (P.num K k m t * ‖O.embed (u t)‖) ≤
      P.v t * (P.Z O).mode K k u := by
  have h := (P.Z O).energy.point_le K k u t
  rw [P.Z_energy,div_le_iff₀ (P.v_pos _)] at h
  rw [GraphNorm.mode]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => ((P.Z O).jet j).value_nonneg ..)) (P.v_pos _).le)
  exact (mul_le_mul_of_nonneg_left h (discount_pos P.large k).le).trans_eq (by
    rw [show (P.Z O).L = P.L by rfl]
    ring)

theorem rate_pos (P : Moving) (k : ℝ) : 0 < energyRate P.L k := by
  have := P.Lpos
  unfold energyRate
  split <;> positivity

def price (m : ℕ) : ℝ := 1+2*((m:ℝ)+1)

theorem price_pos (m : ℕ) : 0 < price m := by unfold price; positivity

/-- Test the actual mode, including the energy, all vertical jets
and the early interval. No maximum over lattice labels is taken. -/
theorem source_mode (P : Moving) (O : Observation E m H) (K k : ℝ)
    (u : C(P.Time,Jet E m)) {b : ℝ} (hb : 0 ≤ b)
    (hi : ∀ t : P.Time, (t:ℝ) ∈ P.I → ∀ j ≤ m, P.L * P.D *
      (P.num K k (m-j) t * ‖component E m j (u t)‖) ≤ P.Γ * P.re * b)
    (he : ∀ t : P.Time, (t:ℝ) ∈ P.J → P.L * energyRate P.L k *
      (P.num K k m t * ‖O.embed (u t)‖) ≤ P.r₀ * P.r t * b)
    (hj : ∀ t : P.Time, (t:ℝ) ∈ P.J → ∀ j ≤ m,
      P.num K k (m-j) t * ‖component E m j (u t)‖ ≤ P.r₀ * P.w j t * b) :
    P.Ymode O K k u ≤ price m / P.L * b := by
  have hL := P.Lpos
  have hD := P.Dpos
  have hE := rate_pos P k
  have h₁ : P.A0 O K k u ≤ b/(P.L * energyRate P.L k) := by
    apply (P.A0_le_iff O K k u (by positivity)).mpr
    intro t ht
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ (P.L * _)]
    exact he t ht
  have h₂ : (∑ j ∈ Finset.range (m+1), P.Aj K k u j) ≤ ((m:ℝ)+1)*b := by
    refine (Finset.sum_le_sum (g := fun _ => b) (fun j h =>
      (P.Aj_le_iff K k u j hb).mpr (fun t ht =>
        hj t ht j (Nat.le_of_lt_succ (Finset.mem_range.mp h))))).trans_eq ?_
    simp
  have h₃ : P.sourceEarly K k u ≤ ((m:ℝ)+1)*b/(P.L*P.D) := by
    apply (P.early_le_iff K k u (by positivity)).mpr
    intro t ht
    change multiplier P K k t * _ ≤ _
    rw [num_sum,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ (P.L * _),Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun _ => P.Γ * P.re * b) (fun j h =>
      hi t ht j (Nat.le_of_lt_succ (Finset.mem_range.mp h)))).trans_eq ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
    ring
  have hr : 1/P.L^37 ≤ 1/P.L := one_div_le_one_div_of_le hL
    (le_self_pow₀ P.large (by decide : (37:ℕ) ≠ 0))
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ hE.le)
    (mul_le_mul hr h₂ (Finset.sum_nonneg fun j _ => P.Aj_nonneg ..) (by positivity)))
    (mul_le_mul_of_nonneg_left h₃ hD.le)).trans_eq ?_
  unfold price
  field_simp
  ring

end Mode
end GsqgSingular.LateLipschitz

end

/-!
# A single differentiated graph tuple on the actual moving clock

The marked slot is measured by the discounted graph norm. Each
unmarked slot contributes a strong coefficient of vertical order m+1.
The output retains the full vertical profile energy.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateLipschitz
open scoped LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator GraphKernel

open MeasureTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {P : Moving} {m : ℕ} {K ε : ℝ} {H : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H]

def kernelPrice (D : KernelData ε m) (n : ℕ) :=
  D.cost * ((n:ℝ)+1)^m * 8^n

theorem kernelPrice_nonneg (D : KernelData ε m) (n : ℕ) : 0 ≤ kernelPrice D n := by
  have := D.cost_nonneg
  unfold kernelPrice
  positivity

omit [DecidableEq ι] in
theorem kernel_price (D : KernelData ε m) {ω : ℝ} (hω : 0 ≤ ω)
    (k : ι → ℝ) (u : ι → Jet (domain ε) m) {j : ℕ} (hj : j ≤ m) :
    (Fintype.card ι + 1 : ℝ)^j * (D.tuple hω k u).kernelMass ≤
      kernelPrice D (Fintype.card ι) := by
  let T := D.tuple hω k u
  have ht := T.kernelMass_nonneg
  have h₁ : 1 ≤ (Fintype.card ι + 1 : ℝ) := by simp
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ hj) ht).trans ?_
  refine (le_mul_of_one_le_left (mul_nonneg (by positivity) ht)
    (show 1 ≤ (m+1 : ℝ) by simp)).trans_eq ?_
  simp only [kernelPrice,KernelData.cost,T,Tuple.kernelMass,KernelData.tuple]
  ring

theorem tau_output (T : Tuple ι m) :
    tau T.q (value 0 T.output) = tau T.q T.base := by
  rw [← tauMap_norm T.profile]
  refine tauMap_norm_rep T.profile _ _ (fun y => ?_)
  rw [component_eq _ _ (Nat.zero_le _)]
  exact T.output_apply y

def rest (P : Moving) (K : ℝ) (W : Weights P.Time) (k : ι → ℝ)
    (v : ι → P.Time → Jet (domain ε) (m+1)) (i : ι) (t : P.Time) :=
  ∏ l ∈ Finset.univ.erase i, multiplier P K (k l) t * high (W.ω t) (k l) (v l t)

omit [Nonempty ι] in
theorem rest_nonneg (P : Moving) (K : ℝ) (W : Weights P.Time) (k : ι → ℝ)
    (v : ι → P.Time → Jet (domain ε) (m+1)) (i : ι) (t : P.Time) :
    0 ≤ rest P K W k v i t :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (multiplier_pos ..).le (high_nonneg (W.ω_pos _).le _ _)

omit [Nonempty ι] in
theorem distribute (P : Moving) (K : ℝ) (W : Weights P.Time) (k : ι → ℝ)
    (v : ι → P.Time → Jet (domain ε) (m+1)) (i : ι) (t : P.Time)
    {y B f : ℝ} (hy : 0 ≤ y)
    (hb : y ≤ B * (f * ∏ l ∈ Finset.univ.erase i, high (W.ω t) (k l) (v l t))) :
    multiplier P K (∑ l, k l) t * y ≤ B * (multiplier P K (k i) t * f) * rest P K W k v i t := by
  have he : multiplier P K (∑ l, k l) t ≤ ∏ l, multiplier P K (k l) t := by
    unfold multiplier
    rw [← Real.exp_sum,← Finset.mul_sum]
    exact Real.exp_monotone (mul_le_mul_of_nonneg_left (height_sum _ _ k) (P.W.ρ_nonneg t))
  refine (mul_le_mul he hb hy (Finset.prod_nonneg fun _ _ => (multiplier_pos ..).le)).trans_eq ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),rest,Finset.prod_mul_distrib]
  ring

section Symbol
variable (P : Moving) (O : Observation (domain ε) m H) (D : KernelData ε m)
  (W : Weights P.Time) (K : ℝ) (k : ι → ℝ) (u : ι → C(P.Time,Jet (domain ε) m))
  (v : ι → P.Time → Jet (domain ε) (m+1)) (i : ι)
  (inc : ∀ l ≠ i, ∀ t, u l t =
    derivativeCLM _ (m+1) (show 0+m ≤ m+1 by omega) (v l t))

include inc in
theorem kernel_jet (t : P.Time) (j : ℕ) (hj : j ≤ m) :
    P.num K (∑ l, k l) (m-j) t * ‖component _ _ j (D.kernel W k u t)‖ ≤
      kernelPrice D (Fintype.card ι) * (P.w j t * (P.Z O).mode K (k i) (u i)) *
        rest P K W k v i t := by
  let T := D.tuple (W.ω_pos t).le k (fun l => u l t)
  let r : Fin (m+1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hv : T.Extra i (fun l => v l t) :=
    T.extra_of_inclusion i _ fun l hl => inc l hl t
  have h := T.strong_coord i _ hv r
  have hb := kernel_price D (W.ω_pos t).le k (fun l => u l t) hj
  have hn := mul_nonneg (partialCost_nonneg (k i) (u i t) j)
    (Finset.prod_nonneg (s := Finset.univ.erase i)
      (fun l _ => high_nonneg (W.ω_pos t).le (k l) (v l t)))
  rw [num_eq,component_eq _ _ hj,mul_assoc]
  refine le_trans (distribute P K W k v i t (B := kernelPrice D (Fintype.card ι))
    (f := partialCost (k i) (u i t) j)
    (mul_nonneg (pow_nonneg (P_nonneg zero_le_one _) _) (norm_nonneg _)) ?_) ?_
  · rw [← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right hb hn)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (free_partial P O K (k i) (u i) t hj)
      (kernelPrice_nonneg D _)) (rest_nonneg ..)

include inc in
theorem kernel_energy (hτ : ∀ x, ‖O.embed x‖ = tau D.q (value 0 x)) (t : P.Time) :
    P.num K (∑ l, k l) m t * ‖O.embed (D.kernel W k u t)‖ ≤
      kernelPrice D (Fintype.card ι) * (P.num K (k i) m t * ‖O.embed (u i t)‖) *
        rest P K W k v i t := by
  let T := D.tuple (W.ω_pos t).le k (fun l => u l t)
  have hv : T.Extra i (fun l => v l t) :=
    T.extra_of_inclusion i _ fun l hl => inc l hl t
  have hb := kernel_price D (W.ω_pos t).le k (fun l => u l t) (Nat.zero_le m)
  rw [pow_zero,one_mul] at hb
  have h₀ : tau D.q (value 0 (D.kernel W k u t)) = tau D.q T.base := tau_output T
  rw [num_eq,num_eq,hτ,hτ,h₀,mul_assoc,mul_assoc (multiplier _ _ _ _)]
  apply distribute P K W k v i t
    (mul_nonneg (pow_nonneg (P_nonneg zero_le_one _) _) (Real.sqrt_nonneg _))
  refine (T.strong_tau i _ hv).trans (mul_le_mul_of_nonneg_right hb ?_)
  exact mul_nonneg (mul_nonneg (pow_nonneg (P_nonneg zero_le_one _) _) (Real.sqrt_nonneg _))
    (Finset.prod_nonneg fun l _ => high_nonneg (W.ω_pos t).le _ _)

end Symbol

theorem transfer (P : Moving) (O : Observation (domain ε) m H)
    (hμ : 1/P.L^40 < 1/4) (K k x : ℝ) (u y : C(P.Time,Jet (domain ε) m))
    {C g : ℝ} (hC : 0 ≤ C) (hg : 0 ≤ g) (h : P.Time → ℝ)
    (hh : ∀ t : P.Time, Charge P m t x (h t) g)
    (hj : ∀ t : P.Time, ∀ j ≤ m,
      P.num K (k+x) (m-j) t * ‖component _ _ j (y t)‖ ≤
        C * (P.w j t * (P.Z O).mode K k u) * h t)
    (he : ∀ t : P.Time, P.num K (k+x) m t * ‖O.embed (y t)‖ ≤
      C * (P.num K k m t * ‖O.embed (u t)‖) * h t) :
    P.Ymode O K (k+x) y ≤ price m / P.L * (C * (P.Z O).mode K k u * g) := by
  let z := (P.Z O).mode K k u
  have hz : 0 ≤ z := (P.Z O).mode_nonneg ..
  have hL := P.Lpos
  have hD := P.Dpos
  refine source_mode P O _ _ _ (mul_nonneg (mul_nonneg hC hz) hg) ?_ ?_ ?_
  · intro t ht j hle
    have hw := P.w_le hle t
    rw [P.allowance_early ht.2] at hw
    have h₁ := (hj t j hle).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hz) hC) (hh t).1)
    refine (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hL.le hD.le)).trans ?_
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right ((hh t).2.2.2.1 ht)
      (show 0 ≤ C*z*P.re from mul_nonneg (mul_nonneg hC hz) P.re_pos.le)).trans_eq ?_)
    · unfold z
      ring
    · unfold z
      ring
  · intro t ht
    have hf := zero_le_one.trans (fee_range P.large x).1
    have h₁ := mul_le_mul (energy_transfer P.large hμ k x) (he t)
      (mul_nonneg (P.num_pos ..).le (norm_nonneg _))
      (mul_nonneg hf (discount_pos P.large k).le)
    calc
      _ ≤ _ := h₁
      _ = C * fee P.L x * (discount P.L k * (P.num K k m t * ‖O.embed (u t)‖)) * h t := by ring
      _ ≤ C * fee P.L x * (P.v t * z) * h t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (free_energy P O K k u t) (mul_nonneg hC hf)) (hh t).1
      _ = (fee P.L x * P.v t * h t) * (C*z) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right ((hh t).2.2.2.2 ht)
        (mul_nonneg hC hz)).trans_eq (by unfold z; ring)
  · intro t _ j hle
    exact (hj t j hle).trans ((mul_le_mul_of_nonneg_left (hh t).2.2.1
      (mul_nonneg hC (mul_nonneg (P.w_pos _ _).le hz))).trans_eq (by unfold z; ring))

theorem tuple_price (P : Moving) (O : Observation (domain ε) m H) (D : KernelData ε m)
    (hμ : 1/P.L^40 < 1/4) (hτ : ∀ x, ‖O.embed x‖ = tau D.q (value 0 x))
    (W : Weights P.Time) (K : ℝ) (k : ι → ℝ) (u : ι → C(P.Time,Jet (domain ε) m))
    (v : ι → P.Time → Jet (domain ε) (m+1)) (i : ι)
    (inc : ∀ l ≠ i, ∀ t, u l t =
      derivativeCLM _ (m+1) (show 0+m ≤ m+1 by omega) (v l t))
    (g : ι → ℝ) (hg : ∀ l, 0 ≤ g l)
    (hv : ∀ l ≠ i, ∀ t : P.Time, Charge P m t (k l)
      (multiplier P K (k l) t * high (W.ω t) (k l) (v l t)) (g l))
    (hs : 2 ≤ Fintype.card ι) :
    P.Ymode O K (∑ l, k l) (D.kernel W k u) ≤ price m / P.L *
      (kernelPrice D (Fintype.card ι) * (P.Z O).mode K (k i) (u i) *
        (growth P ^ (Fintype.card ι - 2) * ∏ l ∈ Finset.univ.erase i, g l)) := by
  have hcard : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  have hn : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  have ha (t : P.Time) := Charge.prod (Finset.univ.erase i) hn k
    (fun l => multiplier P K (k l) t * high (W.ω t) (k l) (v l t)) g
    (fun l h => hv l (Finset.mem_erase.mp h).1 t)
  simp only [hcard,Nat.sub_sub,one_add_one_eq_two] at ha
  have he := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i)
  rw [← he]
  refine transfer P O hμ K _ _ (u i) _ (kernelPrice_nonneg D _)
    (mul_nonneg (pow_nonneg (growth_pos P).le _) (Finset.prod_nonneg fun l _ => hg l))
    (rest P K W k v i) ha ?_ ?_
  · rw [he]
    exact kernel_jet P O D W K k u v i inc
  · rw [he]
    exact kernel_energy P O D W K k u v i inc hτ

end GsqgSingular.LateLipschitz

