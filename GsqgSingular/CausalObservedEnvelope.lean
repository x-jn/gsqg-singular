/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedTube

@[expose] public section

/-!
# An exceptional set estimate for the velocity gradient

At the spatial resolution exp(-Lᵢ^(9/10)/2) the cost of all
the older strips grows at most as a fixed power of Qᵢ₊₁.
The separated younger strips cost a bounded amount.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Real
namespace GsqgSingular.Causal.Observed.EndMap

open Scales LayerScale SmoothStability SmoothLimit StripLimit

local instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

variable {α b first c C r A D t S P : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

def control (b A D : ℝ) (i : ℕ) := A * Q b (i+1) ^ D

theorem control_pos (b : ℝ) (hA : 0 < A) (D : ℝ) (i : ℕ) : 0 < control b A D i :=
  mul_pos hA (Real.rpow_pos_of_pos (Q_pos _ _) _)

def LocalCost (b A D : ℝ) (i : ℕ) (w : Point → Point) :=
  ∀ x : Point, 4 * tube b i ≤ ‖Quotient.project x‖ →
    ∀ y ∈ closedBall x (tube b i), ∀ z ∈ closedBall x (tube b i),
      dist (w y) (w z) ≤ control b A D i * dist y z

def Envelope (b P : ℝ) (v : Velocity) : Prop :=
  ∃ A > 0, ∃ D > 0, ∀ᶠ i in atTop, ∀ t ∈ Ico 0 P, LocalCost b A D i (v t)

theorem Envelope.scale {a : ℝ} (ha : 0 < a) (he : a*P = S) (h : Envelope b S v) :
    Envelope b P (fun t => a • v (a*t)) := by
  obtain ⟨A,hA,D,hD,h⟩ := h
  refine ⟨a*A,mul_pos ha hA,D,hD,?_⟩
  filter_upwards [h] with i hi
  intro t ht x hx y hy z hz
  have h' := hi (a*t) ⟨mul_nonneg ha.le ht.1,(mul_lt_mul_of_pos_left ht.2 ha).trans_eq he⟩
    x hx y hy z hz
  change dist (a • v (a*t) y) (a • v (a*t) z) ≤ _
  rw [dist_eq_norm,← _root_.smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,
    ← dist_eq_norm,control,mul_assoc a,mul_assoc a]
  exact mul_le_mul_of_nonneg_left h' ha.le

theorem total_cost (ha : 1 < α) (hb : 1 ≤ b) (hD : 0 < D) {J : ℝ} (hJ : 0 < J)
    (i n : ℕ) :
    ∑ j ∈ Finset.range (n+1), ((if j ≤ i+1 then oldCost α b D j else 0) +
      J * tailCost α b j) ≤
    control b (16 * pvConstant α * D + J * ∑' j, tailCost α b j) (D+3) i := by
  have he := tail_summable (zero_lt_one.trans ha) (zero_lt_one.trans_le hb)
  have htl : 0 ≤ ∑' j, tailCost α b j := tsum_nonneg (fun _ => (tailCost_pos _ _ _).le)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,control,add_mul]
  apply add_le_add
  · refine le_trans ?_ (old_sum ha hb hD (i+1))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
    exact fun j _ _ => (oldCost_pos ha hD b j).le
  exact (mul_le_mul_of_nonneg_left
    (he.sum_le_tsum _ (fun _ _ => (tailCost_pos _ _ _).le)) hJ.le).trans
      (le_mul_of_one_le_right (mul_nonneg hJ.le htl) (Real.one_le_rpow (one_le_Q _ _)
        (by positivity)))

theorem finite_cost (ha : 1 < α) (hu : α < 2) (hb : 1 ≤ b) (hf : 0 < first) (hc : 0 < c)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hcl : Sparse b q) :
    ∃ A > 0, ∃ D > 0, ∀ᶠ i in atTop, ∀ n t, t ∈ Icc 0 (T b) → LocalCost b A D i (u n t) := by
  obtain ⟨D,hD,hd⟩ := common_scale hj
  obtain ⟨J,hJ,hj'⟩ := far_layer ha hu
  have hb' := zero_lt_one.trans_le hb
  have htl : 0 ≤ ∑' j, tailCost α b j := tsum_nonneg (fun _ => (tailCost_pos _ _ _).le)
  have hpos := pvConstant_pos ha
  refine ⟨16 * pvConstant α * D + J * ∑' j, tailCost α b j,by positivity,
    D+3,by positivity,?_⟩
  filter_upwards [sparse_tube hcl hb' (fun n i hi t ht => (he.1 n i hi t ht).2)] with i hi
  intro n t ht x hx y hy z hz
  rw [he.velocity hu.le hs n ht,he.velocity hu.le hs n ht,dist_eq_norm,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (total_cost ha hb hD hJ i n) dist_nonneg)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hem => ?_
  have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp hem)
  have hp := he.1 n j hjn t ht
  let a := amplitudes α b first g n j
  rw [← dist_eq_norm]
  split_ifs with hj
  · exact (layer_lipschitz ha hu hf hD (hg n) hjn ht hp (hd n j hjn t ht) y z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (mul_nonneg hJ.le (tailCost_pos _ _ _).le)) dist_nonneg)
  rw [zero_add]
  have hA (w : Point) : |a| * ‖q n j t w‖ ≤ |a| := by
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hcl.2.1 n j hjn t ht w)
  exact (hj' (tube_pos _ _) hp hA (hi n j (by omega) hjn t ht x hx) y hy z hz).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (tail_small (zero_lt_one.trans ha) hb' hc (hg n) (by omega) hjn) hJ.le) dist_nonneg)

theorem envelope (ha : 1 < α) (hu : α < 2) (hb : 1 ≤ b) (hf : 0 < first) (hcg : 0 < c)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hcl : Sparse b q) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) : Envelope b (T b) v := by
  obtain ⟨A,hA,D,hD,h⟩ := finite_cost ha hu hb hf hcg hs he hg hj hcl
  refine ⟨A,hA,D,hD,?_⟩
  filter_upwards [h] with i hi
  intro t ht x hx y hy z hz
  obtain ⟨s,hts,hst⟩ := exists_between ht.2
  have hp := ht.1.trans_lt hts
  have ht' : t ∈ Icc 0 s := ⟨ht.1,hts.le⟩
  have hsol := hm.solves s hp
    (((ENNReal.ofReal_lt_ofReal_iff (T_pos b)).mpr hst).trans_eq hl.symm)
  have h' := Shift.solves_sub_const hsol (-mean p.val)
  rw [show (fun x => center p.val x - -mean p.val) = p.val by
    funext x; simp [center]] at h'
  have hlim := SmoothLimit.velocity_limit ha hu.le hc
    (fun n => Lifetime.restrict (hs (φ n)) hp hst.le) h' ht'
  exact le_of_tendsto ((hlim y).dist (hlim z))
    (Eventually.of_forall fun n => hi (φ n) t (Ico_subset_Icc_self ht) x hx y hy z hz)

end GsqgSingular.Causal.Observed.EndMap
