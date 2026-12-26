/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeLimit
public import GsqgSingular.Horizontal.LatticeWindow

@[expose] public section

/-!
# Strong convergence after a radius gap

Convergence in the path norm at each lattice frequency, together with
a uniform bound as the caps tend to infinity, yields strong convergence
in the polynomial norm. The statement includes convergence of analytic
operators defined by the same multilinear symbols.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {W V : Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ}
    {ι : Type*} {l : Filter ι} {K : ι → ℝ≥0∞} {J : ℝ≥0∞} {a b B d R : ℝ}

theorem Grid.finite (G : Grid) (R : ℝ) : {j | |G.freq j| < R}.Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt (R * G.N)
  refine (Set.finite_Icc (-(n:ℤ)) n).subset ?_
  intro j hj
  change |(j:ℝ) / G.N| < R at hj
  have hN : 0 < (G.N : ℝ) := by exact_mod_cast G.positive
  rw [abs_div, abs_of_pos hN] at hj
  have he : |(j:ℝ)| ≤ n := (((div_lt_iff₀ hN).mp hj).trans hn).le
  exact abs_le.mp (by exact_mod_cast he : |j| ≤ (n:ℤ))

theorem project_sum {s : Set ℤ} (hs : s.Finite) (u : Space G J W E m) :
    (project G J W s).map E m u = ∑ j ∈ hs.toFinset, place G J W j (coeff u j) := by
  let v := (project G J W s).map E m u
  refine (hasSum_place v).unique ?_
  have he : (∑ j ∈ hs.toFinset, place G J W j (coeff u j)) =
      ∑ j ∈ hs.toFinset, place G J W j (coeff v j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold v
    rw [project_coeff, indicator_of_mem (hs.mem_toFinset.mp hj)]
  rw [he]
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  have h : j ∉ s := fun ha => hj (hs.mem_toFinset.mpr ha)
  unfold v
  rw [project_coeff, indicator_of_notMem h, map_zero]

theorem place_continuous (G : Grid) (K : ℝ≥0∞) (W : Weights T) (j : ℤ) :
    Continuous (place G K W j : C(T, Jet E m) → Space G K W E m) := by
  have he : Continuous (enter (atFreq W K (G.freq j)) E m (G.freq j)) :=
    ((atFreq W K (G.freq j)).encode_continuous (G.freq j)).subtype_mk
      (fun v => (enter (atFreq W K (G.freq j)) E m (G.freq j) v).property)
  exact (lp.singleContinuousLinearMap ℂ
    (fun i => Fiber (atFreq W K (G.freq i)) E m (G.freq i)) 1 j).continuous.comp he

theorem tendsto_project {s : Set ℤ} (hs : s.Finite)
    {u : ι → Space G J W E m} {v : Space G J W E m}
    (h : ∀ j, Tendsto (fun i => coeff (u i) j) l (𝓝 (coeff v j))) :
    Tendsto (fun i => (project G J W s).map E m (u i)) l (𝓝 ((project G J W s).map E m v)) := by
  simp only [project_sum hs]
  exact tendsto_finsetSum _ fun j _ => ((place_continuous G J W j).tendsto _).comp (h j)

theorem small_tail (hd : 0 < d) (hb : 0 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ Real.exp (-(d*R))*B < δ := by
  use B / δ / d
  refine ⟨by positivity, ?_⟩
  rw [mul_div_cancel₀ _ hd.ne', Real.exp_neg, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _)]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hδ.le)
  rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one]
  exact lt_add_of_pos_right _ hδ

namespace Gap
variable (h : Gap W V d)

/-- Read all coefficients in one fixed polynomial norm. -/
def narrow (h : Gap W V d) (u : Space G J W E m) : Space G 0 V E m :=
  lower bot_le (h.weaken u)

theorem narrow_coeff (u : Space G J W E m) (j : ℤ) :
    coeff (h.narrow u) j = coeff u j := by
  rw [narrow, lower_coeff, h.coefficient]

theorem narrow_norm (u : Space G J W E m) : ‖h.narrow u‖ ≤ ‖u‖ :=
  (lower_contract _ _).trans (h.contract _)

theorem narrow_tail (hR : 0 ≤ R) (u : Space G J W E m) :
    let s := {j | |G.freq j| < R}
    ‖h.narrow u - (project G 0 V s).map E m (h.narrow u)‖ ≤
      Real.exp (-(d * height J R)) * ‖u‖ := by
  intro s
  have he : h.narrow u - (project G 0 V s).map E m (h.narrow u) =
      lower (show (0 : ℝ≥0∞) ≤ J from bot_le) (h.weaken u - h.low R u) := by
    rw [map_sub, low, lower_project]
    rfl
  rw [he]
  exact (lower_contract _ _).trans (h.tail hR u)

theorem strong (hd : 0 < d) (hK : Tendsto K l (𝓝 ∞))
    {u : ∀ i, Space G (K i) W E m} {z : Space G ∞ W E m}
    (hb : ∀ᶠ i in l, ‖u i‖ ≤ B) (hz : ‖z‖ ≤ B)
    (hv : ∀ j, Tendsto (fun i => coeff (u i) j) l (𝓝 (coeff z j))) :
    Tendsto (fun i => h.narrow (u i)) l (𝓝 (h.narrow z)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨R,hR,he⟩ := small_tail hd ((norm_nonneg _).trans hz) (show 0 < δ/3 by positivity)
  let s := {j | |G.freq j| < R}
  let P := (project G 0 V s).map E m
  have hp : Tendsto (fun i => P (h.narrow (u i))) l (𝓝 (P (h.narrow z))) := by
    apply tendsto_project (G.finite R)
    intro j
    simp only [narrow_coeff]
    exact hv j
  have hhi {J : ℝ≥0∞} (hj : height J R = |R|) {v : Space G J W E m} (h' : ‖v‖ ≤ B) :
      dist (h.narrow v) (P (h.narrow v)) < δ/3 := by
    rw [dist_eq_norm]
    refine (h.narrow_tail hR v).trans_lt ?_
    rw [hj, abs_of_nonneg hR]
    exact (mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le).trans_lt he
  filter_upwards [hb,eventually_uncapped hK R, Metric.tendsto_nhds.mp hp (δ/3)
    (by positivity)] with i hi hk hpi
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hhi hk hi) ((dist_triangle _ _ _).trans_lt (add_lt_add hpi
      (by rw [dist_comm]; exact hhi (height_top _) hz)))).trans_eq (by ring))

/-- No limiting element is required in advance. -/
theorem recover [Nonempty T] [l.NeBot] (hd : 0 < d) (hK : Tendsto K l (𝓝 ∞))
    {u : ∀ i, Space G (K i) W E m} {v : ℤ → C(T, Jet E m)}
    (hb : ∀ᶠ i in l, ‖u i‖ ≤ B)
    (hv : ∀ j, Tendsto (fun i => coeff (u i) j) l (𝓝 (v j))) :
    ∃ z : Space G ∞ W E m, coeff z = v ∧ ‖z‖ ≤ B ∧
      Tendsto (fun i => h.narrow (u i)) l (𝓝 (h.narrow z)) := by
  obtain ⟨z,hz,hn⟩ := uncap_of_tendsto hK hb (v := v) (fun j t =>
    (continuous_eval_const t).tendsto _ |>.comp (hv j))
  exact ⟨z,hz,hn,h.strong hd hK hb hn (by rw [hz]; exact hv)⟩

theorem narrow_sum {F : Expansion G W E m b a} {H : Expansion G V E m b a}
    (hs : ∀ n k, (F.family n).symbol k = (H.family n).symbol k)
    {u : Space G J W E m} (hu : a*‖u‖ < 1) :
    h.narrow ((F.series J).sum u) = (H.series 0).sum (h.narrow u) := by
  refine Capped.ext fun j => ?_
  rw [h.narrow_coeff]
  exact Expansion.transport hs hu
    ((mul_le_mul_of_nonneg_left (h.narrow_norm u) F.A_nonneg).trans_lt hu)
    (fun i => (h.narrow_coeff u i).symm) j

/-- Nonlinear convergence as the cap is removed, after the common
polynomial norm is fixed. -/
theorem strong_sum {F : Expansion G W E m b a} {H : Expansion G V E m b a}
    (hs : ∀ n k, (F.family n).symbol k = (H.family n).symbol k)
    (hd : 0 < d) (hK : Tendsto K l (𝓝 ∞)) (hr : a*B < 1)
    {u : ∀ i, Space G (K i) W E m} {z : Space G ∞ W E m}
    (hb : ∀ᶠ i in l, ‖u i‖ ≤ B) (hz : ‖z‖ ≤ B)
    (hv : ∀ j, Tendsto (fun i => coeff (u i) j) l (𝓝 (coeff z j))) :
    Tendsto (fun i => h.narrow ((F.series (K i)).sum (u i))) l
      (𝓝 (h.narrow ((F.series ∞).sum z))) := by
  have ha := F.A_nonneg
  rw [h.narrow_sum hs ((mul_le_mul_of_nonneg_left hz ha).trans_lt hr)]
  have hz' := (mul_le_mul_of_nonneg_left ((h.narrow_norm z).trans hz) ha).trans_lt hr
  have hh := (H.analytic hz').continuousAt.tendsto.comp (h.strong hd hK hb hz hv)
  refine hh.congr' ?_
  filter_upwards [hb] with i hi
  exact (h.narrow_sum hs ((mul_le_mul_of_nonneg_left hi ha).trans_lt hr)).symm

end Gap
end GsqgSingular.Horizontal.Capped
