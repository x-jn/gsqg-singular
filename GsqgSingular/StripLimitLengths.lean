/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitInterpolation
public import GsqgSingular.StripLimitJoint
public import GsqgSingular.LayerBounds

@[expose] public section

/-!
# Joint traces from the finite length estimates

At the physical width r the contribution of a strip to each subcritical
Hölder estimate is controlled by its rate times r^ε. This gain pays for
the growth of all scale factors with a summable majorant.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit Scales LayerScale

variable {α b first c C D ε : ℝ} {g : Rows} {q : Profile} {u : ℕ → Velocity}
variable {θ : ℕ → Path} {f : ℕ → Smooth}

def holderMajorant (α b first D ε : ℝ) : ℕ → ℝ
  | 0 => D * Q b 0 ^ D * first ^ ε
  | i+1 => (D * (2:ℝ) ^ α * (2:ℝ) ^ ε) * (Q b (i+1) ^ D * H b (i+1) * w b i ^ ε)

theorem summable_holderMajorant (hb : 0 < b) (hε : 0 < ε) (α first D : ℝ) :
    Summable (holderMajorant α b first D ε) := by
  rw [← summable_nat_add_iff 1]
  exact (summable_holder hb hε D).mul_left _

/-- The terminal-to-current stretch ratio is bounded by two. The reverse
bound against the initial stretch controls the present width. -/
theorem cost_le_majorant (hα : 0 < α) (hf : 0 < first)
    (hg : ∀ n, Growth b c C n (g n)) (hD : 0 < D) (hε : 0 < ε)
    (n i : ℕ) (hi : i ≤ n) (t : ℝ) (ht : t ∈ Icc 0 (T b)) :
    cost α ε (amplitudes α b first g n i) (width b first (g n) i t) (D * Q b i ^ D) ≤
      holderMajorant α b first D ε i := by
  have hT : T b ∈ Icc 0 (T b) := right_mem_Icc.mpr (T_pos _).le
  have hgT (j : ℕ) (hj : j < i) := (hg n).pos (hj.le.trans hi) hT
  have hgt (j : ℕ) (hj : j < i) := (hg n).pos (hj.le.trans hi) ht
  have ha : 0 < amplitude α b first (g n) i := amplitude_pos hf hgT
  rw [cost, amplitudes, abs_of_pos ha, LayerScale.clock α hf hgT hgt]
  cases i with
  | zero => rw [rate, one_mul, width_zero, holderMajorant]
  | succ i =>
    have hi' := Nat.le_of_succ_le hi
    have h₁ := hgt i (Nat.lt_succ_self i)
    have h₂ := hgT i (Nat.lt_succ_self i)
    have h₃ : g n i t / g n i (T b) ≤ 2 :=
      (div_le_iff₀ h₂).mpr ((hg n).ratio i hi' t (T b) ht.1 ht.2 le_rfl)
    have h₄ : 1 ≤ 2 * g n i t := ((hg n).initial i hi').symm.trans_le
      ((hg n).ratio i hi' 0 t le_rfl ht.1 ht.2)
    have hw := w_pos b i
    have hw' : width b first (g n) (i+1) t ≤ 2 * w b i := by
      rw [width_succ, div_le_iff₀ h₁]
      exact (le_mul_of_one_le_right hw.le h₄).trans_eq (by ring)
    have hr : rate α b (g n) (i+1) t ≤ H b (i+1) * (2:ℝ) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_pos h₁ h₂).le h₃ hα.le) (H_pos _ _).le
    have hQ := Q_pos b (i+1)
    have hH := H_pos b (i+1)
    have hd := (hg n).width hf hi ht
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hr (by positivity))
      (Real.rpow_le_rpow hd.le hw' hε.le) (by positivity) (by positivity)).trans_eq ?_
    rw [holderMajorant, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hw.le]
    ring

/-- A single constant controls all orders used in the interpolation. -/
theorem common_scale (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m) :
    ∃ D > 0, ∀ n i, i ≤ n → ∀ t ∈ Icc 0 (T b),
      ScaledC2 (q n i t) (width b first (g n) i t) (D * Q b i ^ D) := by
  obtain ⟨D₀, h₀, b₀⟩ := hj 0 (by decide)
  obtain ⟨D₁, h₁, b₁⟩ := hj 1 (by decide)
  obtain ⟨D₂, h₂, b₂⟩ := hj 2 le_rfl
  let D := D₀ + D₁ + D₂
  have hD : 0 < D := by unfold D; positivity
  have mono {d : ℝ} (hd : d ≤ D) (i : ℕ) : d * Q b i ^ d ≤ D * Q b i ^ D :=
    mul_le_mul hd (Real.rpow_le_rpow_of_exponent_le (one_le_Q _ _) hd)
      (Real.rpow_nonneg (Q_pos _ _).le _) hD.le
  refine ⟨D, hD, fun n i hi t ht m hm v hv x hx => ?_⟩
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl|rfl|rfl
  · exact (b₀ n i hi t ht v hv x hx).trans (mono (by unfold D; linarith) i)
  · exact (b₁ n i hi t ht v hv x hx).trans (mono (by unfold D; linarith) i)
  · exact (b₂ n i hi t ht v hv x hx).trans (mono (by unfold D; linarith) i)

theorem scalar_series (hα : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first)
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n)) (hD : 0 < D)
    (hj : ∀ n i, i ≤ n → ∀ t ∈ Icc 0 (T b),
      ScaledC2 (q n i t) (width b first (g n) i t) (D * Q b i ^ D)) :
    ScalarSeries (T b) (amplitudes α b first g) q (Ioo 0 (α - 1))
      (holderMajorant α b first D (α - 1))
      (fun β i => 2 * holderMajorant α b first D (α - 1 - β) i) := by
  have ha := zero_lt_one.trans hα
  refine ⟨⟨summable_holderMajorant hb (sub_pos.mpr hα) _ _ _, ?_⟩, ?_⟩
  · intro n i hi t ht w hw x
    have ht' := Ico_subset_Icc_self ht
    have hd := (hg n).width hf hi ht'
    have hr := (hj n i hi t ht').scalar (he.1 n i hi t ht') hd w hw x
    have hcost := cost_le_majorant ha hf hg hD (sub_pos.mpr hα) n i hi t ht'
    have e := scalar_cost α 0 (amplitudes α b first g n i) (D * Q b i ^ D) hd
    rw [sub_zero, Real.rpow_zero, div_one] at e
    rw [e] at hcost
    exact (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans hcost
  · intro β hβ
    have hε := sub_pos.mpr hβ.2
    refine ⟨(summable_holderMajorant hb hε _ _ _).mul_left _, ?_⟩
    intro n i hi t ht w hw x y
    have ht' := Ico_subset_Icc_self ht
    have hd := (hg n).width hf hi ht'
    have hr := (hj n i hi t ht').scalar_holder (he.1 n i hi t ht') hd w hw hβ.1.le
      (by linarith [hβ.2]) x y
    have hcost := cost_le_majorant ha hf hg hD hε n i hi t ht'
    rw [scalar_cost _ _ _ _ hd] at hcost
    refine (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 2))
      (Real.rpow_nonneg dist_nonneg _))
    exact le_of_eq (by ring)

theorem velocity_series (hα : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first)
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n)) (hD : 0 < D)
    (hj : ∀ n i, i ≤ n → ∀ t ∈ Icc 0 (T b),
      ScaledC2 (q n i t) (width b first (g n) i t) (D * Q b i ^ D)) :
    VelocitySeries α (T b) (amplitudes α b first g) q (Ioo 0 1)
      (fun i => pvConstant α * holderMajorant α b first D 1 i)
      (fun β i => (2 * pvConstant α) * holderMajorant α b first D (1 - β) i) := by
  have ha := zero_lt_one.trans hα
  have hP := pvConstant_pos hα
  refine ⟨⟨(summable_holderMajorant hb zero_lt_one _ _ _).mul_left _, ?_⟩, ?_⟩
  · intro n i hi t ht x
    have ht' := Ico_subset_Icc_self ht
    have hd := (hg n).width hf hi ht'
    have hr := (hj n i hi t ht').velocity (he.1 n i hi t ht') hd hα hu x
    have hcost := cost_le_majorant ha hf hg hD zero_lt_one n i hi t ht'
    have e := velocity_cost α 0 (amplitudes α b first g n i) (D * Q b i ^ D) hd
    rw [sub_zero, Real.rpow_zero, div_one] at e
    rw [e] at hcost
    refine (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost hP.le)
    exact le_of_eq (by ring)
  · intro β hβ
    have hε := sub_pos.mpr hβ.2
    refine ⟨(summable_holderMajorant hb hε _ _ _).mul_left _, ?_⟩
    intro n i hi t ht x y
    have ht' := Ico_subset_Icc_self ht
    have hd := (hg n).width hf hi ht'
    have hr := (hj n i hi t ht').velocity_holder (he.1 n i hi t ht') hd hα hu
      hβ.1.le hβ.2.le x y
    have hcost := cost_le_majorant ha hf hg hD hε n i hi t ht'
    rw [velocity_cost _ _ _ _ hd] at hcost
    refine (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcost (show 0 ≤ 2 * pvConstant α by positivity))
      (Real.rpow_nonneg dist_nonneg _))
    exact le_of_eq (by ring)

/-- The subcritical traces and mean kinetic-energy bound are consequences
of the first three width-scaled derivative bounds. Their constants may
depend on the chosen base and exponent. -/
theorem from_lengths_trace_bounded (hα : 1 < α) (hu : α < 2) (hb : 0 < b)
    (hc : 0 < c) (hC : 0 < C) (hf : 0 < first) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hi : BoundedJets f)
    (hp : ScaledJets b first g q (Icc 0 (T b)) 4)
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hmax : ∀ n i, i ≤ n → ∀ x, q n i (T b) x ≤ q n i (T b) 0)
    (hd : ∀ n, Terminal.AreaDrop (q n n (T b)) 1 (lastWidth b first g n) r R) :
    ∃ (f₀ : Smooth) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 f₀) ∧
      BlowupAt α (T b) (center f₀.val) ∧
      ∃ χ v, Maximal α (center f₀.val) χ v ∧ Diverges α χ (T b) ∧
        ∃ A M B, ScalarTrace (T b) χ (Ioo 0 (α - 1)) A ∧
          VelocityTrace (T b) v (Ioo 0 1) M B := by
  have ha := zero_lt_one.trans hα
  obtain ⟨D, hD, hj'⟩ := common_scale hj
  have hJ : ∃ β ∈ Ioo (0:ℝ) 1, 0 < β := ⟨1/2, by constructor <;> norm_num, by norm_num⟩
  have hK : ∃ β ∈ Ioo (0:ℝ) (α - 1), 0 < β :=
    ⟨(α - 1)/2, ⟨half_pos (sub_pos.mpr hα), half_lt_self (sub_pos.mpr hα)⟩,
      half_pos (sub_pos.mpr hα)⟩
  obtain ⟨f₀, φ, hφ, hlim, hbl, χ, v, hm, hd', h₁, h₂⟩ :=
    extract_joint_bounded hα hu hr hR hs he hi (shorter hb ha hc hC hf hg hp)
    (lastDrop hb hf hg hmax hd)
    hJ (velocity_series hα hu hb hf he hg hD hj')
    hK (scalar_series hα hu hb hf he hg hD hj')
  exact ⟨f₀, φ, hφ, hlim, hbl, χ, v, hm, hd', _, _, _, h₁, h₂⟩

/-- Width-scaled assumptions on the individual initial profiles supply
the boundedness of the actual initial data used above. -/
theorem from_lengths_trace (hα : 1 < α) (hu : α < 2) (hb : 0 < b)
    (hc : 0 < c) (hC : 0 < C) (hf : 0 < first) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hi : ∀ m, ScaledJets b first g q {0} m)
    (hp : ScaledJets b first g q (Icc 0 (T b)) 4)
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hmax : ∀ n i, i ≤ n → ∀ x, q n i (T b) x ≤ q n i (T b) 0)
    (hd : ∀ n, Terminal.AreaDrop (q n n (T b)) 1 (lastWidth b first g n) r R) :
    ∃ (f₀ : Smooth) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 f₀) ∧
      BlowupAt α (T b) (center f₀.val) ∧
      ∃ χ v, Maximal α (center f₀.val) χ v ∧ Diverges α χ (T b) ∧
        ∃ A M B, ScalarTrace (T b) χ (Ioo 0 (α - 1)) A ∧
          VelocityTrace (T b) v (Ioo 0 1) M B :=
  from_lengths_trace_bounded hα hu hb hc hC hf hr hR hs he hg
    ((initial hb (zero_lt_one.trans hα) hc hC hf hg hi).bounded hs he) hp hj hmax hd

end GsqgSingular.StripLimit
