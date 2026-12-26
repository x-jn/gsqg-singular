/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitLengths
public import GsqgSingular.StripLimitCritical

@[expose] public section

/-!
# Criticality of the scalar trace under the finite length estimates

For any fixed strip, the lower bound on its terminal width is independent
of all later truncation levels. This gives a positive amplitude floor for
the passage to the limit at that strip.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit Scales LayerScale

variable {α b first c C r R : ℝ} {g : Rows} {q : Profile} {u : ℕ → Velocity}
variable {θ : ℕ → Path} {f : ℕ → Smooth}

theorem persistent_of_lengths (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hf : 0 < first) (hR : 0 < R)
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hd : ∀ n i, i ≤ n →
      Terminal.AreaDrop (q n i (T b)) 1 (width b first (g n) i (T b)) r R) :
    PersistentDrops α r R (fun n => θ n (T b)) := by
  intro K _ s hs
  have hw := (tendsto_w hb).const_mul R
  rw [mul_zero] at hw
  obtain ⟨i, hi, hk⟩ := ((hw.eventually (gt_mem_nhds hs)).and
    ((tendsto_H hb).eventually (eventually_ge_atTop K))).exists
  have hK : K ≤ H b (i+1) := hk.trans ((H_strictMono hb) (Nat.lt_succ_self i)).le
  let d := w b i / Real.exp (C * L b i)
  have hd₀ : 0 < d := div_pos (w_pos _ _) (Real.exp_pos _)
  refine ⟨H b (i+1) * d ^ α, mul_pos (H_pos _ _) (Real.rpow_pos_of_pos hd₀ _), ?_⟩
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  have hT : T b ∈ Icc 0 (T b) := right_mem_Icc.mpr (T_pos _).le
  have hji := Nat.le_of_succ_le hn
  have hpos := (hg n).pos hji hT
  have ht := (hg n).terminal i hji
  have hlo : d ≤ width b first (g n) (i+1) (T b) := by
    rw [width_succ]
    exact div_le_div_of_nonneg_left (w_pos _ _).le hpos ht.2
  have hhi : width b first (g n) (i+1) (T b) ≤ w b i := by
    rw [width_succ]
    exact div_le_self (w_pos _ _).le
      ((Real.one_le_exp (mul_nonneg hc.le (L_pos _ _).le)).trans ht.1)
  have h₀ := hd₀.trans_le hlo
  have ha (j : ℕ) (hj : j ≤ n) : 0 ≤ amplitudes α b first g n j :=
    (show 0 < amplitude α b first (g n) j from
      amplitude_pos hf (fun _ h => (hg n).pos (h.le.trans hj) hT)).le
  refine ⟨amplitudes α b first g n (i+1), width b first (g n) (i+1) (T b),
    ?_, h₀, (mul_le_mul_of_nonneg_left hhi hR.le).trans_lt hi, ?_,
    he.component_drop (T_pos _).le hn ha (fun j hj => (hd n j hj).1) (hd n (i+1) hn)⟩
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd₀.le hlo hα.le) (H_pos _ _).le
  · exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg h₀.le _)

/-- The entire set of terminal conclusions follows from width-scaled
estimates and geometric drops at the finite levels. Existence of the
closed true rows is an explicit hypothesis. -/
theorem from_lengths_sharp_bounded (hα : 1 < α) (hu : α < 2) (hb : 0 < b)
    (hc : 0 < c) (hC : 0 < C) (hf : 0 < first) (hr : 0 < r) (hR : 0 < R)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hi : BoundedJets f)
    (hp : ScaledJets b first g q (Icc 0 (T b)) 4)
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hd : ∀ n i, i ≤ n →
      Terminal.AreaDrop (q n i (T b)) 1 (width b first (g n) i (T b)) r R) :
    ∃ (f₀ : Smooth) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 f₀) ∧
      BlowupAt α (T b) (center f₀.val) ∧
      ∃ χ v, Maximal α (center f₀.val) χ v ∧ Diverges α χ (T b) ∧
        ∃ (A : ℝ → ℝ) (M : ℝ) (B : ℝ → ℝ) (z : Field),
          VelocityTrace (T b) v (Ioo 0 1) M B ∧
          ContDiff ℝ 1 z ∧ Periodic z ∧ TendstoUniformly χ z (𝓝[<] (T b)) ∧
          TendstoUniformly (fun t => fderiv ℝ (χ t)) (fderiv ℝ z) (𝓝[<] (T b)) ∧
          (∀ β ∈ Ioo 0 (α - 1), ∀ x y,
            dist (gradient z x) (gradient z y) ≤ A β * dist x y ^ β) ∧
          (∀ β ∈ Ioo 0 (α - 1), ∀ γ : ℝ, 0 ≤ γ → γ < β →
            SmoothTrace.SeminormLimit (T b) γ (fun t => gradient (χ t)) (gradient z)) ∧
          TendstoUniformly (fun n x => θ (φ n) (T b) x - mean f₀.val) z atTop ∧
          (∀ x, z x ≤ z 0) ∧ ¬ CriticalAtZero α z := by
  have ha := zero_lt_one.trans hα
  obtain ⟨f₀, φ, hφ, hlim, hbl, χ, v, hm, hd', A, M, B, htr, hvel⟩ :=
    from_lengths_trace_bounded hα hu hb hc hC hf hr hR hs he hg hi hp hj
      (fun n i h => (hd n i h).1) (fun n => hd n n le_rfl)
  obtain ⟨z, hz, pz, h₀, h₁, hh, hsem⟩ := htr
  obtain ⟨D, hD, hj'⟩ := common_scale hj
  have hq := scalar_series hα hu hb hf he hg hD hj'
  have hv := velocity_series hα hu hb hf he hg hD hj'
  have hclosed := centered_rows hα hu.le hs (hq.uniform he) (hv.uniform hu.le hs he)
    hlim hm hbl.2.2.1 h₀
  have hlarge := persistent_of_lengths ha hb hc hf hR he hg hd
  exact ⟨f₀, φ, hφ, hlim, hbl, χ, v, hm, hd', A, M, B, z, hvel, hz, pz,
    h₀, h₁, hh, hsem, hclosed, hlarge.maximum hφ hclosed,
    hlarge.not_critical hα hr hR hφ hclosed hz⟩

/-- Width-scaled assumptions on the individual initial profiles supply
the boundedness of the actual initial data used above. -/
theorem from_lengths_sharp (hα : 1 < α) (hu : α < 2) (hb : 0 < b)
    (hc : 0 < c) (hC : 0 < C) (hf : 0 < first) (hr : 0 < r) (hR : 0 < R)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hi : ∀ m, ScaledJets b first g q {0} m)
    (hp : ScaledJets b first g q (Icc 0 (T b)) 4)
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hd : ∀ n i, i ≤ n →
      Terminal.AreaDrop (q n i (T b)) 1 (width b first (g n) i (T b)) r R) :
    ∃ (f₀ : Smooth) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 f₀) ∧
      BlowupAt α (T b) (center f₀.val) ∧
      ∃ χ v, Maximal α (center f₀.val) χ v ∧ Diverges α χ (T b) ∧
        ∃ (A : ℝ → ℝ) (M : ℝ) (B : ℝ → ℝ) (z : Field),
          VelocityTrace (T b) v (Ioo 0 1) M B ∧
          ContDiff ℝ 1 z ∧ Periodic z ∧ TendstoUniformly χ z (𝓝[<] (T b)) ∧
          TendstoUniformly (fun t => fderiv ℝ (χ t)) (fderiv ℝ z) (𝓝[<] (T b)) ∧
          (∀ β ∈ Ioo 0 (α - 1), ∀ x y,
            dist (gradient z x) (gradient z y) ≤ A β * dist x y ^ β) ∧
          (∀ β ∈ Ioo 0 (α - 1), ∀ γ : ℝ, 0 ≤ γ → γ < β →
            SmoothTrace.SeminormLimit (T b) γ (fun t => gradient (χ t)) (gradient z)) ∧
          TendstoUniformly (fun n x => θ (φ n) (T b) x - mean f₀.val) z atTop ∧
          (∀ x, z x ≤ z 0) ∧ ¬ CriticalAtZero α z :=
  from_lengths_sharp_bounded hα hu hb hc hC hf hr hR hs he hg
    ((initial hb (zero_lt_one.trans hα) hc hC hf hg hi).bounded hs he) hp hj hd

end GsqgSingular.StripLimit
