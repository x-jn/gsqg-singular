module

public import GsqgSingular.HyperplaneShortGraph

@[expose] public section

/-!
# Two-interval bounds in the parity-weighted norm

The source in the energy equation is arbitrary and integrable.
Only its odd component incurs the low-frequency weight on the
second interval. The graph version specializes the result to the
horizontal derivative source in the moving equation.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter GsqgSingular.Propagator
open FirstScale (duration)
open Band (Scales Profile)

variable {E : Type*} [NormedAddCommGroup E]
variable {a e t V D I J : ℝ} {ρ : ℝ → ℝ}

theorem TwoBounds.pair {X : ℝ → Pair (Pair E)}
    (hx : TwoBounds a e t V D I J ρ (fun r => (X r).fst))
    (hy : TwoBounds a e t V D I J ρ (fun r => (X r).snd)) :
    TwoBounds a e t (2*V) (2*D) I J ρ X := by
  constructor
  · intro r hr
    have h := (pair_le_sum (X r)).trans (add_le_add (hx.early r hr) (hy.early r hr))
    exact h.trans_eq (by ring)
  intro r hr
  have h := (pair_le_sum (X r)).trans (add_le_add (hx.late r hr) (hy.late r hr))
  exact h.trans_eq (by ring)

variable {ν : Measure ℝ} {q R ε : ℝ}

theorem TwoBounds.graph (s : Scales q R ε) (p : Profile ε ν) {X : ℝ → Pair (Graph ν)}
    (h : TwoBounds a e t V D I J ρ X) :
    FullBounds a e t (Real.sqrt 2 * V) (Real.sqrt 2 * D) I J ρ
      (fun r => graphEquiv s p (X r)) := by
  constructor
  · intro r hr
    rw [graphEquiv_norm]
    exact (mul_le_mul_of_nonneg_left (h.early r hr) (Real.sqrt_nonneg 2)).trans_eq (by ring)
  intro r hr
  rw [graphEquiv_norm]
  exact (mul_le_mul_of_nonneg_left (h.late r hr) (Real.sqrt_nonneg 2)).trans_eq (by ring)

variable [IsProbabilityMeasure ν]

/-- The two-window selected path for an arbitrary source on the two
real copies of the energy space. -/
theorem select_double (s : Scales q R ε) (p : Profile ε ν) (n : ℕ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      let Q := scaleQ L
      let μ := scaleMu L
      ∀ {a e t l k r₀ I J : ℝ}
        {w : Schedule a t ((Q ^ 3)⁻¹)} {P : Graph ν →L[ℝ] Graph ν}
        {Y : Graph ν} {F : ℝ → Pair (Graph ν)}
        (v : Window ν q R L μ l k (Real.sqrt Q)⁻¹ r₀ e w P Y),
        t - a ≤ Q ^ 2 → (∀ r ∈ Icc a t, w.lam r + w.shear r ≤ Q ^ n) →
        ∀ hF : IntervalIntegrable F volume a t, 0 ≤ I → 0 ≤ J →
          (∀ᵐ r, r ∈ Icc a e → ‖F r‖ ≤ I) →
          (∀ᵐ r, r ∈ Icc e t → doubleStar (l*k) (F r) ≤ J * radius (l*μ) r₀ r) →
          TwoBounds a e t (C * cost L μ k) (2 * Q ^ (30*n+200))
            I J (radius (l*μ) r₀) (v.pathDouble s p hF) := by
  obtain ⟨C,hC,hsel⟩ := select_large s p n
  refine ⟨2 * C,by positivity,?_⟩
  filter_upwards [hsel] with L h
  intro Q μ a e t l k r₀ I J w P Y F v hlen hw hF hi hj hI hJ
  let X := v.pathDouble s p hF
  have hk := mul_pos (v.tuned.pos s p) v.freq.1
  have hparts : ∀ U : Pair (Graph ν) →L[ℝ] Graph ν, (∀ x, ‖U x‖ ≤ ‖x‖) →
      (∀ x, star (l*k) (U x) ≤ doubleStar (l*k) x) →
      (∀ r ∈ Icc a t, U (X r) = v.path s p (integrable_map_time U hF) r) →
      TwoBounds a e t (C * cost L μ k) (Q ^ (30*n+200)) I J
        (radius (l*μ) r₀) (fun r => U (X r)) := by
    intro U hU hs he
    have h₁ : ∀ᵐ r, r ∈ Icc a e → ‖U (F r)‖ ≤ I := by
      filter_upwards [hI] with r hr hr'
      exact (hU _).trans (hr hr')
    have h₂ : StarSource (l*k) (radius (l*μ) r₀) e t J (fun r => U (F r)) := by
      refine ⟨(integrable_map_time U hF).mono_set
        (uIcc_subset_uIcc_right (Icc_subset_uIcc v.join)),?_⟩
      filter_upwards [hJ] with r hr hr'
      exact (hs _).trans (hr hr')
    have h₃ := h v hlen hw (integrable_map_time U hF) hi hj h₁ h₂
    constructor
    · intro r hr
      rw [he r (Icc_subset_Icc_right v.join.2 hr)]
      exact h₃.early r hr
    intro r hr
    rw [he r (Icc_subset_Icc_left v.join.1 hr)]
    exact h₃.late r hr
  rw [mul_assoc (2:ℝ) C]
  exact TwoBounds.pair (X := X)
    (hparts copy₁ (fun x => WithLp.norm_fst_le _ x) (fun x => (doubleStar_parts hk x).1)
      (fun _ hr => (v.pathDouble_parts s p hF hr).1))
    (hparts copy₂ (fun x => WithLp.norm_snd_le _ x) (fun x => (doubleStar_parts hk x).2.1)
      (fun _ hr => (v.pathDouble_parts s p hF hr).2))

/-- The sharper late-interval source condition in graph coordinates.
No small-frequency loss is imposed on the even part of the forcing. -/
theorem select_graph (s : Scales q R ε) (p : Profile ε ν) (n : ℕ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      let Q := scaleQ L
      let μ := scaleMu L
      ∀ {a e t l k r₀ I J : ℝ}
        {w : Schedule a t ((Q ^ 3)⁻¹)} {P : Graph ν →L[ℝ] Graph ν}
        {Y : Graph ν} {N : ℝ → FullGraph ν}
        (v : Window ν q R L μ l k (Real.sqrt Q)⁻¹ r₀ e w P Y),
        t - a ≤ Q ^ 2 → (∀ r ∈ Icc a t, w.lam r + w.shear r ≤ Q ^ n) →
        ∀ hN : IntervalIntegrable N volume a t, 0 ≤ I → 0 ≤ J →
          (∀ᵐ r, r ∈ Icc a e → ‖w.asEnergy s p k N r‖ ≤ I) →
          (∀ᵐ r, r ∈ Icc e t →
            graphStar s p (l*k) (w.graphForcing k N r) ≤ J * radius (l*μ) r₀ r) →
          FullBounds a e t (C * cost L μ k) (2 * Real.sqrt 2 * Q ^ (30*n+200))
            I J (radius (l*μ) r₀) (v.fullPath s p hN) := by
  obtain ⟨C,hC,hsel⟩ := select_double s p n
  refine ⟨Real.sqrt 2 * C,by positivity,?_⟩
  filter_upwards [hsel] with L h
  intro Q μ a e t l k r₀ I J w P Y N v hlen hw hN hi hj hI hJ
  have hF := w.asEnergy_integrable s p (v.join.1.trans v.join.2) k hN
  have he := TwoBounds.graph s p (h v hlen hw hF hi hj hI hJ)
  rw [mul_assoc (Real.sqrt 2) C, mul_comm (2:ℝ) (Real.sqrt 2),mul_assoc (Real.sqrt 2) 2]
  exact he

/-- All three estimates of ev:short, with the actual scale, zero-shear
frozen propagator and the physical time-change bounds. The exterior
schedule may vary after the projection has been fixed. -/
theorem clock_short (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C D G : ℝ, 0 < C ∧ 0 < D ∧ 0 < G ∧
      ∀ {L l k : ℝ}, 1 ≤ L → Tuned ν q R (scaleMu L) l → k ∈ Ioc (0:ℝ) (7/2) →
      ∃ P Y, Choice ν q (l*k) (l*scaleMu L) P Y ∧
        ∀ {a E c₀ e : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
          e ∈ Icc (-2 * duration c₀ l L) 0 →
        ∀ h : TimeChange.Evolution a (scaleQ L) (duration c₀ l L) l E lam B,
        ∀ hA : ContinuousOn (fun _ => graphOperator s p (l*k) 0) (Icc e 0),
        let w := clockSchedule h (scaleQ_pos L)
        let h₀ := l * scaleMu L
        GraphFrozenEstimate s p hA (graphProjection s p P) (l*k)
          (radius h₀ ((L ^ 78)⁻¹)) (C * cost L (scaleMu L) k) ∧
        (∀ r ∈ Icc e 0, ∀ f : FullGraph ν,
          graphStar s p (l*k) ((w.graphField s p k r - graphOperator s p (l*k) 0) f) ≤
            D * (Real.sqrt (scaleQ L))⁻¹ * ‖(graphEquiv s p).symm f‖) ∧
        (Band.sigma ν q (l*k) 0 < h₀ → ∀ r ∈ Icc e 0, ∀ u ∈ Icc r 0,
          ‖flow hA r u‖ ≤ G * (1 + (u - r)) * Real.exp (h₀ * (u - r))) := by
  have hkc := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  have hl₀ : 0 < 3 / 4 * Band.kc ν q 0 := by positivity
  obtain ⟨C,hC,hinv⟩ := short_graph_inverse s p
  obtain ⟨D,hD,herr⟩ := short_graph_perturbation s p hl₀ (Band.kc ν q 0 + 1)
  obtain ⟨G,hG,hflow⟩ := short_graph_forward s p
  refine ⟨C,D,G,hC,hD,hG,?_⟩
  intro L l k hL v hk
  obtain ⟨P,Y,hP⟩ := choice_exists s p (mul_pos (v.pos s p) hk.1) (l * scaleMu L)
  refine ⟨P,Y,hP,?_⟩
  intro a E c₀ e lam B hc he h hA w h₀
  have W := clock_window s p v hL hc h he hk hP
  refine ⟨hinv v hL hk hP W.length W.pos hA,?_,fun hσ => hflow v hk hσ hA⟩
  intro r hr
  have hr' := Icc_subset_Icc_left W.join.1 hr
  have hclose : |w.lam r - l| + w.shear r ≤ (Real.sqrt (scaleQ L))⁻¹ := W.close r hr
  have hb : w.lam r ≤ Band.kc ν q 0 + 1 := by
    linarith only [v.upper,le_abs_self (w.lam r - l),w.shear_nonneg _ hr',hclose,W.err.2]
  exact herr w hk v.lower r hr' hb hclose

/-- In ev:select one may use the source norm in the energy space and
the parity-weighted source on the last interval. -/
theorem clock_select_graph (s : Scales q R ε) (p : Profile ε ν) (E : ℝ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      ∀ {l k : ℝ}, Tuned ν q R (scaleMu L) l → k ∈ Ioc (0:ℝ) (7/2) →
      ∃ P Y, Choice ν q (l*k) (l*scaleMu L) P Y ∧
        ∀ {a c₀ : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
        ∀ h : TimeChange.Evolution a (scaleQ L) (duration c₀ l L) l E lam B,
        let w := clockSchedule h (scaleQ_pos L)
        let e := -duration c₀ l L
        let ρ := radius (l * scaleMu L) ((L ^ 78)⁻¹)
        ∃ v : Window ν q R L (scaleMu L) l k (Real.sqrt (scaleQ L))⁻¹ ((L ^ 78)⁻¹)
            e w P Y,
          ∀ {N : ℝ → FullGraph ν} {I J : ℝ} (hN : IntervalIntegrable N volume a 0),
            0 ≤ I → 0 ≤ J → (∀ᵐ r, r ∈ Icc a e → ‖w.asEnergy s p k N r‖ ≤ I) →
            (∀ᵐ r, r ∈ Icc e 0 → graphStar s p (l*k) (w.graphForcing k N r) ≤ J * ρ r) →
            FullBounds a e 0 (C * cost L (scaleMu L) k)
              (2 * Real.sqrt 2 * scaleQ L ^ (30*⌈E⌉₊+200)) I J ρ (v.fullPath s p hN) := by
  obtain ⟨C,hC,hs⟩ := select_graph s p ⌈E⌉₊
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hs] with L hL hsel
  intro l k v hk
  obtain ⟨P,Y,hw⟩ := choice_exists s p (mul_pos (v.pos s p) hk.1) (l * scaleMu L)
  refine ⟨P,Y,hw,?_⟩
  intro a c₀ lam B hc h w e ρ
  have hd := (scale_duration (v.pos s p) hL hc).1
  have he := clock_join (v.pos s p) hL hc
  have z := clock_window s p v hL hc h he hk hw
  refine ⟨z,?_⟩
  intro N I J hN hi hj hI hJ
  have hlen : 0 - a ≤ scaleQ L ^ 2 := by
    rw [zero_sub]
    exact (neg_le_abs a).trans h.length
  exact hsel z hlen (clock_bound h (scaleQ_ge_one L) hd.le) hN hi hj hI hJ

end GsqgSingular.Hyperplane
