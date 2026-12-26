/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GalerkinLimit
public import GsqgSingular.ModeRegularity
public import GsqgSingular.Stability
public import GsqgSingular.GalerkinBounds
public import GsqgSingular.FiniteODE
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section

/-!
# Strong convergence of the whole Galerkin sequence

Uniqueness identifies each cluster point with the Fourier coefficients of
the classical solution. Polynomial moments yield summable majorants for
every differentiated convolution. This gives convergence in all weighted
Wiener norms uniformly on the closed interval, also after time differentiation.
-/

noncomputable section
open Set Filter Topology

namespace GsqgSingular.Galerkin
open Decay

variable {α S : ℝ} {f : Field} {θ : Path} {u : Velocity}
  {a c d : ℕ → Orbit} {b g h : Orbit}

/-- Every ultrafilter finer than the cofinite one gives the same limit. -/
theorem coefficient_convergence (hα : 1 < α) (hu : α ≤ 2) (hθ : Solves α f S θ u)
    (ht : ∀ N, Truncated α S N (fourier f) (a N)) (hb : Bounds S a)
    {t : ℝ} (h : t ∈ Icc 0 S) (k : Mode) :
    Tendsto (fun N => a N t k) atTop (𝓝 (fourier (θ t) k)) := by
  rw [Filter.tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨b, hp⟩ := pointwise_limit ht hb U
  obtain ⟨hi, hs, hr, ho⟩ := limit_properties hu hθ.positive ht hb hU hp
  have hf : SmoothPeriodic f := hθ.initial ▸ Lifetime.slice hθ (left_mem_Icc.mpr hθ.positive.le)
  have hsynth := solves_of_modes hu hθ.positive hf hi hs hr ho
  have he : θ t = Synthesis.realSeries (b t) := (Stability.unique_closed hα hu hθ hsynth).1 h
  rw [he, Synthesis.coefficient (hs t h) (hr.moments h).summable k]
  exact hp t h k

/-- Rapid decay with a uniform constant for each spatial moment. -/
private def FamilyRapid (S : ℝ) (c : ℕ → Orbit) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∀ N, ∀ t ∈ Icc 0 S, ∀ k, weight k ^ m * ‖c N t k‖ ≤ C

private theorem FamilyRapid.each (hc : FamilyRapid S c) (N : ℕ) : Rapid S (c N) := by
  intro m
  obtain ⟨C, hC⟩ := hc m
  exact ⟨C, hC N⟩

private theorem FamilyRapid.majorant (hc : FamilyRapid S c) (m : ℕ) :
    ∃ B : Mode → ℝ, Summable B ∧ ∀ N, ∀ t ∈ Icc 0 S, ∀ k,
      weight k ^ m * ‖c N t k‖ ≤ B k := by
  obtain ⟨C, hC⟩ := hc (m + 4)
  refine ⟨_, summable_plane.mul_left C, fun N t ht k => ?_⟩
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos (weight_pos k) _)]
  calc
    _ = weight k ^ (m + 4) * ‖c N t k‖ := by rw [pow_add]; ring
    _ ≤ C := hC N t ht k

private theorem FamilyRapid.rhs_majorant (hc : FamilyRapid S c) (hd : FamilyRapid S d)
    (hu : α ≤ 2) (m : ℕ) :
    ∃ B : Mode → ℝ, Summable B ∧ ∀ N, ∀ t ∈ Icc 0 S, ∀ k p : Mode,
      weight k ^ m * ‖rhsTerm α (c N t) (d N t) p (k - p)‖ ≤ B p := by
  obtain ⟨A, hA, hac⟩ := hc.majorant (m + 1)
  obtain ⟨C, hC⟩ := hd (m + 1)
  refine ⟨_, hA.mul_right C, fun N t ht k p => ?_⟩
  have h₁ := hac N t ht p
  have h₂ := hC N t ht (k - p)
  have hA₀ := (mul_nonneg (pow_nonneg (weight_pos p).le _) (norm_nonneg _)).trans h₁
  have hterm := rhsTerm_bound hu m (c N t) (d N t) p (k - p)
  rw [add_sub_cancel] at hterm
  exact hterm.trans (mul_le_mul h₁ h₂
    (mul_nonneg (pow_nonneg (weight_pos _).le _) (norm_nonneg _)) hA₀)

/-- The two sides evolve by identical algebraic formulas except for projection. -/
private structure Approx (S : ℝ) (c : ℕ → Orbit) (g : Orbit) : Prop where
  family : FamilyRapid S c
  rapid : Rapid S g
  joint : ∀ t ∈ Icc 0 S, ∀ k, Tendsto (fun z : ℕ × ℝ => c z.1 z.2 k)
      (atTop ×ˢ 𝓝[Icc 0 S] t) (𝓝 (g t k))

private theorem Approx.add (hc : Approx S c g) (hd : Approx S d h) :
    Approx S (fun N t k => c N t k + d N t k) (fun t k => g t k + h t k) := by
  refine ⟨?_, hc.rapid.add hd.rapid, fun t ht k => (hc.joint t ht k).add (hd.joint t ht k)⟩
  intro m
  obtain ⟨C, hC⟩ := hc.family m
  obtain ⟨D, hD⟩ := hd.family m
  refine ⟨C + D, fun N t ht k => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (weight_pos k).le _)).trans ?_
  rw [mul_add]
  exact add_le_add (hC N t ht k) (hD N t ht k)

private theorem Approx.bilinear (hc : Approx S c g) (hd : Approx S d h) (hu : α ≤ 2) :
    Approx S (fun N t => project N (rhs α (c N t) (d N t))) (fun t => rhs α (g t) (h t)) := by
  refine ⟨?_, hc.rapid.bilinear hd.rapid hu, ?_⟩
  · intro m
    obtain ⟨B, hB, hmajor⟩ := hc.family.rhs_majorant hd.family hu m
    refine ⟨∑' p, B p, fun N t ht k => ?_⟩
    have hs := (hc.family.each N).rhs_summable (hd.family.each N) hu ht k
    have hbd : weight k ^ m * ‖rhs α (c N t) (d N t) k‖ ≤ ∑' p, B p := by
      refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs)
        (pow_nonneg (weight_pos k).le m)).trans ?_
      rw [← tsum_mul_left]
      exact (hs.mul_left _).tsum_le_tsum (hmajor N t ht k) hB
    dsimp only [project]
    split
    · exact hbd
    · rw [norm_zero, mul_zero]
      exact (mul_nonneg (pow_nonneg (weight_pos _).le _) (norm_nonneg _)).trans hbd
  · intro t ht k
    let L := (atTop : Filter ℕ) ×ˢ 𝓝[Icc 0 S] t
    obtain ⟨B, hB, hmajor⟩ := hc.family.rhs_majorant hd.family hu 0
    simp only [pow_zero, one_mul] at hmajor
    have hall : Tendsto (fun z : ℕ × ℝ => rhs α (c z.1 z.2) (d z.1 z.2) k)
        L (𝓝 (rhs α (g t) (h t) k)) := by
      refine tendsto_tsum_of_dominated_convergence
        (f := fun (z : ℕ × ℝ) p => rhsTerm α (c z.1 z.2) (d z.1 z.2) p (k - p))
        (g := fun p => rhsTerm α (g t) (h t) p (k - p)) hB (fun p => ?_) ?_
      · exact (tendsto_const_nhds.mul (hc.joint t ht p)).mul (hd.joint t ht (k - p))
      · have ht' : ∀ᶠ z : ℕ × ℝ in L, z.2 ∈ Icc 0 S :=
          tendsto_snd.eventually (show ∀ᶠ y in 𝓝[Icc 0 S] t, y ∈ Icc 0 S from self_mem_nhdsWithin)
        exact ht'.mono fun z hz => hmajor z.1 z.2 hz k
    apply hall.congr'
    have hk : ∀ᶠ z : ℕ × ℝ in L, k ∈ box z.1 := tendsto_fst.eventually (eventually_in_box k)
    filter_upwards [hk] with z hz
    simp only [project, ite_eq_left hz]

/-- Pairs of differential expressions generated by the truncated and limiting equations. -/
private inductive Pair (α : ℝ) (a : ℕ → Orbit) (b : Orbit) : (ℕ → Orbit) → Orbit → Prop
  | base : Pair α a b a b
  | add {c d : ℕ → Orbit} {g h : Orbit} : Pair α a b c g → Pair α a b d h →
      Pair α a b (fun N t k => c N t k + d N t k) (fun t k => g t k + h t k)
  | bil {c d : ℕ → Orbit} {g h : Orbit} : Pair α a b c g → Pair α a b d h →
      Pair α a b (fun N t => project N (rhs α (c N t) (d N t))) (fun t => rhs α (g t) (h t))

private theorem Pair.approx (hp : Pair α a b c g) (hu : α ≤ 2) (ha : Approx S a b) :
    Approx S c g := by
  induction hp with
  | base => exact ha
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | bil _ _ h₁ h₂ => exact h₁.bilinear h₂ hu

private theorem Pair.derivative (hp : Pair α a b c g) (hu : α ≤ 2) (ha : Approx S a b)
    (ht : ∀ N, ModeDeriv S (a N) (fun t => project N (rhs α (a N t) (a N t))))
    (ho : ODE α S b) :
    ∃ d h, Pair α a b d h ∧ (∀ N, ModeDeriv S (c N) (d N)) ∧ ModeDeriv S g h := by
  induction hp with
  | base => exact ⟨_, _, .bil .base .base, ht, ho⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨_, _, h₁, d₁, e₁⟩ := ih₁
    obtain ⟨_, _, h₂, d₂, e₂⟩ := ih₂
    exact ⟨_, _, .add h₁ h₂, fun N => (d₁ N).add (d₂ N), e₁.add e₂⟩
  | bil p q ih₁ ih₂ =>
    obtain ⟨_, _, h₁, d₁, e₁⟩ := ih₁
    obtain ⟨_, _, h₂, d₂, e₂⟩ := ih₂
    have hp := p.approx hu ha
    have hq := q.approx hu ha
    have hr := h₁.approx hu ha
    have hs := h₂.approx hu ha
    refine ⟨_, _, .add (.bil h₁ q) (.bil p h₂), ?_,
      e₁.bilinear e₂ hp.rapid hq.rapid hr.rapid hs.rapid hu⟩
    intro N t h k
    by_cases hk : k ∈ box N
    · simp only [project, ite_eq_left hk]
      exact (d₁ N).bilinear (d₂ N) (hp.family.each N) (hq.family.each N)
        (hr.family.each N) (hs.family.each N) hu t h k
    · simp only [project, ite_eq_right hk, add_zero]
      exact (hasDerivAt_const t (0 : ℂ)).hasDerivWithinAt

private theorem iterated_pair (hu : α ≤ 2) (hS : 0 < S) (ha : Approx S a b)
    (ht : ∀ N, ModeDeriv S (a N) (fun t => project N (rhs α (a N t) (a N t))))
    (ho : ODE α S b) (n : ℕ) :
    ∃ c g, Pair α a b c g ∧
      (∀ N k, EqOn (iteratedDerivWithin n (fun r => a N r k) (Icc 0 S))
        (fun r => c N r k) (Icc 0 S)) ∧
      ∀ k, EqOn (iteratedDerivWithin n (fun r => b r k) (Icc 0 S))
        (fun r => g r k) (Icc 0 S) := by
  induction n with
  | zero =>
    refine ⟨_, _, .base, fun N k => ?_, fun k => ?_⟩ <;>
      rw [iteratedDerivWithin_zero] <;> exact fun _ _ => rfl
  | succ n ih =>
    obtain ⟨_, _, hp, hc, hg⟩ := ih
    obtain ⟨_, _, hd, h₁, h₂⟩ := hp.derivative hu ha ht ho
    refine ⟨_, _, hd, fun N k t h => ?_, fun k t h => ?_⟩
    · rw [iteratedDerivWithin_succ]
      exact (derivWithin_congr (hc N k) (hc N k h)).trans
        ((h₁ N t h k).derivWithin (uniqueDiffOn_Icc hS t h))
    · rw [iteratedDerivWithin_succ]
      exact (derivWithin_congr (hg k) (hg k h)).trans
        ((h₂ t h k).derivWithin (uniqueDiffOn_Icc hS t h))

/-- The real, nonnegative summands of the error in a weighted Fourier norm. -/
def jetError (m n : ℕ) (S : ℝ) (v w : Orbit) (t : ℝ) (k : Mode) : ℝ :=
  weight k ^ m * ‖iteratedDerivWithin n (fun r => v r k) (Icc 0 S) t -
    iteratedDerivWithin n (fun r => w r k) (Icc 0 S) t‖

/-- Spatial Wiener moments of every time derivative converge uniformly on the
closed interval. The majorant is supplied together with the convergence, so no
default value of a divergent sum can witness the conclusion. -/
theorem jet_convergence (hα : 1 < α) (hu : α ≤ 2) (hθ : Solves α f S θ u)
    (ht : ∀ N, Truncated α S N (fourier f) (a N)) (hb : Bounds S a) (m n : ℕ) :
    let b : Orbit := fun t => fourier (θ t)
    (∃ B : Mode → ℝ, Summable B ∧ ∀ N, ∀ t ∈ Icc 0 S, ∀ k,
      ‖jetError m n S (a N) b t k‖ ≤ B k) ∧
    TendstoUniformlyOn (fun N t => ∑' k, jetError m n S (a N) b t k)
      (fun _ => 0) atTop (Icc 0 S) := by
  intro b
  have hp (t : ℝ) (h : t ∈ Icc 0 S) (k : Mode) :
      Tendsto (fun N => a N t k) atTop (𝓝 (b t k)) := coefficient_convergence hα hu hθ ht hb h k
  have hS := hθ.positive
  obtain ⟨_, _, hr, ho⟩ := limit_properties hu hS ht hb le_rfl hp
  have ha : Approx S a b := by
    refine ⟨?_, hr, fun _ h k => joint_truncation_limit hu ht hb hp h k⟩
    intro j
    obtain ⟨C, _, hC⟩ := uniform_rapid ht hb j
    exact ⟨C, hC⟩
  have hd (N) : ModeDeriv S (a N) (fun t => project N (rhs α (a N t) (a N t))) := (ht N).deriv
  obtain ⟨c, g, hpair, hc, hg⟩ := iterated_pair hu hS ha hd ho n
  have hconv := hpair.approx hu ha
  obtain ⟨_, _, _, _, hg'⟩ := hpair.derivative hu ha hd ho
  obtain ⟨A, hA, h₁⟩ := hconv.family.majorant m
  obtain ⟨B, hB, h₂⟩ := hconv.rapid.uniformSeries m
  have hmajor (N) (t) (h : t ∈ Icc 0 S) (k : Mode) :
      ‖jetError m n S (a N) b t k‖ ≤ (A + B) k := by
    have hw := pow_nonneg (weight_pos k).le m
    rw [jetError, hc N k h, hg k h, Real.norm_of_nonneg (mul_nonneg hw (norm_nonneg _))]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw).trans ?_
    rw [mul_add]
    exact add_le_add (h₁ N t h k) (h₂ k t h)
  refine ⟨⟨_, hA.add hB, hmajor⟩, ?_⟩
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro t h
  let L := (atTop : Filter ℕ) ×ˢ 𝓝[Icc 0 S] t
  have hm : ∀ᶠ z : ℕ × ℝ in L, z.2 ∈ Icc 0 S :=
    tendsto_snd.eventually (show ∀ᶠ y in 𝓝[Icc 0 S] t, y ∈ Icc 0 S from self_mem_nhdsWithin)
  have hlimit : Tendsto (fun z : ℕ × ℝ => ∑' k, jetError m n S (a z.1) b z.2 k)
      L (𝓝 (∑' _ : Mode, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun (z : ℕ × ℝ) k => jetError m n S (a z.1) b z.2 k)
      (g := fun _ => 0) (hA.add hB) (fun k => ?_) (hm.mono fun z hz => hmajor z.1 z.2 hz)
    have hlim : Tendsto (fun z : ℕ × ℝ => g z.2 k) L (𝓝 (g t k)) :=
      (hg' t h k).continuousWithinAt.tendsto.comp tendsto_snd
    have hv := (tendsto_const_nhds (x := weight k ^ m)).mul ((hconv.joint t h k).sub hlim).norm
    rw [sub_self, norm_zero, mul_zero] at hv
    apply hv.congr'
    filter_upwards [hm] with z hz
    simp only [jetError, hc z.1 k hz, hg k hz]
  rw [tsum_zero] at hlimit
  exact (tendsto_const_nhds.prodMk_nhds hlimit).mono_right (nhds_le_uniformity 0)

/-- For every smooth periodic datum and every finite upper bound K on its
squared H⁴ norm, the time S depends only on K and the exponent. On this
interval the classical solution is the limit of *any* family of rectangular
Galerkin solutions. Existence of the approximations is included. -/
theorem common_convergence (hα : 1 < α) (hu : α ≤ 2) (K : ℝ) :
    ∃ S : ℝ, 0 < S ∧ ∀ f : Field, SmoothPeriodic f → hsEnergy 4 (fourier f) ≤ K →
      (∃ a : ℕ → Orbit, ∀ N, Truncated α S N (fourier f) (a N)) ∧
      ∃ θ u, Solves α f S θ u ∧ ∀ a : ℕ → Orbit, (∀ N, Truncated α S N (fourier f) (a N)) →
      ∀ m n : ℕ, let b : Orbit := fun t => fourier (θ t);
        (∃ B : Mode → ℝ, Summable B ∧ ∀ N, ∀ t ∈ Icc 0 S, ∀ k,
          ‖jetError m n S (a N) b t k‖ ≤ B k) ∧
        TendstoUniformlyOn (fun N t => ∑' k, jetError m n S (a N) b t k)
          (fun _ => 0) atTop (Icc 0 S) := by
  obtain ⟨S, hS, hbound⟩ := uniform_bounds hα hu K
  refine ⟨S, hS, fun f hf hK => ?_⟩
  choose a ha using fun N => truncated_exists hα hu hS N (fourier f) (Synthesis.fourier_symmetric f)
  obtain ⟨b, hi, hs, hr, ho⟩ := limit_exists hu hS ha (hbound f hf hK a ha)
  have hθ := solves_of_modes hu hS hf hi hs hr ho
  exact ⟨⟨a, ha⟩, _, _, hθ, fun c hc => jet_convergence hα hu hθ hc (hbound f hf hK c hc)⟩

end GsqgSingular.Galerkin
