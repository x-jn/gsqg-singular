/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitUniform
public import GsqgSingular.StripLimitClosed

@[expose] public section

/-! # Uniform convergence through the terminal time for finite solutions -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

open StripLimit

variable {T α M U : ℝ} {J : Set ℝ} {A : ℝ → ℝ}
variable {u : ℕ → Velocity} {θ : ℕ → Path} {f : Path} {g : ℕ → Field}

/-- Spatially uniform convergence as the row number increases and
the observation time is allowed to move in the closed interval. -/
def MovingLimit {E : Type*} [MetricSpace E] (T : ℝ)
    (F : ℕ → ℝ → Point → E) (f : ℝ → Point → E) : Prop :=
  ∀ t ∈ Icc 0 T, TendstoUniformly (fun p : ℕ × ℝ => F p.1 p.2)
    (f t) (atTop ×ˢ 𝓝[Icc 0 T] t)

theorem MovingLimit.uniform {E : Type*} [MetricSpace E]
    {F : ℕ → ℝ → Point → E} {p : ℝ → Point → E} (h : MovingLimit T F p) :
    TendstoUniformlyOn (fun n => (F n).uncurry) p.uncurry atTop
      (Icc 0 T ×ˢ (univ : Set Point)) := by
  have hfixed (s : ℝ) (hs : s ∈ Icc 0 T) (x : Point) :
      Tendsto (fun n => F n s x) atTop (𝓝 (p s x)) :=
    ((h s hs).tendsto_at x).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hs))
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let P (I : Set ℝ) := ∀ᶠ n in atTop, ∀ s ∈ I, ∀ x : Point,
    dist (p s x) (F n s x) < ε
  have hc : P (Icc 0 T) := by
    apply (show IsCompact (Icc 0 T) from isCompact_Icc).induction_on (p := P)
    · exact Eventually.of_forall fun _ _ hs => (notMem_empty _ hs).elim
    · exact fun _ _ hst ha => ha.mono fun _ hi s hs => hi s (hst hs)
    · exact fun _ _ ha hb => (ha.and hb).mono fun _ hi s hs => hs.elim (hi.1 s) (hi.2 s)
    intro t ht
    obtain ⟨N,hN,V,hV,he⟩ := Filter.eventually_prod_iff.mp
      (Metric.tendstoUniformly_iff.mp (h t ht) (ε/2) (half_pos hε))
    have hb (n : ℕ) (hn : N n) (s : ℝ) (hs : V s) (x : Point) :
        dist (p t x) (F n s x) < ε/2 := he hn hs x
    refine ⟨{s | V s} ∩ Icc 0 T, inter_mem hV self_mem_nhdsWithin,?_⟩
    filter_upwards [hN] with n hn s hs x
    have hd : dist (p s x) (p t x) ≤ ε/2 := by
      rw [dist_comm]
      exact le_of_tendsto (tendsto_const_nhds.dist (hfixed s hs.2 x))
        (hN.mono fun i hi => (hb i hi s hs.1 x).le)
    exact (dist_triangle _ (p t x) _).trans_lt
      ((add_lt_add_of_le_of_lt hd (hb n hn s hs.1 x)).trans_eq (add_halves ε))
  exact hc.mono fun _ hi z hz => hi z.1 hz.1 z.2

/-- No time continuity estimate for the velocity occurs here. -/
private theorem scalar_time (hs : ∀ n, Solves α (g n) T (θ n) (u n))
    (hb : ∀ n, ScalarBounds T (θ n) J M A)
    (hv : ∀ n, ∀ t ∈ Ico 0 T, ∀ x, ‖u n t x‖ ≤ U)
    (n : ℕ) {r s : ℝ} (hr : r ∈ Icc 0 T) (hs' : s ∈ Icc 0 T) (x : Point) :
    dist (θ n r x) (θ n s x) ≤ (U*M + U*M) * dist r s := by
  rcases hr.2.eq_or_lt with h₁ | h₁ <;> rcases hs'.2.eq_or_lt with h₂ | h₂
  · simp [h₁,h₂]
  · rw [h₁]
    exact time_to_T (hs n) (hb n) (hv n) ⟨hs'.1,h₂⟩ x
  · rw [h₂,dist_comm,dist_comm r]
    exact time_to_T (hs n) (hb n) (hv n) ⟨hr.1,h₁⟩ x
  rw [dist_eq_norm,dist_eq_norm]
  refine (convex_Ico (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => θ n t x) (f' := fun t => -(fderiv ℝ (θ n t) x (u n t x)))
    (fun t ht => ((hs n).transport t (Ico_subset_Icc_self ht) x).mono Ico_subset_Icc_self)
    ?_ ⟨hs'.1,h₂⟩ ⟨hr.1,h₁⟩
  intro t ht
  rw [norm_neg, EnergyUnique.gradient_components]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hn := (norm_nonneg _).trans (hv n t ht x)
  exact add_le_add (mul_le_mul ((norm_fst_le _).trans (hv n t ht x))
    ((hb n [false] le_rfl t ht).1 x) (norm_nonneg _) hn)
    (mul_le_mul ((norm_snd_le _).trans (hv n t ht x))
      ((hb n [true] le_rfl t ht).1 x) (norm_nonneg _) hn)

theorem moving_scalar (hs : ∀ n, Solves α (g n) T (θ n) (u n))
    (hb : ∀ n, ScalarBounds T (θ n) J M A)
    (hv : ∀ n, ∀ t ∈ Ico 0 T, ∀ x, ‖u n t x‖ ≤ U)
    (d : ℝ) (hp : ∀ t ∈ Icc 0 T, TendstoUniformly (fun n x => θ n t x - d) (f t) atTop) :
    MovingLimit T (fun n t x => θ n t x - d) f := by
  intro t ht
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have hlim : Tendsto (fun r : ℝ => (U*M+U*M) * dist t r) (𝓝[Icc 0 T] t) (𝓝 0) := by
    have hr : Tendsto id (𝓝[Icc 0 T] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := t)).dist hr).const_mul (U*M+U*M)
  have he := hlim.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [tendsto_fst.eventually (Metric.tendstoUniformly_iff.mp (hp t ht) _ (half_pos hε)),
    tendsto_snd.eventually (he.and self_mem_nhdsWithin)] with p h₁ h₂ x
  refine (dist_triangle _ (θ p.1 t x - d) _).trans_lt
    ((add_lt_add (h₁ x) (lt_of_le_of_lt ?_ h₂.1)).trans_eq (add_halves ε))
  rw [dist_sub_right]
  exact scalar_time hs hb hv p.1 ht h₂.2 x

end GsqgSingular.OffCenter
