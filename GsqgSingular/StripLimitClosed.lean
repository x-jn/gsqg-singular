/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitJoint

@[expose] public section

/-!
# The terminal scalar is a uniform limit of the true terminal rows

The scalar equation gives a time Lipschitz constant independent of the
truncation level, even though terminal H⁴ norms tend to infinity.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit

variable {α T M U : ℝ} {f z : Field} {ψ : Path} {v : Velocity}
variable {J : Set ℝ} {A : ℝ → ℝ}
variable {θ : ℕ → Path} {g : ℕ → Smooth} {u : ℕ → Velocity}

/-- The estimate uses only the two first spatial derivatives and the speed.
The endpoint t = T need not be included in either bound. -/
theorem time_to_T (hs : Solves α f T ψ v) (hb : ScalarBounds T ψ J M A)
    (hv : ∀ t ∈ Ico 0 T, ∀ x, ‖v t x‖ ≤ U) {s : ℝ} (ht : s ∈ Ico 0 T) (x : Point) :
    dist (ψ T x) (ψ s x) ≤ (U * M + U * M) * dist T s := by
  have hc : ContinuousOn (fun r => ψ r x) (Icc 0 T) :=
    hs.smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr, trivial⟩)
  have hc' : Tendsto (fun r => ψ r x) (𝓝[<] T) (𝓝 (ψ T x)) :=
    (hc T (right_mem_Icc.mpr hs.positive.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT hs.positive) Ico_subset_Icc_self))
  have hT : Tendsto (fun r : ℝ => r) (𝓝[<] T) (𝓝 T) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine le_of_tendsto_of_tendsto (hc'.dist (tendsto_const_nhds (x := ψ s x)))
    ((hT.dist (tendsto_const_nhds (x := s))).const_mul _) ?_
  filter_upwards [Ico_mem_nhdsLT hs.positive] with r hr
  rw [dist_eq_norm, dist_eq_norm]
  refine (convex_Ico (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => ψ τ x) (f' := fun τ => -(fderiv ℝ (ψ τ) x (v τ x)))
    (fun t h => (hs.transport t (Ico_subset_Icc_self h) x).mono Ico_subset_Icc_self) ?_ ht hr
  intro t h
  rw [norm_neg, EnergyUnique.gradient_components]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hn := (norm_nonneg _).trans (hv t h x)
  exact add_le_add (mul_le_mul ((norm_fst_le _).trans (hv t h x))
    ((hb [false] le_rfl t h).1 x) (norm_nonneg _) hn)
    (mul_le_mul ((norm_snd_le _).trans (hv t h x))
      ((hb [true] le_rfl t h).1 x) (norm_nonneg _) hn)

theorem terminal_rows (hs : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hb : ∀ n, ScalarBounds T (θ n) J M A)
    (hv : ∀ n, ∀ t ∈ Ico 0 T, ∀ x, ‖u n t x‖ ≤ U)
    (hψ : ∀ t ∈ Ico 0 T, Periodic (ψ t))
    (hp : ∀ b : ℝ, 0 < b → b < T → UniformMixed b θ ψ)
    (hz : TendstoUniformly ψ z (𝓝[<] T)) :
    TendstoUniformly (fun n => θ n T) z atTop := by
  have hT := (hs 0).positive
  have ht : Tendsto (fun r : ℝ => r) (𝓝[<] T) (𝓝 T) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsmall : Tendsto (fun s => (U * M + U * M) * dist T s) (𝓝[<] T) (𝓝 0) := by
    simpa only [dist_self, mul_zero] using
      ((tendsto_const_nhds (x := T)).dist ht).const_mul (U * M + U * M)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have hε' : 0 < ε / 3 := by positivity
  have hs' : ∀ᶠ s in 𝓝[<] T, s ∈ Ico 0 T := Ico_mem_nhdsLT hT
  obtain ⟨s, hst, h₁, h₂⟩ := (hs'.and ((hsmall.eventually (gt_mem_nhds hε')).and
    (Metric.tendstoUniformly_iff.mp hz _ hε'))).exists
  obtain ⟨b, hsb, hbt⟩ := exists_between hst.2
  have hb' := hst.1.trans_lt hsb
  filter_upwards [hp b hb' hbt 0 [] _ hε'] with n hn
  intro x
  have h₃ : dist (ψ s x) (θ n s x) < ε / 3 := by
    obtain ⟨y, hy, k, rfl⟩ := Quotient.exists_cell x
    rw [hψ s hst y k, (hs n).periodic s (Ico_subset_Icc_self hst) y k, dist_comm]
    simpa only [Real.dist_eq, derivative, differential, iteratedDerivWithin_zero] using
      hn s ⟨hst.1,hsb.le⟩ y hy
  have h₄ : dist (θ n s x) (θ n T x) < ε / 3 :=
    (dist_comm _ _).trans_lt ((time_to_T (hs n) (hb n) (hv n) hst x).trans_lt h₁)
  have h₅ := dist_triangle (z x) (ψ s x) (θ n s x)
  have h₆ := dist_triangle (z x) (θ n s x) (θ n T x)
  linarith only [h₂ x, h₃, h₄, h₅, h₆]

/-- Centering subtracts the mean of the selected limit, which is fixed
throughout the argument. The finite rows are allowed different means. -/
theorem centered_rows (hα : 1 < α) (hu : α ≤ 2)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hb : ∀ n, ScalarBounds T (θ n) J M A)
    (hv : ∀ n, ∀ t ∈ Ico 0 T, ∀ x, ‖u n t x‖ ≤ U)
    {p : Smooth} {φ : ℕ → ℕ} (hc : Tendsto (g ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) ψ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal T)
    (hz : TendstoUniformly ψ z (𝓝[<] T)) :
    TendstoUniformly (fun n x => θ (φ n) T x - mean p.val) z atTop := by
  let d := mean p.val
  let χ : Path := fun t x => ψ t x - -d
  have hsol (b : ℝ) (hb : 0 < b) (hbt : b < T) : Solves α p.val b χ v := by
    have h := Shift.solves_sub_const
      (hm.solves b hb (((ENNReal.ofReal_lt_ofReal_iff (hs 0).positive).mpr hbt).trans_eq hl.symm))
      (-d)
    have e : (fun x => center p.val x - -d) = p.val := funext fun x => by
      simp [center, d]
    rw [e] at h
    exact h
  have hp (t : ℝ) (ht : t ∈ Ico 0 T) : Periodic (χ t) := by
    obtain ⟨b, htb, hbt⟩ := exists_between ht.2
    exact (hsol b (ht.1.trans_lt htb) hbt).periodic t ⟨ht.1, htb.le⟩
  have hlim : TendstoUniformly χ (fun x => z x - -d) (𝓝[<] T) := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp hz ε hε] with t ht
    intro x
    simpa only [χ, Real.dist_eq, sub_sub_sub_cancel_right] using ht x
  have hrows := terminal_rows (fun n => hs (φ n)) (fun n => hb (φ n))
    (fun n => hv (φ n)) hp
    (fun b h₁ h₂ => (closed_convergence hα hu hc
      (fun n => Lifetime.restrict (hs (φ n)) h₁ h₂.le) (hsol b h₁ h₂)).1) hlim
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hrows ε hε] with n hn
  intro x
  rw [Real.dist_eq, show z x - (θ (φ n) T x - mean p.val) = z x - -d - θ (φ n) T x by
    unfold d
    ring, ← Real.dist_eq]
  exact hn x

end GsqgSingular.StripLimit
