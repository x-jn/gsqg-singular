/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SmoothTraceModes

@[expose] public section

/-!
# A Hölder velocity trace at the maximal time

The argument is conditional on spatial Hölder and sup bounds. There is no
assumed time modulus, bound on the gradient of the scalar, or convergence
of the fields at that time. The convergence holds uniformly on the entire
plane and in all strictly lower positive spatial Hölder seminorms.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace GsqgSingular.SmoothTrace

variable {α T M C β γ : ℝ} {f : Field} {θ : Path} {u : Velocity} {v : Point → Point}

/-- Convergence in a spatial Hölder seminorm, uniform on the periodic lift. -/
def SeminormLimit (T γ : ℝ) (u : Velocity) (v : Point → Point) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x y,
    dist (u t x - v x) (u t y - v y) ≤ ε * dist x y ^ γ

theorem seminorm_limit_filter {L : Filter ℝ} [L.NeBot] (ht : TendstoUniformly u v L)
    (h : ∀ᶠ t in L, ∀ x y, dist (u t x) (u t y) ≤ C * dist x y ^ β)
    (hg : 0 ≤ γ) (hgb : γ < β) : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, ∀ x y,
      dist (u t x - v x) (u t y - v y) ≤ ε * dist x y ^ γ := by
  intro ε he
  have hv (x y : Point) : dist (v x) (v y) ≤ C * dist x y ^ β :=
    le_of_tendsto ((ht.tendsto_at x).dist (ht.tendsto_at y)) (h.mono fun _ ht => ht x y)
  have hp := sub_pos.mpr hgb
  have hc : Continuous (fun r : ℝ => (2 * C) * r ^ (β - γ)) :=
    continuous_const.mul (Real.continuous_rpow_const hp.le)
  have hn : ∀ᶠ r : ℝ in 𝓝 0, 2 * C * r ^ (β-γ) < ε :=
    hc.continuousAt.eventually (gt_mem_nhds
      (by rwa [Real.zero_rpow hp.ne', mul_zero] : 2 * C * (0:ℝ) ^ (β-γ) < ε))
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hn
  have hb : 0 < ε * δ ^ γ / 2 := half_pos (mul_pos he (Real.rpow_pos_of_pos hδ γ))
  filter_upwards [h, Metric.tendstoUniformly_iff.mp ht _ hb] with t hC hu
  intro x y
  rcases lt_or_ge (dist x y) δ with near | far
  · have hr : 2 * C * dist x y ^ (β-γ) < ε := hd (show dist x y ∈ Metric.ball (0:ℝ) δ by
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg])
    have hl : dist (u t x - v x) (u t y - v y) ≤
        dist (u t x) (u t y) + dist (v x) (v y) := by
      simp only [dist_eq_norm]
      rw [sub_sub_sub_comm]
      exact norm_sub_le _ _
    rcases eq_or_ne x y with rfl | hxy
    · rw [dist_self]
      exact mul_nonneg he.le (Real.rpow_nonneg dist_nonneg _)
    calc
      _ ≤ C * dist x y ^ β + C * dist x y ^ β := hl.trans (add_le_add (hC x y) (hv x y))
      _ = 2 * C * dist x y ^ (β-γ) * dist x y ^ γ := by
        rw [mul_assoc (2*C), ← Real.rpow_add (dist_pos.mpr hxy), sub_add_cancel]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr.le (Real.rpow_nonneg dist_nonneg _)
  · have hb' (z : Point) : ‖u t z - v z‖ < ε * δ ^ γ / 2 := by
      rw [← dist_eq_norm, dist_comm]
      exact hu z
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (((add_lt_add (hb' x) (hb' y)).trans_eq
      (add_halves _)).le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hδ.le far hg) he.le))

theorem seminorm_limit (ht : TendstoUniformly u v (𝓝[<] T))
    (h : ∀ᶠ t in 𝓝[<] T, ∀ x y, dist (u t x) (u t y) ≤ C * dist x y ^ β)
    (hg : 0 ≤ γ) (hgb : γ < β) : SeminormLimit T γ u v :=
  seminorm_limit_filter ht h hg hgb

private theorem spatial_regular (hT : 0 < T)
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b θ u) :
    ∀ᶠ t in 𝓝[<] T, Continuous (u t) ∧ Periodic (u t) := by
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  obtain ⟨b, htb, hbt⟩ := exists_between ht.2
  have h := hs b (ht.1.trans_lt htb) hbt
  have ht' : t ∈ Icc 0 b := ⟨ht.1, htb.le⟩
  exact ⟨(EnergyUnique.velocity_slice h ht').continuous, h.velocityPeriodic _ ht'⟩

/-- A spatial Hölder bound with one positive exponent forces a uniform
one-sided velocity limit. -/
theorem velocity_limit (hT : 0 < T)
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b θ u)
    (hm : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ ≤ M) (hβ : 0 < β)
    (hh : ∀ t ∈ Ico 0 T, ∀ x y, dist (u t x) (u t y) ≤ C * dist x y ^ β) :
    ∃ v : Point → Point, Continuous v ∧ Periodic v ∧ TendstoUniformly u v (𝓝[<] T) := by
  have hme (t : ℝ) (ht : t ∈ Ico 0 T) : speedSqMean (u t) ≤ 2 * M ^ 2 := by
    obtain ⟨b, htb, hbt⟩ := exists_between ht.2
    have h := hs b (ht.1.trans_lt htb) hbt
    exact speed_le (EnergyUnique.velocity_slice h (t := t) ⟨ht.1, htb.le⟩).continuous (hm t ht)
  have hr := spatial_regular hT hs
  have hmh : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  have hl := velocity_mode_limits hT hs hme
  have hp : ∀ᶠ t in 𝓝[<] T, Periodic (fun x => (u t x).1) ∧
      (∀ x, ‖(u t x).1‖ ≤ M) ∧ ∀ x y, dist (u t x).1 (u t y).1 ≤ C * dist x y ^ β := by
    filter_upwards [hmh, hr] with t ht hj
    exact ⟨fun x k => congrArg Prod.fst (hj.2 x k), fun x =>
      (le_max_left _ ‖(u t x).2‖).trans (hm t ht x), fun x y =>
        (le_max_left _ (dist (u t x).2 (u t y).2)).trans (hh t ht x y)⟩
  have hq : ∀ᶠ t in 𝓝[<] T, Periodic (fun x => (u t x).2) ∧
      (∀ x, ‖(u t x).2‖ ≤ M) ∧ ∀ x y, dist (u t x).2 (u t y).2 ≤ C * dist x y ^ β := by
    filter_upwards [hmh, hr] with t ht hj
    exact ⟨fun x k => congrArg Prod.snd (hj.2 x k), fun x =>
      (le_max_right ‖(u t x).1‖ _).trans (hm t ht x), fun x y =>
        (le_max_right (dist (u t x).1 (u t y).1) _).trans (hh t ht x y)⟩
  obtain ⟨a, ha, pa, hA⟩ := uniform_of_fourier (F := fun t x => (u t x).1)
    hβ (hr.mono fun _ h => h.1.fst) hp (fun k => (hl k).1)
  obtain ⟨b, hb, pb, hB⟩ := uniform_of_fourier (F := fun t x => (u t x).2)
    hβ (hr.mono fun _ h => h.1.snd) hq (fun k => (hl k).2)
  refine ⟨fun x => (a x,b x), ha.prodMk hb, fun x k =>
    Prod.ext (pa x k) (pb x k), Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp hA ε he,
    Metric.tendstoUniformly_iff.mp hB ε he] with t h₁ h₂
  exact fun x => max_lt (h₁ x) (h₂ x)

/-- Specify the terminal velocity. Values after T carry no PDE meaning. -/
def close (T : ℝ) (u : Velocity) (v : Point → Point) : Velocity :=
  fun t => if t < T then u t else v

theorem close_uniform (h : TendstoUniformly u v (𝓝[<] T)) :
    TendstoUniformly (close T u v) v (𝓝 T) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  rw [← nhdsLT_sup_nhdsGE T, eventually_sup]
  constructor
  · filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformly_iff.mp h ε he] with t ht hh
    rw [close, ite_eq_left (show t < T from ht)]
    exact hh
  · filter_upwards [self_mem_nhdsWithin] with t ht
    intro x
    rw [close, ite_eq_right (not_lt.mpr (show T ≤ t from ht)), dist_self]
    exact he

theorem close_continuous
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b θ u)
    (hv : Continuous v) (h : TendstoUniformly u v (𝓝[<] T)) :
    ContinuousOn (Function.uncurry (close T u v)) (Icc 0 T ×ˢ (univ : Set Point)) := by
  rintro ⟨t,x⟩ htx
  rcases htx.1.2.eq_or_lt with he | ht
  · change t = T at he
    subst t
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.mpr ?_)
    intro ε hε
    have he := Metric.tendstoUniformly_iff.mp (close_uniform h) (ε/2) (half_pos hε)
    have hx := Metric.continuousAt_iff'.mp (hv.continuousAt (x := x)) (ε/2) (half_pos hε)
    filter_upwards [(continuous_fst.tendsto (T,x)).eventually he,
      (continuous_snd.tendsto (T,x)).eventually hx] with p hp hy
    change dist (close T u v p.1 p.2) (close T u v T x) < ε
    rw [show close T u v T = v by simp [close]]
    exact (dist_triangle _ (v p.2) _).trans_lt
      ((add_lt_add ((dist_comm _ _).trans_lt (hp p.2)) hy).trans_eq (add_halves ε))
  · obtain ⟨b, htb, hbt⟩ := exists_between ht
    have hb := hs b (htx.1.1.trans_lt htb) hbt
    let A := Icc 0 T ×ˢ (univ : Set Point)
    have hN : ∀ᶠ p in 𝓝[A] (t,x), p.1 < b :=
      ((continuous_fst.tendsto (t,x)).eventually (gt_mem_nhds htb)).filter_mono
        nhdsWithin_le_nhds
    have hmem : Icc 0 b ×ˢ (univ : Set Point) ∈ 𝓝[A] (t,x) := by
      filter_upwards [self_mem_nhdsWithin, hN] with p hp hp'
      exact ⟨⟨hp.1.1, hp'.le⟩, trivial⟩
    have hc := hb.velocitySmooth.continuousOn (x := (t,x))
      (show (t,x) ∈ Icc 0 b ×ˢ (univ : Set Point) from ⟨⟨htx.1.1, htb.le⟩, trivial⟩)
    refine (hc.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq_of_mem ?_ htx
    filter_upwards [hN] with p hp
    change close T u v p.1 p.2 = u p.1 p.2
    rw [close, ite_eq_left (hp.trans hbt)]

theorem maximal_congr {w : Velocity} (hm : Maximal α f θ u)
    (hl : lifetime α f = ENNReal.ofReal T) (hT : 0 < T)
    (hw : EqOn w u (Ico 0 T)) : Maximal α f θ w where
  positive := hm.positive
  solves b hb he := by
    have hbt := (ENNReal.ofReal_lt_ofReal_iff hT).mp (he.trans_eq hl)
    exact Lifetime.congr (hm.solves b hb he) (fun _ _ => rfl) (fun _ ht =>
      hw ⟨ht.1, ht.2.trans_lt hbt⟩)
  extendible := hm.extendible
  unique b ψ z h := by
    have hbt := (ENNReal.ofReal_lt_ofReal_iff hT).mp ((hm.extendible b ⟨ψ,z,h⟩).trans_eq hl)
    obtain ⟨h₁,h₂⟩ := hm.unique b ψ z h
    exact ⟨h₁, fun _ ht => (h₂ ht).trans (hw ⟨ht.1, ht.2.trans_lt hbt⟩).symm⟩

/-- The identified velocity remains the genuine maximal velocity.
The trace satisfies all prescribed spatial Hölder estimates, with exactly
the bounds used before T. The conclusion asserts no classical extension
of the scalar. -/
theorem terminal_velocity (hT : 0 < T) (h : Maximal α f θ u)
    (hl : lifetime α f = ENNReal.ofReal T)
    (hm : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ ≤ M)
    {J : Set ℝ} {A : ℝ → ℝ} (hj : ∃ β ∈ J, 0 < β)
    (hh : ∀ β ∈ J, ∀ t ∈ Ico 0 T, ∀ x y, dist (u t x) (u t y) ≤ A β * dist x y ^ β) :
    ∃ w : Velocity, Maximal α f θ w ∧ EqOn w u (Ico 0 T) ∧
      ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ (univ : Set Point)) ∧
      (∀ t ∈ Icc 0 T, Periodic (w t)) ∧ (∀ t ∈ Icc 0 T, ∀ x, ‖w t x‖ ≤ M) ∧
      (∀ β ∈ J, ∀ t ∈ Icc 0 T, ∀ x y, dist (w t x) (w t y) ≤ A β * dist x y ^ β) ∧
      TendstoUniformly w (w T) (𝓝[<] T) ∧
      ∀ β ∈ J, ∀ γ : ℝ, 0 ≤ γ → γ < β → SeminormLimit T γ w (w T) := by
  have hs (b : ℝ) (hb : 0 < b) (hbt : b < T) : Solves α f b θ u :=
    h.solves b hb (((ENNReal.ofReal_lt_ofReal_iff hT).mpr hbt).trans_eq hl.symm)
  obtain ⟨β, hβ, hp⟩ := hj
  obtain ⟨v, hv, pv, hlim⟩ := velocity_limit hT hs hm hp (hh β hβ)
  let w := close T u v
  have he : EqOn w u (Ico 0 T) := fun _ ht => by simp [w, close, ht.2]
  have ht : w T = v := by simp [w, close]
  have hw : TendstoUniformly w (w T) (𝓝[<] T) := by
    rw [ht]
    exact Metric.tendstoUniformly_iff.mpr fun ε hε =>
      (Metric.tendstoUniformly_iff.mp (close_uniform hlim) ε hε).filter_mono nhdsWithin_le_nhds
  have hi : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  refine ⟨w, maximal_congr h hl hT he, he, close_continuous hs hv hlim, ?_, ?_, ?_, hw, ?_⟩
  · intro t htm
    rcases htm.2.eq_or_lt with rfl | hlt
    · rwa [ht]
    · obtain ⟨b, htb, hbt⟩ := exists_between hlt
      rw [he ⟨htm.1,hlt⟩]
      exact (hs b (htm.1.trans_lt htb) hbt).velocityPeriodic t ⟨htm.1,htb.le⟩
  · intro t htm x
    rcases htm.2.eq_or_lt with rfl | hlt
    · rw [ht]
      exact le_of_tendsto (hlim.tendsto_at x).norm (hi.mono fun r hr => hm r hr x)
    · rw [he ⟨htm.1,hlt⟩]
      exact hm t ⟨htm.1,hlt⟩ x
  · intro γ hg t htm x y
    rcases htm.2.eq_or_lt with rfl | hlt
    · rw [ht]
      exact le_of_tendsto ((hlim.tendsto_at x).dist (hlim.tendsto_at y))
        (hi.mono fun r hr => hh γ hg r hr x y)
    · rw [he ⟨htm.1,hlt⟩]
      exact hh γ hg t ⟨htm.1,hlt⟩ x y
  · intro γ hg r hr hrg
    apply seminorm_limit (C := A γ) hw _ hr hrg
    exact hi.mono fun t htm => by rw [he htm]; exact hh γ hg t htm

/-- Joint continuity and periodicity imply uniform convergence in space
at every time, with one-sided convergence at both endpoints. -/
theorem continuous_uniform
    (hc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Point)))
    (hp : ∀ t ∈ Icc 0 T, Periodic (u t)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    TendstoUniformly u (u s) (𝓝[Icc 0 T] s) := by
  have hcell : TendstoUniformlyOn u (u s) (𝓝[Icc 0 T] s) cell := by
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (show IsCompact cell from isCompact_Icc), tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x hx
    have hr := hc.mono (Set.prod_mono_right (subset_univ cell))
    have h₁ : Tendsto (Function.uncurry u) (𝓝[Icc 0 T ×ˢ cell] (s,x)) (𝓝 (u s x)) :=
      hr (x := (s,x)) ⟨hs,hx⟩
    rw [nhdsWithin_prod_eq] at h₁
    have h₂ : Tendsto (u s) (𝓝[cell] x) (𝓝 (u s x)) :=
      (ContinuousOn.uncurry_left s hs hr) x hx
    exact ((h₂.comp tendsto_snd).prodMk_nhds h₁).mono_right (nhds_le_uniformity (u s x))
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformlyOn_iff.mp hcell ε hε]
    with t ht he
  intro x
  obtain ⟨y, hy, k, rfl⟩ := Quotient.exists_cell x
  rw [hp t ht y k, hp s hs y k]
  exact he y hy

theorem continuous_holder
    (hc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Point)))
    (hp : ∀ t ∈ Icc 0 T, Periodic (u t))
    (hh : ∀ t ∈ Icc 0 T, ∀ x y, dist (u t x) (u t y) ≤ C * dist x y ^ β)
    (hg : 0 ≤ γ) (hgb : γ < β) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[Icc 0 T] s, ∀ x y,
      dist (u t x - u s x) (u t y - u s y) ≤ ε * dist x y ^ γ := by
  have : (𝓝[Icc 0 T] s).NeBot := nhdsWithin_neBot_of_mem hs
  exact seminorm_limit_filter (C := C) (continuous_uniform hc hp hs)
    (eventually_mem_nhdsWithin.mono hh) hg hgb

/-- Continuity of the actual squared velocity mean, including its terminal
value. The value need not be constant. -/
theorem speed_continuous
    (hc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Point))) :
    ContinuousOn (fun t => speedSqMean (u t)) (Icc 0 T) := by
  have hr := hc.mono (Set.prod_mono_right (subset_univ cell))
  exact continuousOn_const.mul (EnergyUnique.continuous_integral
    (F := fun t x => (u t x).1 ^ 2 + (u t x).2 ^ 2) ((hr.fst.pow 2).add (hr.snd.pow 2)))

theorem speed_terminal (hT : 0 < T)
    (hc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Point))) :
    Tendsto (fun t => speedSqMean (u t)) (𝓝[<] T) (𝓝 (speedSqMean (u T))) := by
  have ht := (speed_continuous hc T (right_mem_Icc.mpr hT.le)).tendsto
  exact ht.mono_left (nhdsWithin_le_of_mem
    (mem_of_superset (Ico_mem_nhdsLT hT) Ico_subset_Icc_self))

/-- A conditional blowup criterion with a continuous terminal velocity.
The same centered datum and maximal velocity witness all bounds, including
the squared Euclidean kinetic-energy estimate at the terminal time. -/
theorem extract_velocity_trace (hα : 1 < α) (hu : α ≤ 2)
    {g : ℕ → SmoothStability.Smooth} {θ : ℕ → Path} {u : ℕ → Velocity}
    (hi : SmoothLimit.BoundedJets g)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hb : SmoothLimit.PrefixBound T θ)
    (htop : Tendsto (fun n => hsEnergy 4 (fourier (θ n T))) atTop atTop)
    (hm : ∀ n, ∀ t ∈ Ico 0 T, ∀ x, ‖u n t x‖ ≤ M)
    {J : Set ℝ} {A : ℝ → ℝ} (hj : ∃ β ∈ J, 0 < β)
    (hh : ∀ β ∈ J, ∀ n, ∀ t ∈ Ico 0 T, ∀ x y,
      dist (u n t x) (u n t y) ≤ A β * dist x y ^ β) :
    ∃ f : SmoothStability.Smooth, BlowupAt α T (center f.val) ∧
      ∃ ψ w, Maximal α (center f.val) ψ w ∧ Diverges α ψ T ∧
        ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ (univ : Set Point)) ∧
        (∀ t ∈ Icc 0 T, Periodic (w t)) ∧
        (∀ t ∈ Icc 0 T, speedSqMean (w t) ≤ 2 * M ^ 2) ∧
        Tendsto (fun t => speedSqMean (w t)) (𝓝[<] T) (𝓝 (speedSqMean (w T))) ∧
        (∀ t ∈ Icc 0 T, ∀ x, ‖w t x‖ ≤ M) ∧
        (∀ β ∈ J, ∀ t ∈ Icc 0 T, ∀ x y, dist (w t x) (w t y) ≤ A β * dist x y ^ β) ∧
        TendstoUniformly w (w T) (𝓝[<] T) ∧
        ∀ β ∈ J, ∀ γ : ℝ, 0 ≤ γ → γ < β → SeminormLimit T γ w (w T) := by
  obtain ⟨f, hblow, ψ, v, h, hd, hm', hh'⟩ :=
    SmoothLimit.extract_holder hα hu hi hs hb htop hm hh
  obtain ⟨w, hw, _, hc, hp, hM, hH, ht, hs'⟩ :=
    terminal_velocity (hs 0).positive h hblow.2.2.1 hm' hj hh'
  refine ⟨f, hblow, ψ, w, hw, hd, hc, hp, ?_, speed_terminal (hs 0).positive hc,
    hM, hH, ht, hs'⟩
  intro t htm
  exact speed_le (hc.comp_continuous (f := fun x => (t,x))
    (continuous_const.prodMk continuous_id) (fun _ => ⟨htm, trivial⟩)) (hM t htm)

end GsqgSingular.SmoothTrace
