/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SmoothTraceHolder
public import GsqgSingular.TerminalArea

@[expose] public section

/-!
# Passage from finite strip estimates to one datum

Row n contains strips 0 through n. Neither the amplitudes nor the profiles
need to agree between rows. Uniform majorants depend on the strip index.
The hypotheses concern true solutions on the full closed interval.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit

abbrev Amplitude := ℕ → ℕ → ℝ
abbrev Profile := ℕ → ℕ → Path

/-- A finite expansion of the scalar, including both endpoints. -/
def Expansion (T : ℝ) (a : Amplitude) (q : Profile) (θ : ℕ → Path) : Prop :=
  (∀ n i, i ≤ n → ∀ t ∈ Icc 0 T, SmoothPeriodic (q n i t)) ∧
  ∀ n, ∀ t ∈ Icc 0 T, ∀ x, θ n t x = ∑ i ∈ Finset.range (n+1), a n i * q n i t x

/-- The empty word includes the scalar itself. Every word through order m
uses the same summable majorant, independent of the truncation level. -/
def JetBound (a : Amplitude) (q : Profile) (I : Set ℝ) (m : ℕ) : Prop :=
  ∃ B : ℕ → ℝ, Summable B ∧ ∀ n i, i ≤ n → ∀ t ∈ I, ∀ w : List Bool, w.length ≤ m →
    ∀ x ∈ cell, |a n i| * |differential w (q n i t) x| ≤ B i

def InitialJets (a : Amplitude) (q : Profile) : Prop :=
  ∀ m, JetBound a q {0} m

def PrefixJets (T : ℝ) (a : Amplitude) (q : Profile) : Prop :=
  ∀ b : ℝ, 0 < b → b < T → JetBound a q (Icc 0 b) 4

/-- Here δ n is the terminal width of the last strip in row n.
The other strips only need a common maximum at the origin. -/
def LastDrop (α T c R : ℝ) (a : Amplitude) (q : Profile) (δ : ℕ → ℝ) : Prop :=
  (∀ n i, i ≤ n → 0 ≤ a n i ∧ ∀ x, q n i T x ≤ q n i T 0) ∧
  (∀ n, 0 < a n n ∧ 0 < δ n ∧ Terminal.AreaDrop (q n n T) 1 (δ n) c R) ∧
  Tendsto (fun n => a n n * δ n ^ (-α)) atTop atTop

/-- Optional summable bounds for the physical velocities of the strips,
with a separate spatial Hölder majorant for each exponent in J. -/
def VelocitySeries (α T : ℝ) (a : Amplitude) (q : Profile) (J : Set ℝ)
    (B : ℕ → ℝ) (D : ℝ → ℕ → ℝ) : Prop :=
  (Summable B ∧ ∀ n i, i ≤ n → ∀ t ∈ Ico 0 T, ∀ x,
    |a n i| * ‖Synthesis.velocity α (q n i t) x‖ ≤ B i) ∧
  ∀ β ∈ J, Summable (D β) ∧ ∀ n i, i ≤ n → ∀ t ∈ Ico 0 T, ∀ x y,
    |a n i| * dist (Synthesis.velocity α (q n i t) x) (Synthesis.velocity α (q n i t) y)
      ≤ D β i * dist x y ^ β

variable {α T c R : ℝ} {a : Amplitude} {q : Profile} {δ : ℕ → ℝ}
variable {g : ℕ → Smooth} {θ : ℕ → Path} {u : ℕ → Velocity}

/-- Differentiation on the lift commutes with every finite strip sum.
The smoothness hypothesis is only needed on the active indices. -/
theorem differential_sum (s : Finset ℕ) (b : ℕ → ℝ) (v : ℕ → Field)
    (hv : ∀ i ∈ s, SmoothPeriodic (v i)) (w : List Bool) :
    differential w (fun x => ∑ i ∈ s, b i * v i x) =
      fun x => ∑ i ∈ s, b i * differential w (v i) x := by
  induction w generalizing v with
  | nil => rfl
  | cons d w ih =>
    let z := Spatial.dir d
    let p : ℕ → Field := fun i x => fderiv ℝ (v i) x z
    have hp : ∀ i ∈ s, SmoothPeriodic (p i) :=
      fun i hi => Decay.smooth_periodic_deriv (hv i hi) z
    have he : (fun x => fderiv ℝ (fun y => ∑ i ∈ s, b i * v i y) x z) =
        fun x => ∑ i ∈ s, b i * p i x := by
      funext x
      have hd : ∀ i ∈ s, DifferentiableAt ℝ (v i) x :=
        fun i hi => (hv i hi).1.differentiable (by simp) x
      have hf : ∀ i ∈ s, DifferentiableAt ℝ (b i • v i) x :=
        fun i hi => (hd i hi).const_smul _
      change fderiv ℝ (fun y => ∑ i ∈ s, (b i • v i) y) x z = _
      rw [fderiv_fun_sum hf, sum_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [fderiv_const_smul (hd i hi)]
      rfl
    rw [differential, he, ih p hp]
    rfl

/-- A summable scalar majorant bounds all the active finite sums. -/
theorem norm_sum_le_series {E : Type*} [NormedAddCommGroup E] (s : Finset ℕ)
    {B : ℕ → ℝ} (hB : Summable B) (b : ℕ → E) (hb : ∀ i ∈ s, ‖b i‖ ≤ B i) :
    ‖∑ i ∈ s, b i‖ ≤ ∑' i, |B i| :=
  (norm_sum_le s b).trans ((Finset.sum_le_sum
    (fun i hi => (hb i hi).trans (le_abs_self _))).trans
      (hB.abs.sum_le_tsum s (fun _ _ => abs_nonneg _)))

theorem JetBound.uniform {I : Set ℝ} {m : ℕ} (hj : JetBound a q I m)
    (he : Expansion T a q θ) (hI : I ⊆ Icc 0 T) :
    ∃ M : ℝ, ∀ n, ∀ t ∈ I, ∀ f : Smooth, f.val = θ n t →
      ∀ w : List Bool, w.length ≤ m → ‖jet w f‖ ≤ M := by
  obtain ⟨B, hB, hb⟩ := hj
  refine ⟨∑' i, |B i|, fun n t ht f hf w hw => ?_⟩
  refine (ContinuousMap.norm_le _ (tsum_nonneg (fun i => abs_nonneg (B i)))).2 fun x => ?_
  have hp (i : ℕ) (hi : i ∈ Finset.range (n+1)) : SmoothPeriodic (q n i t) :=
    he.1 n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) t (hI ht)
  rw [jet_eq, hf, funext (he.2 n t (hI ht)),
    differential_sum _ (a n) (fun i => q n i t) hp w]
  refine norm_sum_le_series _ hB _ fun i hi => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hb n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) t ht w hw x x.property

/-- The inhomogeneous H^m energy is bounded using derivatives only through
order m. The factor 3^m counts the three terms in the exact recursion. -/
theorem energy_le_of_jets (m : ℕ) (f : Smooth) {M : ℝ}
    (h : ∀ w : List Bool, w.length ≤ m → ‖jet w f‖ ≤ M) :
    hsEnergy m (fourier f.val) ≤ 3 ^ m * M ^ 2 := by
  let z : Smooth := ⟨fun _ => 0, contDiff_const, fun _ _ => rfl⟩
  have hz : fourier z.val = 0 := by funext k; simp [fourier, z]
  have eq (i : ℕ) (p : Smooth) : sqDist i z.val p.val = hsEnergy i (fourier p.val) := by
    rw [sqDist, hz, sub_zero]
  induction m generalizing f with
  | zero =>
    rw [pow_zero, one_mul, ← eq]
    refine (zero_dist_le _ _).trans ?_
    rw [show onCell z = 0 from rfl, dist_zero_right]
    exact pow_le_pow_left₀ (norm_nonneg _) (h [] le_rfl) 2
  | succ m ih =>
    have hx : dx z = z := Spatial.ext (funext fun x => by simp [dx, z])
    have hy : dy z = z := Spatial.ext (funext fun x => by simp [dy, z])
    rw [← eq, succ_dist, hx, hy, eq, eq, eq]
    refine (add_le_add (add_le_add (ih f (fun w hw => h w (Nat.le_succ_of_le hw)))
      (ih (dx f) (fun w hw => h (false :: w) (Nat.succ_le_succ hw))))
      (ih (dy f) (fun w hw => h (true :: w) (Nat.succ_le_succ hw)))).trans_eq ?_
    ring

theorem InitialJets.bounded (hi : InitialJets a q)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n)) (he : Expansion T a q θ) :
    BoundedJets g := by
  intro w
  obtain ⟨M, hM⟩ := (hi w.length).uniform he (singleton_subset_iff.mpr
    (left_mem_Icc.mpr (hs 0).positive.le))
  exact ⟨M, fun n => hM n 0 rfl (g n) (hs n).initial.symm w le_rfl⟩

theorem PrefixJets.bounded (hp : PrefixJets T a q)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n)) (he : Expansion T a q θ) :
    PrefixBound T θ := by
  intro b hb hbt
  have hI : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hbt.le
  obtain ⟨M, hM⟩ := (hp b hb hbt).uniform he hI
  refine ⟨3 ^ 4 * M ^ 2, fun n t ht => ?_⟩
  let f : Smooth := ⟨θ n t, Lifetime.slice (hs n) (hI ht)⟩
  exact energy_le_of_jets 4 f (hM n t ht f rfl)

/-- The last strip's deficit survives all the other strips. The sums
need no sign restriction away from the maximum. -/
theorem LastDrop.full (hd : LastDrop α T c R a q δ) (he : Expansion T a q θ)
    (hT : 0 ≤ T) (n : ℕ) : Terminal.AreaDrop (θ n T) (a n n) (δ n) c R := by
  obtain ⟨_, A, hA, harea, hdrop⟩ := (hd.2.1 n).2.2
  have ht := right_mem_Icc.mpr hT
  have hi (i : ℕ) (h : i ∈ Finset.range (n+1)) :=
    hd.1 n i (Nat.le_of_lt_succ (Finset.mem_range.mp h))
  refine ⟨fun x => ?_, A, hA, harea, fun x hx => ⟨(hdrop x hx).1, ?_⟩⟩
  · rw [he.2 n T ht x, he.2 n T ht 0]
    exact Finset.sum_le_sum fun i h =>
      mul_le_mul_of_nonneg_left ((hi i h).2 x) (hi i h).1
  · rw [he.2 n T ht 0, he.2 n T ht x, ← Finset.sum_sub_distrib]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
      a n i * q n i T 0 - a n i * q n i T x) (fun i h =>
        sub_nonneg.mpr (mul_le_mul_of_nonneg_left ((hi i h).2 x) (hi i h).1))
          (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    rw [← mul_sub]
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left (hdrop x hx).2 (hd.2.1 n).1.le

theorem LastDrop.terminal_Z (hd : LastDrop α T c R a q δ)
    (hα : 1 < α) (hu : α < 2) (hc : 0 < c) (hR : 0 < R)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n)) (he : Expansion T a q θ) :
    Tendsto (fun n => Terminal.Z α (θ n T)) atTop atTop := by
  refine tendsto_atTop_mono ?_ (hd.2.2.const_mul_atTop (Terminal.areaConstant_pos hα hu hc hR))
  intro n
  have hT := (hs n).positive.le
  exact (hd.full he hT n).le_Z hα hu (Lifetime.slice (hs n) (right_mem_Icc.mpr hT))
    hc hR (hd.2.1 n).2.1 (hd.2.1 n).1

/-- An independent entry point for constructions which control the
terminal fractional Laplacian of the entire scalar directly. -/
theorem terminal_energy_of_Z (hα : 1 < α) (hu : α ≤ 2)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hz : Tendsto (fun n => Terminal.Z α (θ n T)) atTop atTop) :
    Tendsto (fun n => hsEnergy 4 (fourier (θ n T))) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [hz.eventually (eventually_gt_atTop (Wiener.embedding * Real.sqrt B))]
    with n hn
  apply le_of_not_gt
  intro h
  exact hn.not_ge ((Terminal.Z_le_h4 hα hu
    (Lifetime.slice (hs n) (right_mem_Icc.mpr (hs n).positive.le))).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.le) Wiener.embedding_pos.le))

theorem LastDrop.terminal_energy (hd : LastDrop α T c R a q δ)
    (hα : 1 < α) (hu : α < 2) (hc : 0 < c) (hR : 0 < R)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n)) (he : Expansion T a q θ) :
    Tendsto (fun n => hsEnergy 4 (fourier (θ n T))) atTop atTop :=
  terminal_energy_of_Z hα hu.le hs (hd.terminal_Z hα hu hc hR hs he)

/-- Exact lifetime for one centered smooth datum, conditional on the finite
row construction. The whole family solves the original unforced equation
up to T. The maximal trajectory belongs to the limit datum. -/
theorem extract (hα : 1 < α) (hu : α < 2) (hc : 0 < c) (hR : 0 < R)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n)) (he : Expansion T a q θ)
    (hi : InitialJets a q) (hp : PrefixJets T a q) (hd : LastDrop α T c R a q δ) :
    ∃ (f : Smooth) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 f) ∧
      BlowupAt α T (center f.val) ∧
      ∃ χ v, Maximal α (center f.val) χ v ∧ Diverges α χ T ∧
        ∀ t ∈ Ico 0 T,
          Tendsto (fun n => speedSqMean (u (φ n) t)) atTop (𝓝 (speedSqMean (v t))) ∧
          ∀ x, Tendsto (fun n => u (φ n) t x) atTop (𝓝 (v t x)) :=
  SmoothLimit.extract_centered hα hu.le (hi.bounded hs he) hs (hp.bounded hs he)
    (hd.terminal_energy hα hu hc hR hs he)

end GsqgSingular.StripLimit
