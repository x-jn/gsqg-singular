/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SmoothStability
public import GsqgSingular.Local
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

/-!
# Openness of survival and continuous dependence for smooth data

We give the same-order estimate at each fixed smooth datum in Hᵐ for
m ≥ 4. The space of smooth periodic data has the topology of simultaneous
convergence in all integer Sobolev norms. The map to continuous paths with
values in this space is continuous on its open domain.
-/

noncomputable section
open Set Filter
open scoped ENNReal Topology lp
namespace GsqgSingular.SmoothStability
open Galerkin

variable {α S : ℝ} {m : ℕ} {f g : Field} {θ ψ : Path} {u v : Velocity}

/-- A ball in the same Sobolev order as the comparison estimate suffices
for survival through the reference endpoint. No zero-mode restriction is used. -/
theorem stability (hα : 1 < α) (hu : α ≤ 2) (hm : 4 ≤ m)
    (h : Solves α f S θ u) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ g, SmoothPeriodic g → sqDist m f g * A < 1 →
      ExistsThrough α g S ∧ ∀ ψ v, Solves α g S ψ v →
        ∀ t ∈ Icc 0 S, sqDist m (θ t) (ψ t) ≤ sqDist m f g * A := by
  obtain ⟨A, hA, ha⟩ := relative hα hu hm h
  refine ⟨A, hA, fun g hg hi => ⟨?_, fun _ _ j => ha le_rfl j hi⟩⟩
  by_contra hn
  obtain ⟨ψ, v, hj, hd⟩ := localTheory hα hu g hg
  have hlo := Lifetime.lifetime_le_of_not_closed h.positive hn
  have hfin := (hlo.trans_lt ENNReal.ofReal_lt_top).ne
  let T := (lifetime α g).toReal
  have ht : 0 < T := ENNReal.toReal_pos hj.positive.ne' hfin
  have heq : ENNReal.ofReal T = lifetime α g := ENNReal.ofReal_toReal hfin
  have hts : T ≤ S := (ENNReal.ofReal_le_ofReal_iff h.positive.le).mp (heq.trans_le hlo)
  have hsol (b : ℝ) (hb : 0 < b) (hbT : b < T) : Solves α g b ψ v :=
    hj.solves b hb (((ENNReal.ofReal_lt_ofReal_iff ht).mpr hbT).trans_eq heq)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.positive.le)
    (h.hs_continuous 4)
  obtain ⟨t, hr, hbig⟩ := Wiener.arbitrarily_large hα hu ht
    (fun b hb hbt => let j := hsol b hb hbt; ⟨hb, j.smooth, j.periodic⟩)
    (hd T heq.symm) ht
    (Wiener.embedding * Real.sqrt (2 * (hsEnergy 4 (fourier (θ x)) + 1)))
  have ht₀ := (max_lt_iff.mp hr.1).1
  have htS := hr.2.le.trans hts
  have j := hsol t ht₀ hr.2
  have htt := right_mem_Icc.mpr ht₀.le
  have hf' := Lifetime.slice h (show t ∈ Icc 0 S from ⟨ht₀.le, htS⟩)
  have hg' := Lifetime.slice j htt
  have he := (dist_mono hm hf' hg').trans ((ha htS j hi t htt).trans hi.le)
  refine hbig.not_ge ((Wiener.le_h4_of_smooth hα hu hg').trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((energy_le_add_dist 4 hf' hg').trans
    (mul_le_mul_of_nonneg_left (add_le_add (hx ⟨ht₀.le, htS⟩) he) (by norm_num))))
    Wiener.embedding_pos.le

/-- Smooth spatial data with the topology determined by all Hᵐ norms. -/
structure Smooth where
  val : Field
  regular : SmoothPeriodic val

theorem weighted_norm (m : ℕ) (k : Mode) (z : ℂ) :
    ‖Real.sqrt (hsWeight m k) • z‖ ^ 2 = hsWeight m k * ‖z‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Triad.weight_nonneg m k)]

/-- Coordinates in the Hilbert spaces defining the smooth topology. -/
def observe (f : Smooth) (m : ℕ) : ℓ²(Mode, ℂ) := by
  refine ⟨fun k => Real.sqrt (hsWeight m k) • fourier f.val k, memℓp_gen ?_⟩
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, weighted_norm] using
    Wiener.summable_hs f.regular m

instance : TopologicalSpace Smooth := TopologicalSpace.induced observe inferInstance

theorem continuous_observe (m : ℕ) : Continuous (fun f => observe f m) :=
  (continuous_apply m).comp (continuous_induced_dom (f := observe))

theorem dist_sq_eq (m : ℕ) (f g : Smooth) :
    dist (observe g m) (observe f m) ^ 2 = sqDist m f.val g.val := by
  have he := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (observe g m - observe f m)
  rw [dist_eq_norm]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at he
  refine he.trans ?_
  apply tsum_congr
  intro k
  change ‖Real.sqrt (hsWeight m k) • fourier g.val k -
    Real.sqrt (hsWeight m k) • fourier f.val k‖ ^ 2 =
    hsWeight m k * ‖fourier g.val k - fourier f.val k‖ ^ 2
  rw [← smul_sub, weighted_norm]

theorem continuous_sqDist (m : ℕ) (f : Smooth) :
    Continuous (fun g : Smooth => sqDist m f.val g.val) := by
  simp_rw [← dist_sq_eq]
  exact ((continuous_observe m).dist continuous_const).pow 2

/-- The open set of data surviving to a fixed closed time. -/
def domain (α S : ℝ) : Set Smooth := {f | ExistsThrough α f.val S}

theorem domain_isOpen (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) : IsOpen (domain α S) := by
  rw [isOpen_iff_mem_nhds]
  rintro f ⟨θ, u, h⟩
  obtain ⟨A, _, ha⟩ := stability hα hu (le_refl 4) h
  have hb : IsOpen {g : Smooth | sqDist 4 f.val g.val * A < 1} :=
    isOpen_lt ((continuous_sqDist 4 f).mul continuous_const) continuous_const
  have hi : sqDist 4 f.val f.val * A < 1 := by rw [← dist_sq_eq, dist_self]; norm_num
  exact mem_of_superset (hb.mem_nhds hi) (fun g hg => (ha g.val g.regular hg).1)

open UniformDecay

private theorem along_regular (h : Regular S θ) (s : Icc (0:ℝ) S) (m : ℕ) :
    Continuous (fun t : Icc (0:ℝ) S => sqDist m (θ s) (θ t)) := by
  obtain ⟨B, hB, hb⟩ := h.bound (2*m)
  obtain ⟨C, hc⟩ := h.envelope_bound 0
  have ha (t : ℝ) (ht : t ∈ Icc 0 S) (k : Mode) :
      hsWeight m k * ‖fourier (θ t) k‖ ≤ B k :=
    (mul_le_mul_of_nonneg_right (Rate.weight_le m k) (norm_nonneg _)).trans (hb k t ht)
  have hh (t : ℝ) (ht : t ∈ Icc 0 S) (k : Mode) : ‖fourier (θ t) k‖ ≤ C :=
    (Decay.norm_fourier_le _ _).trans (hc t ht)
  have H : ContinuousOn (fun t => sqDist m (θ s) (θ t)) (Icc 0 S) := by
    refine continuousOn_tsum (f := fun k t =>
      hsWeight m k * ‖fourier (θ t) k - fourier (θ s) k‖ ^ 2)
      (fun k => continuousOn_const.mul
        (((h.coeff_smooth k).continuousOn.sub continuousOn_const).norm.pow 2))
      ((hB.add hB).mul_right (C+C)) ?_
    intro k t ht
    have h₁ := norm_sub_le (fourier (θ t) k) (fourier (θ s) k)
    have h₂ := (add_le_add (ha t ht k) (ha s s.property k))
    rw [← mul_add] at h₂
    have h₃ := (mul_le_mul_of_nonneg_left h₁ (Triad.weight_nonneg m k)).trans h₂
    have hB₀ := (mul_nonneg (Triad.weight_nonneg m k) (norm_nonneg _)).trans h₃
    rw [Real.norm_of_nonneg (mul_nonneg (Triad.weight_nonneg m k) (sq_nonneg _)), pow_two,
      ← mul_assoc]
    exact mul_le_mul h₃ (h₁.trans (add_le_add (hh t ht k) (hh s s.property k)))
      (norm_nonneg _) hB₀
  exact H.domRestrict

/-- A choice of scalar path on the survival domain. The theorem
`trajectory_eq` shows that the choice agrees with every smooth solution. -/
def scalar (f : domain α S) : Path := Classical.choose f.property

def velocity (f : domain α S) : Velocity := Classical.choose (Classical.choose_spec f.property)

theorem solves (f : domain α S) : Solves α f.val.val S (scalar f) (velocity f) :=
  Classical.choose_spec (Classical.choose_spec f.property)

def trajectory (f : domain α S) (t : Icc (0:ℝ) S) : Smooth :=
  ⟨scalar f t, Lifetime.slice (solves f) t.property⟩

theorem trajectory_eq (hα : 1 < α) (hu : α ≤ 2) (f : domain α S)
    (h : Solves α f.val.val S θ u) (t : Icc (0:ℝ) S) :
    (trajectory f t).val = θ t ∧ velocity f t = u t :=
  Lifetime.agree (Stability.unique_closed hα hu) (solves f) h t.property t.property

private theorem dist_lt {f g : Smooth} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (h : sqDist m f.val g.val < r ^ 2) : dist (observe g m) (observe f m) < r := by
  rw [← dist_sq_eq] at h
  exact (sq_lt_sq₀ _root_.dist_nonneg hr.le).mp h

private theorem observe_time (f : domain α S) (m : ℕ) :
    Continuous (fun t : Icc (0:ℝ) S => observe (trajectory f t) m) := by
  have h := solves f
  have hr : Regular S (scalar f) := ⟨h.positive, h.smooth, h.periodic⟩
  refine continuous_iff_continuousAt.mpr fun t => Metric.continuousAt_iff'.mpr ?_
  intro ε hε
  have hi : sqDist m (scalar f t) (scalar f t) < ε ^ 2 := by
    change sqDist m (trajectory f t).val (trajectory f t).val < _
    rw [← dist_sq_eq, dist_self, zero_pow (by decide : 2 ≠ 0)]
    exact sq_pos_of_pos hε
  have H : ∀ᶠ r : Icc (0:ℝ) S in 𝓝 t, sqDist m (scalar f t) (scalar f r) < ε ^ 2 :=
    (along_regular hr t m).continuousAt.eventually (gt_mem_nhds hi)
  exact H.mono fun _ hr => dist_lt m hε hr

theorem continuous_trajectory (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) :
    Continuous (fun p : domain α S × Icc (0:ℝ) S => trajectory p.1 p.2) := by
  apply continuous_induced_rng.mpr
  refine continuous_pi_iff.mpr fun m => continuous_iff_continuousAt.mpr fun p =>
    Metric.continuousAt_iff'.mpr ?_
  intro ε hε
  have he : 0 < ε / 2 := half_pos hε
  let n := max 4 m
  obtain ⟨A, _, ha⟩ := relative hα hu (le_max_left 4 m) (solves p.1)
  have hi : sqDist n p.1.val.val p.1.val.val * A < min 1 ((ε/2)^2) := by
    rw [← dist_sq_eq, dist_self, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact lt_min one_pos (sq_pos_of_pos he)
  have hdata : Continuous (fun q : domain α S × Icc (0:ℝ) S =>
      sqDist n p.1.val.val q.1.val.val * A) :=
    ((continuous_sqDist n p.1.val).comp (continuous_subtypeVal.comp continuous_fst)).mul
      continuous_const
  have h₁ : ∀ᶠ q : domain α S × Icc (0:ℝ) S in 𝓝 p,
      sqDist n p.1.val.val q.1.val.val * A < min 1 ((ε/2)^2) :=
    hdata.continuousAt.eventually (gt_mem_nhds hi)
  have h₂ := Metric.continuousAt_iff'.mp
    (((observe_time p.1 m).comp continuous_snd).continuousAt (x := p)) (ε/2) he
  filter_upwards [h₁, h₂] with q hq hqt
  have hd := ha le_rfl (solves q.1) (hq.trans_le (min_le_left ..)) q.2 q.2.property
  have hj := dist_mono (le_max_right 4 m) (trajectory p.1 q.2).regular (trajectory q.1 q.2).regular
  have h₃ := dist_lt m he (hj.trans_lt (hd.trans_lt (hq.trans_le (min_le_right ..))))
  exact (dist_triangle _ (observe (trajectory p.1 q.2) m) _).trans_lt
    ((add_lt_add h₃ hqt).trans_eq (add_halves ε))

/-- The scalar solution as a continuous map to continuous paths, with the
compact-open topology in time and the full smooth topology in space. -/
def flow (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) :
    C(domain α S, C(Icc (0:ℝ) S, Smooth)) :=
  ContinuousMap.curry ⟨_, continuous_trajectory hα hu S⟩

theorem flow_eq (hα : 1 < α) (hu : α ≤ 2) (f : domain α S)
    (h : Solves α f.val.val S θ u) (t : Icc (0:ℝ) S) :
    (flow hα hu S f t).val = θ t :=
  (trajectory_eq hα hu f h t).1


/-- Extended-valued maximal lifetime is lower semicontinuous, including
at data that generate global smooth solutions. -/
theorem lowerSemicontinuous_lifetime (hα : 1 < α) (hu : α ≤ 2) :
    LowerSemicontinuous (fun f : Smooth => lifetime α f.val) := by
  intro f y hy
  have ht : y ≠ ⊤ := (lt_of_lt_of_le hy le_top).ne
  have he := ENNReal.ofReal_toReal ht
  obtain ⟨T, hT, hf⟩ := Lifetime.lt_lifetime_iff.mp (he.trans_lt hy)
  have hyT := he.symm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (Lifetime.closed_positive hf)).mpr hT)
  filter_upwards [(domain_isOpen hα hu T).mem_nhds (show f ∈ domain α T from hf)] with g hg
  exact hyT.trans_le (Lifetime.closed_le_lifetime hg)

/-- A multiplier estimate with one derivative of loss is continuous for
the full smooth topology. -/
theorem multiplier_sqDist (F : Smooth → Smooth) (σ : Mode → ℂ)
    (hs : ∀ k, ‖σ k‖ ≤ freq k)
    (hF : ∀ f k, fourier (F f).val k = σ k * fourier f.val k)
    (m : ℕ) (f g : Smooth) :
    sqDist m (F f).val (F g).val ≤ sqDist (m+1) f.val g.val := by
  refine (Rate.summable_hs m (sub_moments (F f).regular (F g).regular)).tsum_le_tsum ?_
    (Rate.summable_hs (m+1) (sub_moments f.regular g.regular))
  intro k
  simp only [Pi.sub_apply, hF, ← mul_sub, norm_mul, mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [show hsWeight (m+1) k = hsWeight m k * (1 + freq k ^ 2) by
    unfold hsWeight; rw [pow_succ]]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (hs k) 2).trans
    (le_add_of_nonneg_left zero_le_one)) (Triad.weight_nonneg _ _)

theorem continuous_multiplier (F : Smooth → Smooth) (σ : Mode → ℂ)
    (hs : ∀ k, ‖σ k‖ ≤ freq k)
    (hF : ∀ f k, fourier (F f).val k = σ k * fourier f.val k) : Continuous F := by
  apply continuous_induced_rng.mpr
  refine continuous_pi_iff.mpr fun m => continuous_iff_continuousAt.mpr fun f =>
    Metric.continuousAt_iff'.mpr ?_
  intro ε hε
  filter_upwards [Metric.continuousAt_iff'.mp
    ((continuous_observe (m+1)).continuousAt (x := f)) ε hε] with g hg
  have h := (sq_lt_sq₀ _root_.dist_nonneg hε.le).mpr hg
  rw [dist_sq_eq] at h
  exact dist_lt (f := F f) (g := F g) m hε ((multiplier_sqDist F σ hs hF m f g).trans_lt h)

/-- Two scalar components of the physical velocity determined by the datum. -/
def drift (hu : α ≤ 2) (f : Smooth) : Smooth × Smooth :=
  (⟨fun x => (Synthesis.velocity α f.val x).1,
    (Synthesis.velocity_smooth hu f.regular).fst, fun x k =>
      congrArg Prod.fst (Synthesis.velocity_periodic α f.val x k)⟩,
   ⟨fun x => (Synthesis.velocity α f.val x).2,
    (Synthesis.velocity_smooth hu f.regular).snd, fun x k =>
      congrArg Prod.snd (Synthesis.velocity_periodic α f.val x k)⟩)

theorem continuous_drift (hu : α ≤ 2) : Continuous (drift hu) := by
  refine Continuous.prodMk (continuous_multiplier (fun f => (drift hu f).1)
    (fun k => -(k.2 : ℂ) * Complex.I * symbol α k) ?_
    (fun f k => (Synthesis.velocity_law hu f.regular k).1))
    (continuous_multiplier (fun f => (drift hu f).2)
    (fun k => (k.1 : ℂ) * Complex.I * symbol α k) ?_
    (fun f k => (Synthesis.velocity_law hu f.regular k).2))
  · intro k
    simp only [norm_mul, norm_neg, Complex.norm_intCast, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, mul_one]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Synthesis.symbol_bound α hu k)).trans
      (abs_snd_le_freq k)
  · intro k
    simp only [norm_mul, Complex.norm_intCast, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, mul_one]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Synthesis.symbol_bound α hu k)).trans
      (abs_fst_le_freq k)

/-- Continuous dependence of the velocity in both smooth spatial components. -/
def velocityFlow (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) :
    C(domain α S, C(Icc (0:ℝ) S, Smooth × Smooth)) :=
  ContinuousMap.curry ⟨_, (continuous_drift hu).comp (continuous_trajectory hα hu S)⟩

theorem velocityFlow_eq (hα : 1 < α) (hu : α ≤ 2) (f : domain α S)
    (h : Solves α f.val.val S θ u) (t : Icc (0:ℝ) S) (x : Point) :
    ((velocityFlow hα hu S f t).1.val x, (velocityFlow hα hu S f t).2.val x) = u t x := by
  change Synthesis.velocity α (trajectory f t).val x = _
  rw [(trajectory_eq hα hu f h t).1]
  have hs := Lifetime.slice h t.property
  have hc : Continuous (u t) := (h.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t.val)).prodMk contDiff_id) (fun _ => ⟨t.property, trivial⟩)).continuous
  exact congrFun (FourierUnique.velocity_unique (Synthesis.velocity_smooth hu hs).continuous
    hc (Synthesis.velocity_periodic _ _) (h.velocityPeriodic t t.property)
    (Synthesis.velocity_law hu hs) (h.law t t.property)) x

end GsqgSingular.SmoothStability
