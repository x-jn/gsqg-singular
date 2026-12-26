/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SmoothDomain
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# The spatial smooth topology on the periodic cell

We identify the topology used in the survival and flow theorems with
uniform convergence of every iterated coordinate derivative on the cell.
The two directions use Fourier inversion and Parseval, respectively.
The transport equation then supplies continuous dependence of every mixed
time and spatial derivative on a common closed interval.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real lp
namespace GsqgSingular.SmoothStability
open Galerkin

theorem observe_embedding : Topology.IsEmbedding observe := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨f, hf⟩ ⟨g, hg⟩ he
  have hfg := FourierUnique.fourier_injective hf.1.continuous hg.1.continuous hf.2 hg.2
  have heq : f = g := by
    apply hfg
    intro k
    have hh := congrArg (fun a : ℓ²(Mode, ℂ) => a k) (congrFun he 0)
    change Real.sqrt (hsWeight 0 k) • fourier f k =
      Real.sqrt (hsWeight 0 k) • fourier g k at hh
    simpa [hsWeight] using hh
  cases heq
  rfl

instance : T2Space Smooth := observe_embedding.t2Space

instance : CompactSpace cell := isCompact_iff_compactSpace.mp (show IsCompact cell from isCompact_Icc)

/-- The zero mode has to be added to the order-two Wiener seminorm. -/
private theorem sum_le (a : Coeff) (ha : Synthesis.Moments a) :
    (∑' k, ‖a k‖) ≤ (1 + Wiener.embedding) * Real.sqrt (hsEnergy 4 a) := by
  have h₂ : (1:ℝ) < 2 := by norm_num
  have hb := (hasSum_ite_eq (0 : Mode) ‖a 0‖).add
    (Rate.summable_control h₂ le_rfl ha).hasSum
  have hn := hasSum_le (f := fun k => ‖a k‖) (fun k => by
    by_cases hk : k = 0
    · simp [hk]
    · simp only [ite_eq_right hk, zero_add]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_rpow (one_le_freq hk) (by norm_num))) ha.summable.hasSum hb
  have hz : ‖a 0‖ ^ 2 ≤ hsEnergy 4 a := by
    have hw := (Rate.summable_hs 4 ha).le_tsum 0
      (fun k _ => mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _))
    simpa only [hsEnergy, hsWeight, freq_zero, zero_pow (by decide : 2 ≠ 0), add_zero, one_pow, one_mul]
      using hw
  rw [add_mul, one_mul]
  exact hn.trans (add_le_add (Real.le_sqrt_of_sq_le hz)
    (Wiener.le_h4 h₂ le_rfl (Rate.summable_hs 4 ha)))

/-- Pointwise control on the entire periodic lift. -/
theorem pointwise_dist (f g : Smooth) (x : Point) :
    dist (g.val x) (f.val x) ≤ (1 + Wiener.embedding) * dist (observe g 4) (observe f 4) := by
  let d : Field := fun y => g.val y - f.val y
  have hd : SmoothPeriodic d := ⟨g.regular.1.sub f.regular.1,
    fun y k => congrArg₂ (· - ·) (g.regular.2 y k) (f.regular.2 y k)⟩
  have he : fourier d = fourier g.val - fourier f.val :=
    funext (Parseval.fourier_sub g.regular.1.continuous f.regular.1.continuous)
  have ha := Synthesis.moments hd
  have hs : Summable (fun k => ‖fourier d k * Synthesis.basis k x‖) := by
    simpa only [norm_mul, Synthesis.basis_norm, mul_one] using ha.summable
  have hm : ‖Synthesis.series (fourier d) x‖ ≤ ∑' k, ‖fourier d k‖ := by
    simpa only [Synthesis.series, norm_mul, Synthesis.basis_norm, mul_one] using
      norm_tsum_le_tsum_norm hs
  have hq := sum_le _ ha
  have heq : hsEnergy 4 (fourier d) = dist (observe g 4) (observe f 4) ^ 2 := by
    rw [he, dist_sq_eq]
    rfl
  rw [heq, Real.sqrt_sq _root_.dist_nonneg] at hq
  rw [Real.dist_eq]
  change |d x| ≤ _
  rw [← Synthesis.inversion hd]
  exact (Complex.abs_re_le_norm _).trans (hm.trans hq)

def onCell (f : Smooth) : C(cell, ℝ) :=
  ⟨fun x => f.val x, f.regular.1.continuous.comp continuous_subtypeVal⟩

theorem continuous_onCell : Continuous onCell := by
  refine continuous_iff_continuousAt.mpr fun f => Metric.continuousAt_iff'.mpr ?_
  intro ε hε
  have hp := add_pos one_pos Wiener.embedding_pos
  filter_upwards [Metric.continuousAt_iff'.mp ((continuous_observe 4).continuousAt (x := f))
    (ε / (1 + Wiener.embedding)) (div_pos hε hp)] with g hg
  exact lt_of_le_of_lt ((ContinuousMap.dist_le (mul_nonneg hp.le _root_.dist_nonneg)).mpr
    (fun x => pointwise_dist f g x)) ((lt_div_iff₀' hp).mp hg)

/-- Two coordinate derivatives on the periodic lift. -/
def dx (f : Smooth) : Smooth :=
  ⟨fun x => fderiv ℝ f.val x (1,0), Decay.smooth_periodic_deriv f.regular _⟩

def dy (f : Smooth) : Smooth :=
  ⟨fun x => fderiv ℝ f.val x (0,1), Decay.smooth_periodic_deriv f.regular _⟩

theorem dx_symbol (f : Smooth) (k : Mode) :
    fourier (dx f).val k = Complex.I * k.1 * fourier f.val k :=
  FourierDeriv.fourier_fst (f.regular.1.of_le (by simp)) f.regular.2 k

theorem dy_symbol (f : Smooth) (k : Mode) :
    fourier (dy f).val k = Complex.I * k.2 * fourier f.val k :=
  FourierDeriv.fourier_snd (f.regular.1.of_le (by simp)) f.regular.2 k

theorem continuous_dx : Continuous dx := by
  refine continuous_multiplier dx (fun k => Complex.I * k.1) ?_ dx_symbol
  intro k
  simpa only [norm_mul, Complex.norm_I, Complex.norm_intCast, one_mul] using abs_fst_le_freq k

theorem continuous_dy : Continuous dy := by
  refine continuous_multiplier dy (fun k => Complex.I * k.2) ?_ dy_symbol
  intro k
  simpa only [norm_mul, Complex.norm_I, Complex.norm_intCast, one_mul] using abs_snd_le_freq k

/-- Spatial derivative in a word of coordinate directions. False means x,
true means y. The empty word gives the function itself. -/
def jet : List Bool → Smooth → C(cell, ℝ)
  | [], f => onCell f
  | false :: w, f => jet w (dx f)
  | true :: w, f => jet w (dy f)

theorem continuous_jet (w : List Bool) : Continuous (jet w) := by
  induction w with
  | nil => exact continuous_onCell
  | cons b w ih =>
    cases b
    · exact ih.comp continuous_dx
    · exact ih.comp continuous_dy

theorem zero_dist_le (f g : Smooth) :
    sqDist 0 f.val g.val ≤ dist (onCell g) (onCell f) ^ 2 := by
  let d : Field := fun x => g.val x - f.val x
  have hd : Continuous d := g.regular.1.continuous.sub f.regular.1.continuous
  have he : fourier d = fourier g.val - fourier f.val :=
    funext (Parseval.fourier_sub g.regular.1.continuous f.regular.1.continuous)
  have hs : sqDist 0 f.val g.val = ((2 * π)^2)⁻¹ * ∫ x in cell, d x ^ 2 := by
    rw [← (Parseval.parseval hd).tsum_eq, he]
    simp only [sqDist, hsEnergy, hsWeight, pow_zero, one_mul]
  let r := dist (onCell g) (onCell f)
  have hI : (∫ x in cell, d x ^ 2) ≤ ∫ _ in cell, r ^ 2 := by
    apply setIntegral_mono_on ((hd.pow 2).continuousOn.integrableOn_compact
      (show IsCompact cell from isCompact_Icc))
      (continuousOn_const.integrableOn_compact (show IsCompact cell from isCompact_Icc))
      (show MeasurableSet cell from measurableSet_Icc)
    intro x hx
    have h : dist (g.val x) (f.val x) ≤ r :=
      ContinuousMap.dist_apply_le_dist (f := onCell g) (g := onCell f) ⟨x, hx⟩
    rw [Real.dist_eq] at h
    exact sq_le_sq.mpr (h.trans (le_abs_self _))
  have hv : volume.real cell = (2 * π) ^ 2 := by
    rw [measureReal_def, cell, Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (sub_nonneg.mpr (neg_le_self Real.pi_pos.le))]
    ring
  rw [hs]
  refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_
  rw [setIntegral_const, hv, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

theorem succ_dist (m : ℕ) (f g : Smooth) :
    sqDist (m+1) f.val g.val =
      sqDist m f.val g.val + sqDist m (dx f).val (dx g).val + sqDist m (dy f).val (dy g).val := by
  have hs (n : ℕ) (u v : Smooth) :
      HasSum (fun k => hsWeight n k * ‖fourier v.val k - fourier u.val k‖ ^ 2)
        (sqDist n u.val v.val) :=
    (Rate.summable_hs n (sub_moments u.regular v.regular)).hasSum
  refine (hs (m+1) f g).unique
    ((((hs m f g).add (hs m (dx f) (dx g))).add (hs m (dy f) (dy g))).congr_fun ?_)
  intro k
  simp only [dx_symbol, dy_symbol, ← mul_sub, norm_mul, Complex.norm_I,
    Complex.norm_intCast, one_mul, mul_pow, sq_abs]
  rw [show hsWeight (m+1) k = hsWeight m k * (1 + freq k ^ 2) by
    unfold hsWeight; rw [pow_succ], freq_sq]
  ring

variable {ι : Type*} {l : Filter ι} {F : ι → Smooth} {f : Smooth}

private theorem eventually_small (h : ∀ w, Tendsto (fun i => jet w (F i)) l (𝓝 (jet w f)))
    (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, sqDist m f.val (F i).val < ε := by
  induction m generalizing F f ε with
  | zero =>
    filter_upwards [Metric.tendsto_nhds.mp (h []) (Real.sqrt ε) (Real.sqrt_pos.mpr hε)] with i hi
    have hs := (sq_lt_sq₀ _root_.dist_nonneg (Real.sqrt_nonneg _)).mpr hi
    rw [Real.sq_sqrt hε.le] at hs
    exact (zero_dist_le f (F i)).trans_lt hs
  | succ m ih =>
    have hp : 0 < ε / 3 := by positivity
    have hx := ih (F := fun i => dx (F i)) (f := dx f) (fun w => h (false :: w)) _ hp
    have hy := ih (F := fun i => dy (F i)) (f := dy f) (fun w => h (true :: w)) _ hp
    filter_upwards [ih h _ hp, hx, hy] with i h₀ h₁ h₂
    rw [succ_dist]
    linarith only [h₀, h₁, h₂]

/-- The Sobolev topology is exactly uniform convergence of all coordinate
derivatives on the closed periodic cell, for arbitrary filters. -/
theorem tendsto_iff_jet :
    Tendsto F l (𝓝 f) ↔ ∀ w, Tendsto (fun i => jet w (F i)) l (𝓝 (jet w f)) := by
  constructor
  · exact fun h w => (continuous_jet w).continuousAt.tendsto.comp h
  intro h
  refine observe_embedding.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr ?_)
  intro m
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [eventually_small h m _ (sq_pos_of_pos hε)] with i hi
  rw [← dist_sq_eq] at hi
  exact (sq_lt_sq₀ _root_.dist_nonneg hε.le).mp hi


theorem continuous_iff_jet [TopologicalSpace ι] :
    Continuous F ↔ ∀ w, Continuous (fun i => jet w (F i)) := by
  constructor
  · exact fun h w => (continuous_jet w).comp h
  intro h
  exact continuous_iff_continuousAt.mpr fun i =>
    tendsto_iff_jet.mpr fun w => (h w).continuousAt (x := i)

/-- Spatial derivatives of every order converge uniformly on the full
closed time interval and cell when the smooth initial data converge. -/
def jetFlow {α : ℝ} (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) (w : List Bool) :
    C(domain α S, C(Icc (0:ℝ) S, C(cell, ℝ))) :=
  ContinuousMap.curry ⟨_, (continuous_jet w).comp (continuous_trajectory hα hu S)⟩

/-! ## Algebra of smooth periodic functions -/

namespace Spatial

theorem ext {f g : Smooth} (h : f.val = g.val) : f = g := by
  cases f
  cases g
  congr

def dir (b : Bool) : Point := if b then (0,1) else (1,0)

def diff (b : Bool) (f : Smooth) : Smooth :=
  ⟨fun x => fderiv ℝ f.val x (dir b), Decay.smooth_periodic_deriv f.regular _⟩

theorem jet_cons (b : Bool) (w : List Bool) (f : Smooth) :
    jet (b :: w) f = jet w (diff b f) := by cases b <;> rfl

theorem continuous_diff (b : Bool) : Continuous (diff b) := by
  cases b
  · exact continuous_dx
  · exact continuous_dy

def sum (f g : Smooth) : Smooth :=
  ⟨fun x => f.val x + g.val x, f.regular.1.add g.regular.1, fun x k =>
    congrArg₂ (· + ·) (f.regular.2 x k) (g.regular.2 x k)⟩

def neg (f : Smooth) : Smooth :=
  ⟨fun x => -f.val x, f.regular.1.neg, fun x k => congrArg Neg.neg (f.regular.2 x k)⟩

def product (f g : Smooth) : Smooth :=
  ⟨fun x => f.val x * g.val x, f.regular.1.mul g.regular.1, fun x k =>
    congrArg₂ (· * ·) (f.regular.2 x k) (g.regular.2 x k)⟩

theorem diff_sum (b : Bool) (f g : Smooth) :
    diff b (sum f g) = sum (diff b f) (diff b g) := by
  refine ext (funext fun x => ?_)
  dsimp only [diff, sum]
  rw [fderiv_fun_add (f.regular.1.differentiable (by simp) x)
    (g.regular.1.differentiable (by simp) x)]
  rfl

theorem diff_neg (b : Bool) (f : Smooth) : diff b (neg f) = neg (diff b f) := by
  refine ext (funext fun x => ?_)
  dsimp only [diff, neg]
  rw [fderiv_fun_neg]
  rfl

theorem diff_product (b : Bool) (f g : Smooth) :
    diff b (product f g) = sum (product f (diff b g)) (product g (diff b f)) := by
  refine ext (funext fun x => ?_)
  dsimp only [diff, product, sum]
  rw [fderiv_fun_mul (f.regular.1.differentiable (by simp) x)
    (g.regular.1.differentiable (by simp) x)]
  rfl

theorem jet_sum (w : List Bool) (f g : Smooth) :
    jet w (sum f g) = jet w f + jet w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons b w ih => rw [jet_cons, diff_sum, ih, jet_cons, jet_cons]

theorem jet_neg (w : List Bool) (f : Smooth) :
    jet w (neg f) = -jet w f := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih => rw [jet_cons, diff_neg, ih, jet_cons]

variable {Y : Type*} [TopologicalSpace Y] {U V : Y → Smooth}

theorem continuous_sum (h : Continuous U) (k : Continuous V) :
    Continuous (fun x => sum (U x) (V x)) := by
  apply continuous_iff_jet.mpr
  intro w
  simp only [jet_sum]
  exact ((continuous_jet w).comp h).add ((continuous_jet w).comp k)

theorem continuous_neg (h : Continuous U) : Continuous (fun x => neg (U x)) := by
  apply continuous_iff_jet.mpr
  intro w
  simp only [jet_neg]
  exact ((continuous_jet w).comp h).neg

theorem continuous_product (h : Continuous U) (k : Continuous V) :
    Continuous (fun x => product (U x) (V x)) := by
  apply continuous_iff_jet.mpr
  intro w
  induction w generalizing U V with
  | nil => exact ((continuous_onCell.comp h).mul (continuous_onCell.comp k))
  | cons b w ih =>
    simp only [jet_cons, diff_product, jet_sum]
    exact (ih h ((continuous_diff b).comp k)).add (ih k ((continuous_diff b).comp h))

end Spatial

/-! ## Continuous dependence of time derivatives, up to the closed endpoints -/

open UniformDecay

namespace Mixed

variable {X : Type*} [TopologicalSpace X] {F G : X → Path} {S : ℝ} {n : ℕ}

/-- Continuity in parameter and time of all spatial derivatives of a
family of smooth paths. -/
def Slices (S : ℝ) (F : X → Path) : Prop :=
  (∀ x, Regular S (F x)) ∧ ∃ g : X × Icc (0:ℝ) S → Smooth, Continuous g ∧
    ∀ p, (g p).val = F p.1 p.2

theorem Slices.congr (h : Slices S F) (he : ∀ x, EqOn (F x) (G x) (Icc 0 S)) :
    Slices S G := by
  obtain ⟨hr, g, hc, hg⟩ := h
  refine ⟨fun x => ⟨(hr x).positive, ?_, ?_⟩, g, hc, fun p =>
    (hg p).trans (he p.1 p.2.property)⟩
  · exact (hr x).smooth.congr fun p hp => congrFun (he x hp.1).symm p.2
  · intro t ht
    rw [← he x ht]
    exact (hr x).periodic t ht

theorem Slices.add (h : Slices S F) (j : Slices S G) :
    Slices S (fun x t y => F x t y + G x t y) := by
  obtain ⟨hr, f, hc, hf⟩ := h
  obtain ⟨jr, g, jc, jg⟩ := j
  refine ⟨fun x => ⟨(hr x).positive, (hr x).smooth.add (jr x).smooth, ?_⟩,
    _, Spatial.continuous_sum hc jc, fun p => ?_⟩
  · exact fun t ht y k => congrArg₂ (· + ·) ((hr x).periodic t ht y k)
      ((jr x).periodic t ht y k)
  · simp only [Spatial.sum, hf p, jg p]

theorem Slices.neg (h : Slices S F) : Slices S (fun x t y => -F x t y) := by
  obtain ⟨hr, f, hc, hf⟩ := h
  refine ⟨fun x => ⟨(hr x).positive, (hr x).smooth.neg, ?_⟩,
    _, Spatial.continuous_neg hc, fun p => ?_⟩
  · exact fun t ht y k => congrArg Neg.neg ((hr x).periodic t ht y k)
  · simp only [Spatial.neg, hf p]

theorem Slices.mul (h : Slices S F) (j : Slices S G) :
    Slices S (fun x t y => F x t y * G x t y) := by
  obtain ⟨hr, f, hc, hf⟩ := h
  obtain ⟨jr, g, jc, jg⟩ := j
  refine ⟨fun x => ⟨(hr x).positive, (hr x).smooth.mul (jr x).smooth, ?_⟩,
    _, Spatial.continuous_product hc jc, fun p => ?_⟩
  · exact fun t ht y k => congrArg₂ (· * ·) ((hr x).periodic t ht y k)
      ((jr x).periodic t ht y k)
  · simp only [Spatial.product, hf p, jg p]

/-- Up to time derivative n, with no loss of spatial regularity. -/
def Family (S : ℝ) (n : ℕ) (F : X → Path) : Prop :=
  ∀ i ≤ n, Slices S (fun x => (time S)^[i] (F x))

theorem Family.base (h : Family S n F) : Slices S F := h 0 (Nat.zero_le _)

theorem Family.zero (h : Slices S F) : Family S 0 F := by
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact h

theorem Family.lower (h : Family S (n+1) F) : Family S n F :=
  fun i hi => h i (Nat.le_succ_of_le hi)

theorem Family.differentiated (h : Family S (n+1) F) : Family S n (fun x => time S (F x)) := by
  intro i hi
  simp only [← Function.iterate_succ_apply]
  exact h (i+1) (Nat.succ_le_succ hi)

theorem Family.succ (h : Slices S F) (hd : Family S n (fun x => time S (F x))) :
    Family S (n+1) F := by
  rintro (_|i) hi
  · exact h
  · simp only [Function.iterate_succ_apply]
    exact hd i (Nat.le_of_succ_le_succ hi)

theorem Family.congr (h : Family S n F) (he : ∀ x, EqOn (F x) (G x) (Icc 0 S)) :
    Family S n G := by
  intro i hi
  refine (h i hi).congr fun x => ?_
  clear hi
  induction i with
  | zero => exact he x
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro t ht
    exact funext fun y => derivWithin_congr (fun _ hr => congrFun (ih hr) y)
      (congrFun (ih ht) y)

theorem Family.add (h : Family S n F) (j : Family S n G) :
    Family S n (fun x t y => F x t y + G x t y) := by
  induction n generalizing F G with
  | zero => exact Family.zero (h.base.add j.base)
  | succ n ih =>
    refine Family.succ (h.base.add j.base) ((ih h.differentiated j.differentiated).congr ?_)
    intro x t ht
    exact funext fun y => ((((h.base.1 x).time_deriv ht y).add
      ((j.base.1 x).time_deriv ht y)).derivWithin
      (uniqueDiffOn_Icc (h.base.1 x).positive t ht)).symm

theorem Family.neg (h : Family S n F) : Family S n (fun x t y => -F x t y) := by
  induction n generalizing F with
  | zero => exact Family.zero h.base.neg
  | succ n ih =>
    refine Family.succ h.base.neg ((ih h.differentiated).congr ?_)
    intro x t ht
    exact funext fun y => (((h.base.1 x).time_deriv ht y).neg.derivWithin
      (uniqueDiffOn_Icc (h.base.1 x).positive t ht)).symm

theorem Family.mul (h : Family S n F) (j : Family S n G) :
    Family S n (fun x t y => F x t y * G x t y) := by
  induction n generalizing F G with
  | zero => exact Family.zero (h.base.mul j.base)
  | succ n ih =>
    refine Family.succ (h.base.mul j.base) (((ih h.differentiated j.lower).add
      (ih h.lower j.differentiated)).congr ?_)
    intro x t ht
    exact funext fun y => ((((h.base.1 x).time_deriv ht y).mul
      ((j.base.1 x).time_deriv ht y)).derivWithin
      (uniqueDiffOn_Icc (h.base.1 x).positive t ht)).symm

private theorem multiplier_iterated {θ ψ : Path} (h : Regular S θ) (j : Regular S ψ)
    (σ : Mode → ℂ)
    (hs : ∀ t ∈ Icc 0 S, ∀ k, fourier (ψ t) k = σ k * fourier (θ t) k)
    (r : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) (k : Mode) :
    fourier (((time S)^[r] ψ) t) k = σ k * fourier (((time S)^[r] θ) t) k := by
  induction r generalizing t with
  | zero => exact hs t ht k
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hd := (((h.iterate_time r).coeff_deriv k ht).const_mul (σ k)).congr_of_mem
      (fun u hu => ih u hu) ht
    have he := uniqueDiffOn_Icc h.positive t ht
    exact (((j.iterate_time r).coeff_deriv k ht).derivWithin he).symm.trans (hd.derivWithin he)

/-- Time differentiation commutes with the Fourier multiplier on the whole
closed interval. This applies both to spatial derivatives and to velocity. -/
theorem Family.multiplier (h : Family S n F) (hr : ∀ x, Regular S (G x))
    (L : Smooth → Smooth) (hL : Continuous L) (σ : Mode → ℂ)
    (hlaw : ∀ f k, fourier (L f).val k = σ k * fourier f.val k)
    (hs : ∀ x t, t ∈ Icc 0 S → ∀ k, fourier (G x t) k = σ k * fourier (F x t) k) :
    Family S n G := by
  intro i hi
  obtain ⟨_, f, hc, hf⟩ := h i hi
  refine ⟨fun x => (hr x).iterate_time i, L ∘ f, hL.comp hc, fun p => ?_⟩
  have hg := ((hr p.1).iterate_time i).slice p.2.property
  have hu := (L (f p)).regular
  apply FourierUnique.fourier_injective hu.1.continuous hg.1.continuous hu.2 hg.2
  intro k
  rw [hlaw, hf p]
  exact (multiplier_iterated (h.base.1 p.1) (hr p.1) σ (hs p.1) i p.2 p.2.property k).symm

theorem Family.spatial_x (h : Family S n F) :
    Family S n (fun x => spatial (1,0) (F x)) :=
  h.multiplier (fun x => (h.base.1 x).spatial_reg (1,0)) dx continuous_dx
    (fun k => Complex.I * k.1) dx_symbol fun x _ ht =>
      dx_symbol ⟨_, (h.base.1 x).slice ht⟩

theorem Family.spatial_y (h : Family S n F) :
    Family S n (fun x => spatial (0,1) (F x)) :=
  h.multiplier (fun x => (h.base.1 x).spatial_reg (0,1)) dy continuous_dy
    (fun k => Complex.I * k.2) dy_symbol fun x _ ht =>
      dy_symbol ⟨_, (h.base.1 x).slice ht⟩

variable {α : ℝ}

def horizontal (f : domain α S) : Path := fun t y => (velocity f t y).1
def vertical (f : domain α S) : Path := fun t y => (velocity f t y).2

theorem Family.horizontal (hu : α ≤ 2)
    (h : Family S n (scalar (α := α) (S := S))) :
    Family S n (horizontal (α := α) (S := S)) := by
  refine h.multiplier ?_ (fun f => (drift hu f).1) (continuous_drift hu).fst
    (fun k => -(k.2 : ℂ) * Complex.I * symbol α k)
    (fun f k => (Synthesis.velocity_law hu f.regular k).1)
    (fun f t ht k => ((solves f).law t ht k).1)
  intro f
  exact ⟨(solves f).positive, (solves f).velocitySmooth.fst, fun t ht x k =>
    congrArg Prod.fst ((solves f).velocityPeriodic t ht x k)⟩

theorem Family.vertical (hu : α ≤ 2)
    (h : Family S n (scalar (α := α) (S := S))) :
    Family S n (vertical (α := α) (S := S)) := by
  refine h.multiplier ?_ (fun f => (drift hu f).2) (continuous_drift hu).snd
    (fun k => (k.1 : ℂ) * Complex.I * symbol α k)
    (fun f k => (Synthesis.velocity_law hu f.regular k).2)
    (fun f t ht k => ((solves f).law t ht k).2)
  intro f
  exact ⟨(solves f).positive, (solves f).velocitySmooth.snd, fun t ht x k =>
    congrArg Prod.snd ((solves f).velocityPeriodic t ht x k)⟩

theorem scalar_family (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) (n : ℕ) :
    Family S n (scalar (α := α) (S := S)) := by
  have hbase : Slices S (scalar (α := α) (S := S)) :=
    ⟨fun f => ⟨(solves f).positive, (solves f).smooth, (solves f).periodic⟩,
      _, continuous_trajectory hα hu S, fun _ => rfl⟩
  induction n with
  | zero => exact Family.zero hbase
  | succ n ih =>
    refine Family.succ hbase ((((ih.horizontal hu).mul ih.spatial_x).add
      ((ih.vertical hu).mul ih.spatial_y)).neg.congr ?_)
    intro f t ht
    funext y
    have he := ((solves f).transport t ht y).derivWithin
      (uniqueDiffOn_Icc (solves f).positive t ht)
    rw [EnergyUnique.gradient_components] at he
    exact he.symm


def state (h : Family S n F) (p : X × Icc (0:ℝ) S) : Smooth :=
  ⟨((time S)^[n] (F p.1)) p.2, ((h n le_rfl).1 p.1).slice p.2.property⟩

theorem continuous_state (h : Family S n F) : Continuous (state h) := by
  obtain ⟨g, hc, hg⟩ := (h n le_rfl).2
  have heq : g = state h := funext fun p => Spatial.ext (hg p)
  exact heq ▸ hc

theorem time_eq (S : ℝ) (θ : Path) (n : ℕ) (t : ℝ) (x : Point) :
    ((time S)^[n] θ) t x =
      iteratedDerivWithin n (fun s => θ s x) (Icc 0 S) t := by
  induction n generalizing θ with
  | zero => rw [iteratedDerivWithin_zero]; rfl
  | succ n ih =>
    rw [iteratedDerivWithin_succ', Function.iterate_succ_apply]
    exact ih (time S θ)

end Mixed

variable {α S : ℝ} {θ : Path} {u : Velocity}

/-- Continuous dependence of the nth one-sided time derivative on the
closed cylinder, with the full smooth spatial topology. -/
def timeFlow (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) (n : ℕ) :
    C(domain α S, C(Icc (0:ℝ) S, Smooth)) :=
  ContinuousMap.curry ⟨_, Mixed.continuous_state (Mixed.scalar_family hα hu S n)⟩

theorem timeFlow_eq (hα : 1 < α) (hu : α ≤ 2) (f : domain α S)
    (h : Solves α f.val.val S θ u) (n : ℕ) (t : Icc (0:ℝ) S) (x : Point) :
    (timeFlow hα hu S n f t).val x =
      iteratedDerivWithin n (fun s => θ s x) (Icc 0 S) t := by
  refine (Mixed.time_eq S (scalar f) n t x).trans (iteratedDerivWithin_congr ?_ t.property)
  exact fun s hs => congrFun (trajectory_eq hα hu f h ⟨s, hs⟩).1 x

/-- Closed-cylinder uniform convergence of each mixed derivative. -/
def mixedFlow (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) (n : ℕ) (w : List Bool) :
    C(domain α S, C(Icc (0:ℝ) S, C(cell, ℝ))) :=
  ContinuousMap.curry ⟨_, (continuous_jet w).comp
    (Mixed.continuous_state (Mixed.scalar_family hα hu S n))⟩

theorem mixedFlow_apply (hα : 1 < α) (hu : α ≤ 2) (f : domain α S)
    (n : ℕ) (w : List Bool) (t : Icc (0:ℝ) S) :
    mixedFlow hα hu S n w f t = jet w (timeFlow hα hu S n f t) := rfl

/-- The same control holds for both velocity components. -/
def velocityTimeFlow (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) (n : ℕ) :
    C(domain α S, C(Icc (0:ℝ) S, Smooth × Smooth)) :=
  ContinuousMap.curry ⟨_, (Mixed.continuous_state
    ((Mixed.scalar_family hα hu S n).horizontal hu)).prodMk
    (Mixed.continuous_state ((Mixed.scalar_family hα hu S n).vertical hu))⟩

theorem velocityTimeFlow_eq (hα : 1 < α) (hu : α ≤ 2) (f : domain α S)
    (h : Solves α f.val.val S θ u) (n : ℕ) (t : Icc (0:ℝ) S) (x : Point) :
    ((velocityTimeFlow hα hu S n f t).1.val x, (velocityTimeFlow hα hu S n f t).2.val x) =
      (iteratedDerivWithin n (fun s => (u s x).1) (Icc 0 S) t,
       iteratedDerivWithin n (fun s => (u s x).2) (Icc 0 S) t) := by
  apply Prod.ext
  · refine (Mixed.time_eq S (Mixed.horizontal f) n t x).trans
      (iteratedDerivWithin_congr ?_ t.property)
    exact fun s hs => congrArg Prod.fst (congrFun (trajectory_eq hα hu f h ⟨s, hs⟩).2 x)
  · refine (Mixed.time_eq S (Mixed.vertical f) n t x).trans
      (iteratedDerivWithin_congr ?_ t.property)
    exact fun s hs => congrArg Prod.snd (congrFun (trajectory_eq hα hu f h ⟨s, hs⟩).2 x)

end GsqgSingular.SmoothStability
