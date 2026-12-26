/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SmoothCompact

@[expose] public section

/-!
# Passage from genuine solutions with varying initial data

The first lemma needs only H⁴ convergence of the data to a smooth limit.
A common bound on a closed interval forces existence for the limit datum
through that same interval. Applying this fact to all shorter intervals
and using divergence of the terminal values identifies the exact lifetime.

All approximants solve the actual unforced PDE. No truncation of the
equation appears among the hypotheses.
-/

noncomputable section
open Set Filter
open scoped ENNReal Topology ComplexConjugate
namespace GsqgSingular.SmoothLimit
open SmoothStability Galerkin

variable {α S T : ℝ} {θ : ℕ → Path} {u : ℕ → Velocity}

theorem sqDist_comm (m : ℕ) (f g : Field) : sqDist m f g = sqDist m g f := by
  refine tsum_congr fun k => ?_
  simp only [Pi.sub_apply, norm_sub_rev (fourier g k) (fourier f k)]

/-- H⁴ convergence of smooth data and uniform control of the corresponding
solutions imply survival of the limit through the same closed time. -/
theorem prefix_exists_h4 (hα : 1 < α) (hu : α ≤ 2) {f : Field} {g : ℕ → Field}
    (hf : SmoothPeriodic f)
    (hc : Tendsto (fun n => sqDist 4 f (g n)) atTop (𝓝 0))
    (hj : ∀ n, Solves α (g n) S (θ n) (u n))
    (hb : ∃ B : ℝ, ∀ n, ∀ t ∈ Icc 0 S, hsEnergy 4 (fourier (θ n t)) ≤ B) :
    ExistsThrough α f S := by
  by_contra hn
  obtain ⟨B, hB⟩ := hb
  obtain ⟨ψ, v, hm, hd⟩ := localTheory hα hu f hf
  have hS := (hj 0).positive
  have hlo := Lifetime.lifetime_le_of_not_closed hS hn
  have hfin := (hlo.trans_lt ENNReal.ofReal_lt_top).ne
  let R := (lifetime α f).toReal
  have hR : 0 < R := ENNReal.toReal_pos hm.positive.ne' hfin
  have heq : ENNReal.ofReal R = lifetime α f := ENNReal.ofReal_toReal hfin
  have hrs : R ≤ S := (ENNReal.ofReal_le_ofReal_iff hS.le).mp (heq.trans_le hlo)
  have hsol (b : ℝ) (hb : 0 < b) (hbr : b < R) : Solves α f b ψ v :=
    hm.solves b hb (((ENNReal.ofReal_lt_ofReal_iff hR).mpr hbr).trans_eq heq)
  obtain ⟨t, ht, hbig⟩ := Wiener.arbitrarily_large hα hu hR
    (fun b hb hbr => let j := hsol b hb hbr; ⟨hb, j.smooth, j.periodic⟩)
    (hd R heq.symm) hR (Wiener.embedding * Real.sqrt (2 * (B + 1)))
  have ht₀ := (max_lt_iff.mp ht.1).1
  have htS := ht.2.le.trans hrs
  have h := hsol t ht₀ ht.2
  obtain ⟨A, _, hA⟩ := relative hα hu le_rfl h
  obtain ⟨n, hn'⟩ := ((hc.mul_const A).eventually
    (gt_mem_nhds (by simp : (0:ℝ) * A < 1))).exists
  have ht' := right_mem_Icc.mpr ht₀.le
  have hi := (hA le_rfl (Lifetime.restrict (hj n) ht₀ htS) hn' t ht').trans hn'.le
  rw [sqDist_comm] at hi
  have hs := Lifetime.slice h ht'
  have hs' := Lifetime.slice (hj n) (show t ∈ Icc 0 S from ⟨ht₀.le, htS⟩)
  refine hbig.not_ge ((Wiener.le_h4_of_smooth hα hu hs).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((energy_le_add_dist 4 hs' hs).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hB n t ⟨ht₀.le, htS⟩) hi) (by norm_num))))
    Wiener.embedding_pos.le

variable {f : Smooth} {g : ℕ → Smooth}

theorem sqDist_tendsto (hc : Tendsto g atTop (𝓝 f)) (m : ℕ) :
    Tendsto (fun n => sqDist m f.val (g n).val) atTop (𝓝 0) := by
  have hi : sqDist m f.val f.val = 0 := by rw [← dist_sq_eq, dist_self]; simp
  exact hi ▸ ((continuous_sqDist m f).continuousAt.tendsto.comp hc)

/-- Independent prefix criterion in the smooth topology. -/
theorem prefix_exists (hα : 1 < α) (hu : α ≤ 2)
    (hc : Tendsto g atTop (𝓝 f))
    (hj : ∀ n, Solves α (g n).val S (θ n) (u n))
    (hb : ∃ B : ℝ, ∀ n, ∀ t ∈ Icc 0 S, hsEnergy 4 (fourier (θ n t)) ≤ B) :
    ExistsThrough α f.val S :=
  prefix_exists_h4 hα hu f.regular (sqDist_tendsto hc 4) hj hb

/-- Uniformity is required only for each fixed shorter interval. -/
def PrefixBound (T : ℝ) (θ : ℕ → Path) : Prop :=
  ∀ b : ℝ, 0 < b → b < T →
    ∃ B : ℝ, ∀ n, ∀ t ∈ Icc 0 b, hsEnergy 4 (fourier (θ n t)) ≤ B

theorem through_prefixes (hα : 1 < α) (hu : α ≤ 2)
    (hc : Tendsto g atTop (𝓝 f))
    (hj : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hb : PrefixBound T θ) {b : ℝ} (hb₀ : 0 < b) (hbt : b < T) :
    ExistsThrough α f.val b :=
  prefix_exists hα hu hc (fun n => Lifetime.restrict (hj n) hb₀ hbt.le) (hb b hb₀ hbt)

/-- Exact maximal lifetime from the common closed terminal time and
unbounded terminal H⁴ energy along the approximating sequence. -/
theorem terminal_lifetime (hα : 1 < α) (hu : α ≤ 2)
    (hc : Tendsto g atTop (𝓝 f))
    (hj : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hb : PrefixBound T θ)
    (htop : Tendsto (fun n => hsEnergy 4 (fourier (θ n T))) atTop atTop) :
    lifetime α f.val = ENNReal.ofReal T := by
  obtain ⟨_, _, hm, _⟩ := localTheory hα hu f.val f.regular
  have hT := (hj 0).positive
  refine Lifetime.lifetime_eq hm hT (fun _ => through_prefixes hα hu hc hj hb) ?_
  rintro ⟨ψ, v, h⟩
  obtain ⟨A, _, hA⟩ := relative hα hu le_rfl h
  have hi := ((sqDist_tendsto hc 4).mul_const A).eventually
    (gt_mem_nhds (by simp : (0:ℝ) * A < 1))
  obtain ⟨n, hn, hn'⟩ := (hi.and (htop.eventually
    (eventually_gt_atTop (2 * (hsEnergy 4 (fourier (ψ T)) + 1))))).exists
  have ht := right_mem_Icc.mpr hT.le
  have hd := (hA le_rfl (hj n) hn T ht).trans hn.le
  exact hn'.not_ge ((energy_le_add_dist 4 (Lifetime.slice h ht)
    (Lifetime.slice (hj n) ht)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) (by norm_num)))

/-- A spatial derivative of an unbundled scalar field in the prescribed
sequence of coordinate directions. -/
def differential : List Bool → Field → Field
  | [], h => h
  | b :: w, h => differential w (fun x => fderiv ℝ h x (Spatial.dir b))

theorem jet_eq (w : List Bool) (f : Smooth) (x : cell) :
    jet w f x = differential w f.val x := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih =>
    rw [Spatial.jet_cons, ih]
    rfl

/-- First take time derivatives on the closed interval, then coordinate
derivatives of the periodic lift. -/
def derivative (S : ℝ) (n : ℕ) (w : List Bool) (ψ : Path) (t : ℝ) : Field :=
  differential w (fun x => iteratedDerivWithin n (fun s => ψ s x) (Icc 0 S) t)

def UniformMixed (S : ℝ) (θ : ℕ → Path) (ψ : Path) : Prop :=
  ∀ (n : ℕ) (w : List Bool) (ε : ℝ), 0 < ε → ∀ᶠ i in atTop,
    ∀ t ∈ Icc 0 S, ∀ x ∈ cell,
      |derivative S n w (θ i) t x - derivative S n w ψ t x| < ε

private theorem derivative_congr {ψ χ : Path} (he : EqOn ψ χ (Icc 0 S))
    (n : ℕ) (w : List Bool) {t : ℝ} (ht : t ∈ Icc 0 S) :
    derivative S n w ψ t = derivative S n w χ t :=
  congrArg (differential w) (funext fun x =>
    iteratedDerivWithin_congr (fun _ hs => congrFun (he hs) x) ht)

theorem UniformMixed.congr {ψ χ : Path} {η : ℕ → Path}
    (h : UniformMixed S θ ψ)
    (hθ : ∀ i, EqOn (θ i) (η i) (Icc 0 S)) (hψ : EqOn ψ χ (Icc 0 S)) :
    UniformMixed S η χ := by
  intro n w ε hε
  filter_upwards [h n w ε hε] with i hi
  intro t ht x hx
  rw [← derivative_congr (hθ i) n w ht, ← derivative_congr hψ n w ht]
  exact hi t ht x hx

private theorem family_convergence {X : Type*} [TopologicalSpace X]
    {F : X → Path} (hF : ∀ n, Mixed.Family S n F)
    {z : ℕ → X} {a : X} (hz : Tendsto z atTop (𝓝 a)) :
    UniformMixed S (F ∘ z) (F a) := by
  intro n w ε hε
  let A : C(X, C(Icc (0:ℝ) S, C(cell, ℝ))) :=
    ContinuousMap.curry ⟨_, (continuous_jet w).comp (Mixed.continuous_state (hF n))⟩
  have he (y : X) (t : Icc (0:ℝ) S) (x : cell) :
      A y t x = derivative S n w (F y) t x := by
    refine (jet_eq w (Mixed.state (hF n) (y,t)) x).trans ?_
    exact congrFun (congrArg (differential w)
      (funext fun v => Mixed.time_eq S (F y) n t v)) x
  have ha := A.continuous.continuousAt.tendsto.comp hz
  filter_upwards [Metric.tendsto_nhds.mp ha ε hε] with i hi
  intro t ht x hx
  let s : Icc (0:ℝ) S := ⟨t,ht⟩
  let v : cell := ⟨x,hx⟩
  have h₁ := ContinuousMap.dist_apply_le_dist (f := A (z i)) (g := A a) s
  have h₂ := ContinuousMap.dist_apply_le_dist (f := A (z i) s) (g := A a s) v
  have h₃ := h₂.trans_lt (h₁.trans_lt hi)
  rw [Real.dist_eq, he, he] at h₃
  exact h₃

def UniformVelocity (S : ℝ) (u : ℕ → Velocity) (v : Velocity) : Prop :=
  UniformMixed S (fun i t x => (u i t x).1) (fun t x => (v t x).1) ∧
  UniformMixed S (fun i t x => (u i t x).2) (fun t x => (v t x).2)

/-- The data and all solutions are unaltered. No auxiliary values away
from the closed interval enter the assertion. -/
theorem closed_convergence (hα : 1 < α) (hu : α ≤ 2)
    (hc : Tendsto g atTop (𝓝 f))
    (hj : ∀ n, Solves α (g n).val S (θ n) (u n))
    {ψ : Path} {v : Velocity} (h : Solves α f.val S ψ v) :
    UniformMixed S θ ψ ∧ UniformVelocity S u v := by
  let z : ℕ → domain α S := fun n => ⟨g n, θ n, u n, hj n⟩
  let a : domain α S := ⟨f, ψ, v, h⟩
  have hz : Tendsto z atTop (𝓝 a) := tendsto_subtype_rng.mpr hc
  have hj' (n : ℕ) := Stability.unique_closed hα hu (solves (z n)) (hj n)
  have h' := Stability.unique_closed hα hu (solves a) h
  refine ⟨(family_convergence (Mixed.scalar_family hα hu S) hz).congr
    (fun n => (hj' n).1) h'.1, ?_, ?_⟩
  · refine (family_convergence (fun i => (Mixed.scalar_family hα hu S i).horizontal hu)
      hz).congr ?_ ?_
    · exact fun n _ ht => funext fun x => congrArg Prod.fst (congrFun ((hj' n).2 ht) x)
    · exact fun _ ht => funext fun x => congrArg Prod.fst (congrFun (h'.2 ht) x)
  · refine (family_convergence (fun i => (Mixed.scalar_family hα hu S i).vertical hu)
      hz).congr ?_ ?_
    · exact fun n _ ht => funext fun x => congrArg Prod.snd (congrFun ((hj' n).2 ht) x)
    · exact fun _ ht => funext fun x => congrArg Prod.snd (congrFun (h'.2 ht) x)

/-- A single limit solution, with uniform convergence of all mixed derivatives
of scalar and velocity on every fixed shorter closed interval. -/
theorem exact_limit (hα : 1 < α) (hu : α ≤ 2)
    (hc : Tendsto g atTop (𝓝 f))
    (hj : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hb : PrefixBound T θ)
    (htop : Tendsto (fun n => hsEnergy 4 (fourier (θ n T))) atTop atTop) :
    lifetime α f.val = ENNReal.ofReal T ∧
      ∃ ψ v, Maximal α f.val ψ v ∧ Diverges α ψ T ∧
        ∀ b : ℝ, 0 < b → b < T → Solves α f.val b ψ v ∧
          UniformMixed b θ ψ ∧ UniformVelocity b u v := by
  have he := terminal_lifetime hα hu hc hj hb htop
  obtain ⟨ψ, v, hm, hd⟩ := localTheory hα hu f.val f.regular
  refine ⟨he, ψ, v, hm, hd T he, fun b hb₀ hbt => ?_⟩
  have h := hm.solves b hb₀ (((ENNReal.ofReal_lt_ofReal_iff (hj 0).positive).mpr hbt).trans_eq
    he.symm)
  exact ⟨h, closed_convergence hα hu hc (fun n => Lifetime.restrict (hj n) hb₀ hbt.le) h⟩

/-- Passage to the limit with no preselected datum. Each fixed derivative
of the initial data is bounded uniformly, while the terminal energies
diverge along the whole sequence. The common subsequence yields one true
solution whose maximal lifetime equals the specified T. -/
theorem extract (hα : 1 < α) (hu : α ≤ 2)
    (hi : BoundedJets g)
    (hj : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hb : PrefixBound T θ)
    (htop : Tendsto (fun n => hsEnergy 4 (fourier (θ n T))) atTop atTop) :
    ∃ (f : Smooth) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 f) ∧
      lifetime α f.val = ENNReal.ofReal T ∧
      ∃ ψ v, Maximal α f.val ψ v ∧ Diverges α ψ T ∧
        ∀ b : ℝ, 0 < b → b < T → Solves α f.val b ψ v ∧
          UniformMixed b (θ ∘ φ) ψ ∧ UniformVelocity b (u ∘ φ) v := by
  obtain ⟨f, φ, hφ, hc⟩ := hi.subsequence
  have hb' : PrefixBound T (θ ∘ φ) := by
    intro b hb₀ hbt
    obtain ⟨B, hB⟩ := hb b hb₀ hbt
    exact ⟨B, fun n => hB (φ n)⟩
  exact ⟨f, φ, hφ, hc, exact_limit hα hu hc (fun n => hj (φ n)) hb'
    (htop.comp hφ.tendsto_atTop)⟩

end GsqgSingular.SmoothLimit
