/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyPhysical

@[expose] public section

/-!
# Uniform consequences of the early estimates

Explicit evaluation of the unweighted Sobolev norm at a point supplies
the C bounds on W − Wb used in the strip comparison. The smallness holds
uniformly even after charging any fixed power of Q.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace GsqgSingular.EarlyEnergy
open StripTimes PacketBudget
open GlobalEnergy (Word jet)

theorem unit_caps (m : ℕ) : Caps m 1 1 1 := by
  refine ⟨zero_lt_one,?_,?_⟩ <;> intro w _ <;> simp [wt,factor]

theorem uniform_sobolev {m n : ℕ} {w : Word} {f : Field} (h : ContDiff ℝ n f)
    (hc : HasCompactSupport f) (hm : m ≤ n) (hw : w.length+2 ≤ m) (x : Point) :
    |jet 1 w f x| ≤ 2 * sobolev m f := by
  have h₁ : Continuous (1 : Field) := continuous_const
  simpa [size,sumArea,weightedArea,sobolev,wt,factor] using
    jet_sup (unit_caps m) h hc hm h₁ (fun _ => le_rfl) hw x

theorem decay_epsilon {c : ℝ} (hc : 0 < c) :
    ∀ᶠ l : ℝ in atTop, 2 * exp (-(c/2)*nextScale l) ≤ epsilon l ^ 2 := by
  filter_upwards [log_losses (log 2) 0 2 (show (0:ℝ)<5/4 by norm_num)
    (show (1:ℝ)/12 < 5/4 by norm_num) (show 0<c/2 by positivity),
    eventually_gt_atTop 0] with l h hl
  rw [epsilon_eq hl, ← log_le_log_iff (by positivity) (by positivity), log_pow,
    log_mul (by norm_num) (exp_pos _).ne',log_exp,log_exp]
  unfold nextScale
  norm_num
  linarith only [h]

namespace Stream
variable {s : Stream} {p : Tuning} {l S t : ℝ} {W : Path} {i : ℕ}

theorem Control.cb (h : s.Control p l W S) (hs : s.Regular p l W S)
    (ht : t ∈ Icc 0 S) (hi : i+2 ≤ p.m) :
    Cb i ((W-s.Wb) t) (2*exp (-(p.c/2)*nextScale l)) := by
  refine ⟨(h.uniform _ ht i hi).reg,by positivity,?_⟩
  intro w hw x
  refine (uniform_sobolev (hs.spatial.1 _ ht) (slab_compact hs.compact ht)
    (Nat.le_succ _) ((Nat.add_le_add_right hw 2).trans hi) x).trans ?_
  exact mul_le_mul_of_nonneg_left (h.small _ ht _ le_rfl) zero_le_two

theorem cb_epsilon (p : Tuning) :
    ∀ᶠ l : ℝ in atTop, ∀ (s : Stream) (W : Path) (S : ℝ),
      s.Control p l W S → s.Regular p l W S →
      ∀ t ∈ Icc 0 S, ∀ i, i+2 ≤ p.m → Cb i ((W-s.Wb) t) (epsilon l ^ 2) := by
  filter_upwards [decay_epsilon p.decay] with l h s W S hu he _ ht _ hi
  exact (hu.cb he ht hi).enlarge h

theorem cb_power (p : Tuning) (N : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ (s : Stream) (W : Path) (S : ℝ),
      s.Control p l W S → s.Regular p l W S →
      ∀ t ∈ Icc 0 S, ∀ i, i+2 ≤ p.m → Cb i ((W-s.Wb) t) (q l ^ (-N)) := by
  filter_upwards [precursor_cost (show 0<p.c/2 from half_pos p.decay)
    (show (0:ℝ)<1/2 by norm_num) N 0] with l h s W S hu he t ht i hi
  rw [zero_mul,exp_zero,mul_one] at h
  refine (hu.cb he ht hi).enlarge ?_
  rw [Real.rpow_neg (q_pos l).le, ← one_div,
    le_div_iff₀ (Real.rpow_pos_of_pos (q_pos l) N)]
  linarith only [h]

/-- All terms in the Sobolev norm of the difference are integrable. -/
theorem Regular.integrable (h : s.Regular p l W S)
    (ht : t ∈ Icc 0 S) {w : Word} (hw : w.length ≤ p.m) :
    Integrable (fun x => (jet 1 w ((W-s.Wb) t) x)^2) :=
  (jet_test (h.spatial.1 _ ht) (slab_compact h.compact ht) (Nat.le_succ_of_le hw)).int_sq

/-- The actual principal-value operator is an absolutely convergent
compensated integral at every point of the profile. -/
theorem Solution.integrable {g : Field} (h : s.Solution p l S g W)
    (ht : t ∈ Icc 0 S) (j : Bool) (x : Point) :
    Integrable (fun z : Point => EarlyKernel.kdComp p.α (p.d l) j z *
      (W t (x-z) - W t x)) :=
  (EarlyKernel.kd_local p.lower p.upper (radius_pos _ _ _) j).integrable
    ((h.profile.1 _ ht).of_le (by simp)) x

theorem Accurate.integrable {V U : Velocity} (h : s.Accurate p l W S V U i)
    (ht : t ∈ Icc 0 S) {w : Word} (hw : w.length ≤ i) :
    IntegrableOn (fun x => (jet 1 w (s.residual p l W V U t) x)^2)
      (strip (boxSize p.α l)) :=
  (h.error _ ht).integrable hw

end Stream

end GsqgSingular.EarlyEnergy
