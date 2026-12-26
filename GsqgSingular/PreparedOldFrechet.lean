/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldVelocity
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-!
# Operator norms and local uniformity

An ordered coordinate jet of order n determines the full multilinear
differential. We use the same estimate for differences at two different
points. This yields joint continuity, with no time differentiability.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld
open GlobalEnergy Causal.Exterior

variable {f g : Point → Point} {z y : Point} {M : ℝ}

theorem ambient_append (w v : Word) (f : Point → Point) :
    ambient (w++v) f = ambient w (ambient v f) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append,ambient,ih]

theorem ambient_regular (hf : ContDiff ℝ ∞ f) (w : Word) :
    ContDiff ℝ ∞ (ambient w f) :=
  contDiff_iff_contDiffAt.mpr fun _ => ambient_smooth hf.contDiffAt w

theorem matrix_norm (L : Point →L[ℝ] Point) (hM : 0 ≤ M)
    (hb : ∀ i, ‖L (direction i)‖ ≤ M) : ‖L‖ ≤ 2*M := by
  apply L.opNorm_le_bound (by positivity)
  intro u
  have he : L u = u.1 • L (direction false) + u.2 • L (direction true) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp [Causal.Exterior.direction]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul (norm_fst_le u) (hb false) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le u) (hb true) (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem operator_compare (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ)
    (hM : 0 ≤ M) (hb : ∀ w : Word, w.length = n → ‖ambient w f z - ambient w g y‖ ≤ M) :
    ‖iteratedFDeriv ℝ n f z - iteratedFDeriv ℝ n g y‖ ≤ 2^n * M := by
  induction n generalizing f g with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp,
      Function.comp_apply,Function.comp_apply,← map_sub,LinearIsometryEquiv.norm_map,
      pow_zero,one_mul]
    exact hb [] rfl
  | succ n ih =>
    have hd (b : Bool) :
        ‖iteratedFDeriv ℝ n (ambient [b] f) z - iteratedFDeriv ℝ n (ambient [b] g) y‖ ≤
          2^n*M := by
      apply ih (ambient_regular hf _) (ambient_regular hg _)
      intro w hw
      rw [← ambient_append,← ambient_append]
      exact hb _ (by simp [hw])
    rw [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply,Function.comp_apply,← map_sub,LinearIsometryEquiv.norm_map]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
    rw [pow_succ',mul_assoc 2 (2^n) M,mul_assoc 2 (2^n*M)]
    apply matrix_norm _ (by positivity)
    intro i
    have hF := hf.fderiv_right (m := ∞) (by simp)
    have hG := hg.fderiv_right (m := ∞) (by simp)
    have H := ((iteratedFDeriv ℝ n (ambient [i] f) z -
      iteratedFDeriv ℝ n (ambient [i] g) y).le_opNorm m).trans
      (mul_le_mul_of_nonneg_right (hd i) (by positivity))
    simp only [sub_apply,
      ambient,iteratedFDeriv_clm_apply_const_apply hF (by simp : (n:ℕ∞ω) ≤ ∞),
      iteratedFDeriv_clm_apply_const_apply hG (by simp : (n:ℕ∞ω) ≤ ∞)] at H ⊢
    exact H

theorem operator_bound (hf : ContDiff ℝ ∞ f) (n : ℕ) (hM : 0 ≤ M)
    (hb : ∀ w : Word, w.length = n → ‖ambient w f z‖ ≤ M) :
    ‖iteratedFDeriv ℝ n f z‖ ≤ 2^n * M := by
  have hz (w : Word) : ambient w (fun _ => (0:Point)) = fun _ => (0:Point) := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [ambient,ih]
  have he := operator_compare (z := z) (y := z) hf
    (contDiff_const (c := (0:Point))) n hM fun w hw => by
      simpa [hz] using hb w hw
  simpa using he

variable {X : Type*} [TopologicalSpace X] {F : X → Point → Point} {p : X → Point}

theorem operator_continuous (hF : ∀ t, ContDiff ℝ ∞ (F t))
    (hw : ∀ w : Word, Continuous fun t => ambient w (F t) (p t)) (n : ℕ) :
    Continuous fun t => iteratedFDeriv ℝ n (F t) (p t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε/(2^(n+1))
  have hd : 0 < δ := by unfold δ; positivity
  have h : ∀ᶠ s in 𝓝 t, ∀ w ∈ words n,
      dist (ambient w (F s) (p s)) (ambient w (F t) (p t)) < δ :=
    (eventually_all_finset _).mpr fun w _ =>
      Metric.tendsto_nhds.mp ((hw w).continuousAt (x := t)) δ hd
  filter_upwards [h] with s hs
  rw [dist_eq_norm_sub]
  refine (operator_compare (hF s) (hF t) n hd.le ?_).trans_lt ?_
  · intro w hw'
    rw [← dist_eq_norm_sub]
    exact (hs w (mem_words.mpr hw'.le)).le
  · unfold δ
    rw [pow_succ,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [mul_pos (by positivity : (0:ℝ) < 2^n) hε]

theorem local_uniform {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {U : X → Y → Point → Point} {r : X → Y → Point}
    (hU : ∀ t a, ContDiff ℝ ∞ (U t a))
    (hw : ∀ w : Word, Continuous fun b : X × Y => ambient w (U b.1 b.2) (r b.1 b.2))
    (n : ℕ) (t : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ a, ‖iteratedFDeriv ℝ n (U s a) (r s a) -
      iteratedFDeriv ℝ n (U t a) (r t a)‖ < ε := by
  have h := operator_continuous (F := fun b : X × Y => U b.1 b.2)
    (p := fun b => r b.1 b.2) (fun b => hU _ _) hw n
  let u := ContinuousMap.curry (⟨_,h⟩ : C(X × Y,_))
  have ht : Continuous (fun s => dist (u s) (u t)) := u.continuous.dist continuous_const
  have hh : ∀ᶠ s in 𝓝 t, dist (u s) (u t) < ε :=
    ht.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hh] with s hs a
  rw [← dist_eq_norm_sub]
  exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := u s) (g := u t) a) hs

end GsqgSingular.PreparedOld
