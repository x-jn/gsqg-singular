/- Jianuo Xu, 2026. CC BY 4.0.
   The finite order energy recurrence follows GsqgSingular.SmoothCompact. -/
module

public import GsqgSingular.FlowDependence
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

@[expose] public section

/-!
# Uniform finite-order estimates for a periodic change of variables

The displacement itself can be arbitrarily large. Its derivatives of
orders one through m and the first m derivatives and values of the
initial profiles suffice for a uniform H^m bound on the transported family.
-/

noncomputable section
open Set
namespace GsqgSingular.TorusFlow
open SmoothStability

/-- The lift of the map used for composition. -/
def translate (D : Smooth × Smooth) (x : Point) := x + vector D x

def composeDisplacement (D : Smooth × Smooth) (g : Smooth) : Smooth where
  val := g.val ∘ translate D
  regular := by
    refine ⟨g.regular.1.comp (contDiff_id.add (D.1.regular.1.prodMk D.2.regular.1)), ?_⟩
    intro x k
    simp only [Function.comp_apply, translate, vector, D.1.regular.2 x k, D.2.regular.2 x k,
      add_right_comm x (lattice k)]
    exact g.regular.2 _ _

theorem compose_diff (D : Smooth × Smooth) (g : Smooth) (b : Bool) :
    Spatial.diff b (composeDisplacement D g) =
      Spatial.sum (composeDisplacement D (Spatial.diff b g))
        (Spatial.sum
          (Spatial.product (Spatial.diff b D.1) (composeDisplacement D (dx g)))
          (Spatial.product (Spatial.diff b D.2) (composeDisplacement D (dy g)))) := by
  refine Spatial.ext (funext fun x => ?_)
  have h1 := D.1.regular.1.differentiable (by simp) x
  have h2 := D.2.regular.1.differentiable (by simp) x
  have ht := (hasFDerivAt_id (𝕜 := ℝ) x).add
    (h1.hasFDerivAt.prodMk h2.hasFDerivAt)
  have hg := (g.regular.1.differentiable (by simp) (translate D x)).hasFDerivAt
  change fderiv ℝ (g.val ∘ translate D) x (Spatial.dir b) = _
  rw [(hg.comp x ht).fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ g.val (translate D x) (Spatial.dir b +
    (fderiv ℝ D.1.val x (Spatial.dir b), fderiv ℝ D.2.val x (Spatial.dir b))) = _
  rw [map_add, EnergyUnique.gradient_components _
    (fderiv ℝ D.1.val x (Spatial.dir b), fderiv ℝ D.2.val x (Spatial.dir b))]
  rfl

/-- A uniform bound for each spatial derivative through a fixed order. -/
def JetBound {X : Type*} (n : ℕ) (F : X → Smooth) : Prop :=
  ∀ w : List Bool, w.length ≤ n → ∃ M : ℝ, ∀ p, ‖jet w (F p)‖ ≤ M

namespace JetBound
variable {X : Type*} {F G : X → Smooth} {n : ℕ}

theorem compact {K : Set Smooth} (hk : IsCompact K) (hf : ∀ p, F p ∈ K) (n : ℕ) :
    JetBound n F := by
  intro w _
  obtain ⟨M, h⟩ := hk.bddAbove_image (continuous_jet w).norm.continuousOn
  exact ⟨M, fun p => h (mem_image_of_mem _ (hf p))⟩

theorem lower (h : JetBound (n+1) F) : JetBound n F :=
  fun w hw => h w (Nat.le_succ_of_le hw)

theorem diff (h : JetBound (n+1) F) (b : Bool) :
    JetBound n (fun p => Spatial.diff b (F p)) := by
  intro w hw
  simpa only [Spatial.jet_cons] using h (b :: w) (Nat.succ_le_succ hw)

theorem succ (h : JetBound 0 F) (hd : ∀ b, JetBound n (fun p => Spatial.diff b (F p))) :
    JetBound (n+1) F := by
  intro w hw
  cases w with
  | nil => exact h [] le_rfl
  | cons b w =>
    simp only [Spatial.jet_cons]
    exact hd b w (Nat.le_of_succ_le_succ hw)

theorem add (h : JetBound n F) (k : JetBound n G) :
    JetBound n (fun p => Spatial.sum (F p) (G p)) := by
  intro w hw
  obtain ⟨M, hm⟩ := h w hw
  obtain ⟨N, hn⟩ := k w hw
  refine ⟨M + N, fun p => ?_⟩
  rw [Spatial.jet_sum]
  exact (norm_add_le _ _).trans (add_le_add (hm p) (hn p))

private theorem mul_zero (h : JetBound n F) (k : JetBound n G) :
    JetBound 0 (fun p => Spatial.product (F p) (G p)) := by
  intro w hw
  have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
  subst w
  obtain ⟨M, hm⟩ := h [] (Nat.zero_le _)
  obtain ⟨N, hn⟩ := k [] (Nat.zero_le _)
  refine ⟨M * N, fun p => ?_⟩
  change ‖jet [] (F p) * jet [] (G p)‖ ≤ M * N
  exact (norm_mul_le _ _).trans
    (mul_le_mul (hm p) (hn p) (norm_nonneg _) ((norm_nonneg _).trans (hm p)))

theorem mul (h : JetBound n F) (k : JetBound n G) :
    JetBound n (fun p => Spatial.product (F p) (G p)) := by
  induction n generalizing F G with
  | zero => exact mul_zero h k
  | succ n ih =>
    refine succ (mul_zero h k) (fun b => ?_)
    simp only [Spatial.diff_product]
    exact (ih h.lower (k.diff b)).add (ih k.lower (h.diff b))

variable {D : X → Smooth × Smooth}

private theorem compose_zero (h : JetBound n F) :
    JetBound 0 (fun p => composeDisplacement (D p) (F p)) := by
  intro w hw
  have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
  subst w
  obtain ⟨M, hm⟩ := h [] (Nat.zero_le _)
  refine ⟨M, fun p => (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hm p))).mpr ?_⟩
  intro x
  obtain ⟨y, hy, k, he⟩ := Quotient.exists_cell (translate (D p) x)
  change ‖(F p).val (translate (D p) x)‖ ≤ M
  rw [he, (F p).regular.2]
  exact ((jet [] (F p)).norm_coe_le_norm ⟨y,hy⟩).trans (hm p)

/-- Finite-order chain rule, without any zeroth-order displacement bound. -/
theorem compose (h : JetBound n F)
    (hx : ∀ b, JetBound (n-1) (fun p => Spatial.diff b (D p).1))
    (hy : ∀ b, JetBound (n-1) (fun p => Spatial.diff b (D p).2)) :
    JetBound n (fun p => composeDisplacement (D p) (F p)) := by
  induction n generalizing F with
  | zero => exact compose_zero h
  | succ n ih =>
    have hx' (b : Bool) : JetBound (n-1) (fun p => Spatial.diff b (D p).1) :=
      fun w hw => hx b w (hw.trans (Nat.sub_le _ _))
    have hy' (b : Bool) : JetBound (n-1) (fun p => Spatial.diff b (D p).2) :=
      fun w hw => hy b w (hw.trans (Nat.sub_le _ _))
    refine succ (compose_zero h) (fun b => ?_)
    simp only [compose_diff]
    exact (ih (h.diff b) hx' hy').add (((hx b).mul (ih (h.diff false) hx' hy')).add
      ((hy b).mul (ih (h.diff true) hx' hy')))

private def zeroField : Smooth := ⟨fun _ => 0, contDiff_const, fun _ _ => rfl⟩

private theorem zero_energy (m : ℕ) (f : Smooth) :
    sqDist m zeroField.val f.val = hsEnergy m (fourier f.val) := by
  have hz : fourier zeroField.val = 0 := by funext k; simp [fourier, zeroField]
  rw [sqDist, hz, sub_zero]

theorem energy (h : JetBound n F) :
    ∃ M : ℝ, ∀ p, hsEnergy n (fourier (F p).val) ≤ M := by
  induction n generalizing F with
  | zero =>
    obtain ⟨M, hb⟩ := h [] le_rfl
    refine ⟨M ^ 2, fun p => ?_⟩
    rw [← zero_energy]
    refine (zero_dist_le _ _).trans ?_
    have he : onCell zeroField = 0 := rfl
    rw [he, dist_zero_right]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb p) 2
  | succ n ih =>
    obtain ⟨M, hm⟩ := ih h.lower
    obtain ⟨X, hx⟩ := ih (h.diff false)
    obtain ⟨Y, hy⟩ := ih (h.diff true)
    have hx₀ : dx zeroField = zeroField := by
      refine Spatial.ext (funext fun x => ?_)
      simp [dx, zeroField]
    have hy₀ : dy zeroField = zeroField := by
      refine Spatial.ext (funext fun x => ?_)
      simp [dy, zeroField]
    refine ⟨M + X + Y, fun p => ?_⟩
    rw [← zero_energy, succ_dist, hx₀, hy₀, zero_energy, zero_energy, zero_energy]
    exact add_le_add (add_le_add (hm p) (hx p)) (hy p)

end JetBound

open scoped Real

/-- A derivative vanishes somewhere along each circle in its own direction. -/
theorem directional_bound (f : Smooth) (b : Bool) :
    ‖onCell (Spatial.diff b f)‖ ≤
      ‖onCell (Spatial.diff b (Spatial.diff b f))‖ * (2 * π) := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  let q (s : ℝ) : Point := x.val + s • Spatial.dir b
  have hq (s : ℝ) : HasDerivAt q (Spatial.dir b) s := by
    simpa only [one_smul] using! (((hasDerivAt_id' s).smul_const (Spatial.dir b)).const_add x.val)
  have h₀ : q 0 = x.val := by simp [q]
  have hp : 0 < 2 * π := by positivity
  have he : f.val (q 0) = f.val (q (2 * π)) := by
    rw [h₀]
    have hk : ∃ k, (2 * π) • Spatial.dir b = lattice k := by
      cases b
      · exact ⟨(1,0), by simp [Spatial.dir, lattice, Prod.smul_mk, smul_eq_mul]⟩
      · exact ⟨(0,1), by simp [Spatial.dir, lattice, Prod.smul_mk, smul_eq_mul]⟩
    obtain ⟨k,hk⟩ := hk
    unfold q
    rw [hk, f.regular.2]
  have hd (g : Smooth) (s : ℝ) :
      HasDerivAt (fun z => g.val (q z)) ((Spatial.diff b g).val (q s)) s :=
    (g.regular.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hq s)
  obtain ⟨s,hs,hz⟩ := exists_hasDerivAt_eq_zero (f := fun z => f.val (q z))
    (f' := fun z => (Spatial.diff b f).val (q z)) hp
    (fun z _ => (hd f z).continuousAt.continuousWithinAt) he (fun z _ => hd f z)
  let g := Spatial.diff b f
  let M := ‖onCell (Spatial.diff b g)‖
  have hm (r : ℝ) (_ : r ∈ Icc 0 (2 * π)) : ‖(Spatial.diff b g).val (q r)‖ ≤ M := by
    obtain ⟨y,hy,k,hk⟩ := Quotient.exists_cell (q r)
    rw [hk, (Spatial.diff b g).regular.2]
    exact (onCell (Spatial.diff b g)).norm_coe_le_norm ⟨y,hy⟩
  have hv := (convex_Icc (0:ℝ) (2 * π)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => g.val (q z)) (f' := fun z => (Spatial.diff b g).val (q z))
    (fun z _ => (hd g z).hasDerivWithinAt) hm (left_mem_Icc.mpr hp.le) (Ioo_subset_Icc_self hs)
  change g.val (q s) = 0 at hz
  rw [hz, h₀, zero_sub, norm_neg, sub_zero, Real.norm_eq_abs s, abs_of_pos hs.1] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left hs.2.le (norm_nonneg _))

/-- On periodic lifts, a bound for the third derivatives alone gives
the bounds for derivatives of positive orders up to three. -/
theorem derivatives_of_third {X : Type*} {F : X → Smooth}
    (h : ∀ a b c : Bool, ∃ M : ℝ, ∀ p, ‖jet [a,b,c] (F p)‖ ≤ M) (a : Bool) :
    JetBound 2 (fun p => Spatial.diff a (F p)) := by
  have h2 (b : Bool) : ∃ M : ℝ, ∀ p, ‖onCell (Spatial.diff b (Spatial.diff a (F p)))‖ ≤ M := by
    obtain ⟨M,hM⟩ := h a b b
    simp only [Spatial.jet_cons, jet] at hM
    refine ⟨M * (2 * π), fun p => (directional_bound _ _).trans
      (mul_le_mul_of_nonneg_right (hM p) (by positivity))⟩
  intro w hw
  match w with
  | [] =>
    obtain ⟨M,hM⟩ := h2 a
    exact ⟨M * (2 * π), fun p => (directional_bound _ _).trans
      (mul_le_mul_of_nonneg_right (hM p) (by positivity))⟩
  | [b] =>
    simp only [Spatial.jet_cons]
    exact h2 b
  | [b,c] =>
    simpa only [Spatial.jet_cons] using h a b c
  | _::_::_::_ => simp at hw

end GsqgSingular.TorusFlow
