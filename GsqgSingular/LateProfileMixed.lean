/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelBoundedStep
public import GsqgSingular.Horizontal.GraphLevel
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# Mixed carrier estimates in the closed label bands

Pass from ordinary horizontal derivatives followed by label derivatives
to Fréchet derivatives on the two closed strips. Commuting partials
uses the density of interior points in each strip.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.LateProfile.Mixed
open GraphLevel GraphLevel.Estimates

variable {E : Set ℝ} {B : ℝ} {m n a b : ℕ} {f : Field}

abbrev region (E : Set ℝ) : Set Point := univ ×ˢ E

def dir (E : Set ℝ) (v : Point) (f : Field) : Field :=
  fun z => fderivWithin ℝ f (region E) z v

def part (E : Set ℝ) (a b : ℕ) (f : Field) : Field :=
  (dir E (0,1))^[b] ((dir E (1,0))^[a] f)

theorem dir_smooth (hu : UniqueDiffOn ℝ E) (hf : ContDiffOn ℝ (n+1:ℕ) f (region E))
    (v : Point) : ContDiffOn ℝ n (dir E v f) (region E) :=
  (hf.fderivWithin (uniqueDiffOn_univ.prod hu) (m := n) (by simp)).clm_apply contDiffOn_const

theorem dir_iterate (hu : UniqueDiffOn ℝ E) (hf : ContDiffOn ℝ m f (region E))
    (v : Point) (h : n + a ≤ m) :
    ContDiffOn ℝ n ((dir E v)^[a] f) (region E) := by
  induction a generalizing n with
  | zero => exact hf.of_le (by exact_mod_cast Nat.le_of_add_right_le h)
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact dir_smooth hu (ih (n := n+1) (by omega)) _

theorem smooth (hu : UniqueDiffOn ℝ E) (hf : ContDiffOn ℝ m f (region E))
    (h : a+b+n ≤ m) : ContDiffOn ℝ n (part E a b f) (region E) :=
  dir_iterate hu (dir_iterate hu hf _ (show (n+b)+a ≤ m by omega)) _ le_rfl

theorem commute (hu : UniqueDiffOn ℝ E) (hc : E ⊆ closure (interior E))
    (hf : ContDiffOn ℝ (2:ℕ) f (region E)) (v w : Point) :
    EqOn (dir E v (dir E w f)) (dir E w (dir E v f)) (region E) := by
  intro z hz
  have hs : UniqueDiffOn ℝ (region E) := uniqueDiffOn_univ.prod hu
  have hz' : z ∈ closure (interior (region E)) := by
    rw [region,interior_prod_eq,closure_prod_eq,interior_univ,closure_univ]
    exact ⟨trivial,hc hz.2⟩
  have hd := (hf.fderivWithin hs (m := 1) (by norm_num)).differentiableOn one_ne_zero z hz
  unfold dir
  rw [fderivWithin_clm_apply (hs z hz) hd (differentiableWithinAt_const _),
    fderivWithin_clm_apply (hs z hz) hd (differentiableWithinAt_const _)]
  simpa using (hf z hz).isSymmSndFDerivWithinAt (by simp) hs hz' hz v w

theorem vertical (E : Set ℝ) (a b : ℕ) (f : Field) :
    dir E (0,1) (part E a b f) = part E a (b+1) f := by
  rw [part,part,Function.iterate_succ_apply']

theorem horizontal (hu : UniqueDiffOn ℝ E) (hc : E ⊆ closure (interior E))
    (hf : ContDiffOn ℝ m f (region E)) (h : a+b+1 ≤ m) :
    EqOn (dir E (1,0) (part E a b f)) (part E (a+1) b f) (region E) := by
  induction b with
  | zero => intro z _; simp only [part,Function.iterate_zero_apply,Function.iterate_succ_apply']
  | succ b ih =>
    intro z hz
    rw [← vertical,commute hu hc (smooth hu hf (show a+b+2 ≤ m by omega)) _ _ hz,← vertical]
    exact congrArg (fun L : Point →L[ℝ] ℝ => L (0,1)) (fderivWithin_congr (ih (by omega)) (ih (by omega) hz))

theorem along_x (hf : ContDiffOn ℝ (1:ℕ) f (region E)) (x y : ℝ) (hy : y ∈ E) :
    HasDerivAt (fun t => f (t,y)) (dir E (1,0) f (x,y)) x := by
  have hd := (hf.differentiableOn (by simp) (x,y)
    (show (x,y) ∈ region E from ⟨trivial,hy⟩)).hasFDerivWithinAt
  apply hasDerivWithinAt_univ.mp
  exact hd.comp_hasDerivWithinAt (t := region E) x
    (((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)).hasDerivWithinAt)
    (fun _ _ => ⟨trivial,hy⟩)

theorem along_y (hf : ContDiffOn ℝ (1:ℕ) f (region E)) (x y : ℝ) (hy : y ∈ E) :
    HasDerivWithinAt (fun t => f (x,t)) (dir E (0,1) f (x,y)) E y := by
  have hd := (hf.differentiableOn (by simp) (x,y)
    (show (x,y) ∈ region E from ⟨trivial,hy⟩)).hasFDerivWithinAt
  exact hd.comp_hasDerivWithinAt (t := region E) y
    (((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)).hasDerivWithinAt)
    (fun _ h => ⟨trivial,h⟩)

theorem part_x (hu : UniqueDiffOn ℝ E) (hf : ContDiffOn ℝ m f (region E))
    (h : a ≤ m) (x y : ℝ) (hy : y ∈ E) :
    part E a 0 f (x,y) = iteratedDeriv a (fun t => f (t,y)) x := by
  induction a generalizing x with
  | zero => simp [part]
  | succ a ih =>
    rw [iteratedDeriv_succ,← show (fun t => part E a 0 f (t,y)) =
      iteratedDeriv a (fun t => f (t,y)) from funext fun t => ih (by omega) t]
    rw [(along_x (smooth hu hf (show a+0+1 ≤ m by omega)) x y hy).deriv]
    simp only [part,Function.iterate_zero_apply,Function.iterate_succ_apply']

theorem part_xy (hu : UniqueDiffOn ℝ E) (hf : ContDiffOn ℝ m f (region E))
    (h : a+b ≤ m) (x y : ℝ) (hy : y ∈ E) :
    part E a b f (x,y) =
      iteratedDerivWithin b (fun s => iteratedDeriv a (fun t => f (t,s)) x) E y := by
  induction b generalizing y with
  | zero =>
    rw [iteratedDerivWithin_zero]
    exact part_x hu hf (by omega) x y hy
  | succ b ih =>
    have he : EqOn (fun s => part E a b f (x,s))
        (iteratedDerivWithin b (fun s => iteratedDeriv a (fun t => f (t,s)) x) E) E :=
      fun s hs => ih (by omega) s hs
    rw [iteratedDerivWithin_succ,← derivWithin_congr he (he hy)]
    rw [(along_y (smooth hu hf (show a+b+1 ≤ m by omega)) x y hy).derivWithin (hu y hy),
      vertical]

theorem part_bound (hu : UniqueDiffOn ℝ E) (hc : E ⊆ closure (interior E))
    (hf : ContDiffOn ℝ m f (region E)) (hB : 0 ≤ B)
    (hm : ∀ i j : ℕ, i+j ≤ m → ∀ x, ∀ y ∈ E,
      ‖iteratedDerivWithin j (fun s => iteratedDeriv i (fun t => f (t,s)) x) E y‖ ≤ B)
    (h : a+b+n ≤ m) :
    Bounded (region E) n (2^n*B) (part E a b f) := by
  have h₀ (i j : ℕ) (hi : i+j ≤ m) (z : Point) (hz : z ∈ region E) :
      ‖part E i j f z‖ ≤ B := by
    obtain ⟨x,y⟩ := z
    rw [part_xy hu hf hi x y hz.2]
    exact hm i j hi x y hz.2
  induction n generalizing a b with
  | zero =>
    refine ⟨smooth hu hf h,fun k hk z hz => ?_⟩
    rw [Nat.eq_zero_of_le_zero hk,norm_iteratedFDerivWithin_zero,pow_zero,one_mul]
    exact h₀ _ _ (by omega) z hz
  | succ n ih =>
    rw [pow_succ, mul_comm _ 2,two_mul,add_mul]
    have h₁ := smooth hu hf (show a+b+1 ≤ m by omega)
    refine bounded_step hu ?_ (ih (a := a+1) (b := b) (by omega))
      (ih (a := a) (b := b+1) (by omega)) ?_ ?_
    · intro z hz
      exact (h₀ _ _ (by omega) z hz).trans
        ((le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
          (le_add_of_nonneg_right (by positivity)))
    · intro x y hy
      rw [← horizontal hu hc hf (show a+b+1 ≤ m by omega) (show (x,y) ∈ region E from
        ⟨trivial,hy⟩)]
      exact along_x h₁ x y hy
    · intro x y hy
      rw [← vertical]
      exact along_y h₁ x y hy

theorem to_bounded (hu : UniqueDiffOn ℝ E) (hc : E ⊆ closure (interior E))
    (hf : ContDiffOn ℝ m f (region E)) (hB : 0 ≤ B)
    (hm : ∀ i j : ℕ, i+j ≤ m → ∀ x, ∀ y ∈ E,
      ‖iteratedDerivWithin j (fun s => iteratedDeriv i (fun t => f (t,s)) x) E y‖ ≤ B) :
    Bounded (region E) m (2^m*B) f :=
  part_bound hu hc hf hB hm (show 0+0+m ≤ m by omega)

theorem bands_closure {e : ℝ} (he : 0 < e) : bands e ⊆ closure (interior (bands e)) := by
  have aux {u v : ℝ} (hu : u < v) (h : Icc u v ⊆ bands e) :
      Icc u v ⊆ closure (interior (bands e)) := by
    simpa only [closure_interior_Icc hu.ne] using closure_mono (interior_mono h)
  exact union_subset (aux (by linarith) subset_union_left) (aux (by linarith) subset_union_right)

theorem carrier {e : ℝ} (he : 0 < e)
    (hf : ContDiffOn ℝ m f (univ ×ˢ Horizontal.VerticalJet.domain e)) (hB : 0 ≤ B)
    (hm : ∀ i j : ℕ, i+j ≤ m → ∀ x, ∀ y ∈ Horizontal.VerticalJet.domain e,
      ‖iteratedDerivWithin j (fun s => iteratedDeriv i (fun t => f (t,s)) x)
        (Horizontal.VerticalJet.domain e) y‖ ≤ B) :
    Bounded (domain e) m (2^m*B) f := by
  rw [← Horizontal.bands_eq_domain] at hf hm
  exact to_bounded (unique_bands he) (bands_closure he) hf hB hm

end GsqgSingular.LateProfile.Mixed
