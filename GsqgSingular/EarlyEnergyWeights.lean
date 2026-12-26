/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyJets
public import GsqgSingular.EarlyEnergySobolev

@[expose] public section

/-!
# Anisotropic jet weights and the horizontal tail

Use p = p_b, h = (N_* π_*)⁻¹ and p/h = N_* K_*. The common factor
p^(-1/2) compensates the divergence of the horizontal dilation.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word axis step jet indices canonical)

def letter (p h : ℝ) (i : Bool) := if i then h else p

def factor (p h : ℝ) (w : Word) := p ^ w.count false * h ^ w.count true
def wt (p h : ℝ) (w : Word) := factor p h w / √p

def weightedArea (Ω u : Field) (p h : ℝ) (w : Word) :=
  wt p h w ^ 2 * area (Ω * jet 1 w u)

def sumArea (m : ℕ) (Ω u : Field) (p h : ℝ) :=
  ∑ w ∈ indices m, weightedArea Ω u p h w

def size (m : ℕ) (Ω u : Field) (p h : ℝ) := √(sumArea m Ω u p h)
def sobolev (m : ℕ) (u : Field) := √(∑ w ∈ indices m, area (jet 1 w u))

variable {p h P N K A B : ℝ} {w l r : Word} {m n : ℕ} {Ω u : Field}

theorem factor_cons (p h : ℝ) (i : Bool) (w : Word) :
    factor p h (i::w) = letter p h i * factor p h w := by
  cases i <;> simp [factor, letter, pow_succ] <;> ring

theorem factor_append (p h : ℝ) (w v : Word) :
    factor p h (w++v) = factor p h w * factor p h v := by
  simp only [factor, List.count_append, pow_add]
  ring

theorem wt_cons (p h : ℝ) (i : Bool) (w : Word) :
    wt p h (i::w) = letter p h i * wt p h w := by
  rw [wt, factor_cons, wt]
  ring

theorem wt_canonical (p h : ℝ) (w : Word) : wt p h (canonical w) = wt p h w := by
  unfold wt
  have he : factor p h (canonical w) = factor p h w := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      cases i
      · rw [canonical, factor_cons, factor_cons, ih]
      · rw [canonical, factor_append, ih, factor_cons, factor_cons]
        simp [factor]
        ring
  rw [he]

theorem split_weight (hs : Split w l r) (p h : ℝ) :
    wt p h w = factor p h l * wt p h r := by
  simp only [wt, factor, ← hs.count false, ← hs.count true, pow_add]
  ring

theorem wt_pos (hp : 0 < p) (hh : 0 < h) (w : Word) : 0 < wt p h w := by
  unfold wt factor
  positivity

theorem size_nonneg (m : ℕ) (Ω u : Field) (p h : ℝ) : 0 ≤ size m Ω u p h :=
  Real.sqrt_nonneg _

theorem weightedArea_nonneg (Ω u : Field) (p h : ℝ) (w : Word) :
    0 ≤ weightedArea Ω u p h w := mul_nonneg (sq_nonneg _) (area_nonneg _)

theorem sumArea_nonneg (m : ℕ) (Ω u : Field) (p h : ℝ) : 0 ≤ sumArea m Ω u p h :=
  Finset.sum_nonneg fun w _ => weightedArea_nonneg _ _ _ _ w

theorem size_sq (m : ℕ) (Ω u : Field) (p h : ℝ) :
    size m Ω u p h ^ 2 = sumArea m Ω u p h := Real.sq_sqrt (sumArea_nonneg _ _ _ _ _)

/-- The ordered jet can be used even if it was produced by a product rule
in a noncanonical order. -/
theorem weighted_bound (hu : ContDiff ℝ n u) (hm : m ≤ n) (hw : w.length ≤ m) :
    wt p h w * norm₂ (Ω * jet 1 w u) ≤ size m Ω u p h := by
  have hi : canonical w ∈ indices m :=
    Finset.mem_image.mpr ⟨w,GlobalEnergy.mem_words.mpr hw,rfl⟩
  have hb := Finset.single_le_sum
    (f := weightedArea Ω u p h) (fun v _ => weightedArea_nonneg _ _ _ _ v) hi
  rw [weightedArea, wt_canonical, jet_canonical hu (hw.trans hm)] at hb
  have he : (wt p h w * norm₂ (Ω * jet 1 w u))^2 ≤ size m Ω u p h ^ 2 := by
    rw [mul_pow, norm₂_sq, size_sq]
    exact hb
  exact le_of_sq_le_sq he (size_nonneg _ _ _ _ _)

/-- P dominates p and 1, N ≤ p/h ≤ K. -/
structure Scale (p h P N K : ℝ) : Prop where
  pos : 0 < h
  small : h ≤ 1
  one : 1 ≤ N
  low : N * h ≤ p
  high : p ≤ K * h
  large : 1 ≤ P
  bound : p ≤ P

namespace Scale
variable (s : Scale p h P N K)
include s

theorem le : h ≤ p := (le_mul_of_one_le_left s.pos.le s.one).trans s.low

theorem p_pos : 0 < p := s.pos.trans_le s.le

theorem k_one : 1 ≤ K := by
  apply le_of_mul_le_mul_right _ s.pos
  rw [one_mul]
  exact s.le.trans s.high

theorem letter_lower (i : Bool) : h ≤ letter p h i := by
  cases i
  · exact s.le
  · exact le_rfl

theorem letter_upper (i : Bool) : letter p h i ≤ p := by
  cases i
  · exact le_rfl
  · exact s.le

theorem factor_bound (hw : w.length ≤ m) : factor p h w ≤ P^m := by
  refine le_trans ?_ (pow_le_pow_right₀ s.large hw)
  clear hw
  induction w with
  | nil => simp [factor]
  | cons i w ih =>
    rw [factor_cons, List.length_cons, pow_succ']
    exact mul_le_mul ((s.letter_upper i).trans s.bound) ih
      (by have := s.pos; have := s.p_pos; unfold factor; positivity) (zero_le_one.trans s.large)

theorem split_bound (hs : Split w l r) (hw : w.length ≤ m) :
    wt p h w ≤ P^m * wt p h r := by
  rw [split_weight hs]
  exact mul_le_mul_of_nonneg_right (s.factor_bound (hs.left_le.trans hw))
    (wt_pos s.p_pos s.pos _).le

theorem split_bound' (hs : Split w l r) (hw : w.length ≤ m) :
    wt p h w ≤ P^m * wt p h l := by
  have ht : Split w r l :=
    ⟨(add_comm _ _).trans hs.length, fun i => (add_comm _ _).trans (hs.count i),
     hs.left_nil,hs.right_nil⟩
  exact s.split_bound ht hw

/-- The positive order on the velocity saves one factor p. This is
essential when the differentiated transport acts in the vertical direction. -/
theorem transport (hs : Split w l r) (hw : w.length ≤ m) (hl : l ≠ []) (i : Bool) :
    wt p h w ≤ (K * P^m) * wt p h (i::r) := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons j l =>
    have hlen := hs.left_le.trans hw
    simp only [List.length_cons] at hlen
    have hk := zero_le_one.trans s.k_one
    have hc := (s.letter_upper j).trans
      (s.high.trans (mul_le_mul_of_nonneg_left (s.letter_lower i) hk))
    rw [split_weight hs, factor_cons, wt_cons]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hc (s.factor_bound (w := l) (m := m)
      (by omega)) (by have := s.pos; have := s.p_pos; unfold factor; positivity)
      (mul_nonneg hk (s.pos.le.trans (s.letter_lower i)))) (wt_pos s.p_pos s.pos r).le).trans_eq ?_
    ring

end Scale


/-- A common cap on the weights and their reciprocals, only through the
finite order used in the argument. -/
structure Caps (m : ℕ) (p h A : ℝ) : Prop where
  pos : 0 < A
  upper : ∀ w : Word, w.length ≤ m → wt p h w ≤ A
  lower : ∀ w : Word, w.length ≤ m → 1 ≤ A * wt p h w

theorem Scale.caps (s : Scale p h P N K) {a : ℝ} (ha : 1 ≤ a)
    (h₀ : 1 ≤ a*h) (h₁ : P ≤ a) (m : ℕ) :
    Caps m p h (a^(m+1)) := by
  have ha' := zero_lt_one.trans_le ha
  have hp := s.p_pos
  have hu : √p ≤ a := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨ha'.le, (s.bound.trans h₁).trans (by nlinarith)⟩
  have hl : 1 ≤ a * √p := by
    have hh : 1 ≤ a*p := h₀.trans (mul_le_mul_of_nonneg_left s.le ha'.le)
    have hsq : 1^2 ≤ (a * √p)^2 := by
      rw [mul_pow, Real.sq_sqrt hp.le, one_pow]
      exact hh.trans (mul_le_mul_of_nonneg_right (by nlinarith) hp.le)
    exact le_of_sq_le_sq hsq (by positivity)
  refine ⟨by positivity, ?_, ?_⟩
  · intro w hw
    rw [wt, div_le_iff₀ (Real.sqrt_pos.mpr hp), pow_succ, mul_assoc]
    exact ((s.factor_bound hw).trans
      (pow_le_pow_left₀ (zero_le_one.trans s.large) h₁ _)).trans
        (le_mul_of_one_le_right (by positivity) hl)
  · intro w hw
    have hlo : 1 ≤ a^w.length * factor p h w := by
      clear hw
      induction w with
      | nil => simp [factor]
      | cons i w ih =>
        have hi := h₀.trans (mul_le_mul_of_nonneg_left (s.letter_lower i) ha'.le)
        refine (one_le_mul_of_one_le_of_one_le hi ih).trans_eq ?_
        rw [List.length_cons, pow_succ, factor_cons]
        ring
    have hfact : 0 ≤ factor p h w := by have := s.pos; unfold factor; positivity
    have hm : 1 ≤ a^m * factor p h w :=
      hlo.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hw) hfact)
    rw [wt, ← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr hp), one_mul, pow_succ']
    exact (hu.trans (le_mul_of_one_le_right ha'.le hm)).trans_eq (by ring)

theorem weighted_jet (hcap : Caps m p h A) (hu : ContDiff ℝ n u)
    (hm : m ≤ n) (hw : w.length ≤ m) :
    norm₂ (Ω * jet 1 w u) ≤ A * size m Ω u p h := by
  refine (le_mul_of_one_le_left (norm₂_nonneg _) (hcap.lower w hw)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (weighted_bound hu hm hw) hcap.pos.le

theorem unweighted_jet (hcap : Caps m p h A) (hu : ContDiff ℝ n u)
    (hs : HasCompactSupport u) (hm : m ≤ n) (hΩ : Continuous Ω)
    (h₁ : ∀ x, 1 ≤ Ω x) (hw : w.length ≤ m) :
    norm₂ (jet 1 w u) ≤ A * size m Ω u p h := by
  have ht := jet_test hu hs (hw.trans hm)
  refine (norm₂_mono ht (ht.left hΩ) ?_).trans (weighted_jet hcap hu hm hw)
  intro x
  rw [Pi.mul_apply, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) ((h₁ x).trans (le_abs_self _))

theorem remove_weights (hcap : Caps m p h A) (hu : ContDiff ℝ n u)
    (hs : HasCompactSupport u) (hm : m ≤ n) (hΩ : Continuous Ω)
    (h₁ : ∀ x, 1 ≤ Ω x) {i : ℕ} (hi : i ≤ m) :
    sobolev i u ≤ A * size m Ω u p h := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hcap.pos.le (size_nonneg _ _ _ _ _), ?_⟩
  rw [mul_pow, size_sq, sumArea, Finset.mul_sum]
  have hsub : indices i ⊆ indices m := by
    intro w hw
    obtain ⟨a,b,h,rfl⟩ := GlobalEnergy.mem_indices.mp hw
    exact GlobalEnergy.mem_indices.mpr ⟨a,b,h.trans hi,rfl⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun w _ _ => mul_nonneg (sq_nonneg _) (weightedArea_nonneg _ _ _ _ _)))
  refine Finset.sum_le_sum ?_
  intro w hw
  have hw' := (GlobalEnergy.indices_length hw).trans hi
  have ht := jet_test hu hs (hw'.trans hm)
  have hle : norm₂ (jet 1 w u) ≤ (A * wt p h w) * norm₂ (Ω * jet 1 w u) := by
    refine (norm₂_mono ht (ht.left hΩ) ?_).trans
      (le_mul_of_one_le_left (norm₂_nonneg _) (hcap.lower w hw'))
    intro x
    rw [Pi.mul_apply, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) ((h₁ x).trans (le_abs_self _))
  have hh := pow_le_pow_left₀ (norm₂_nonneg _) hle 2
  simpa only [mul_pow, norm₂_sq, weightedArea, mul_assoc] using hh

theorem ray_jet (hcap : Caps m p h A) (hu : ContDiff ℝ n u)
    (hs : HasCompactSupport u) (hm : m ≤ n) (hΩ : Continuous Ω)
    (hw : w.length + 2 ≤ m) (x : Point) (hB : 0 ≤ B)
    (hx : ∀ y : Point, |x.1| ≤ |y.1| → B ≤ Ω y) :
    B * |jet 1 w u x| ≤ 2 * (A * size m Ω u p h) := by
  have ht := jet_test hu hs (w := w) (by omega)
  have hd : ContDiff ℝ 2 (jet 1 w u) := by
    simpa using jet_reg hu (w := w) (m := 2) (by omega)
  refine point_bound ht hd hΩ x.1 x.2 hB
    (fun r hr s => hx (r,s) (outward_abs hr))
    (mul_nonneg hcap.pos.le (size_nonneg _ _ _ _ _))
    (weighted_jet hcap hu hm (w := w) (by omega)) ?_ ?_
  · intro i
    exact weighted_jet hcap hu hm (w := i::w) (by simp; omega)
  exact weighted_jet hcap hu hm (w := true::false::w) (by simp only [List.length_cons]; omega)

theorem jet_sup (hcap : Caps m p h A) (hu : ContDiff ℝ n u)
    (hs : HasCompactSupport u) (hm : m ≤ n) (hΩ : Continuous Ω)
    (h₁ : ∀ x, 1 ≤ Ω x) (hw : w.length + 2 ≤ m) (x : Point) :
    |jet 1 w u x| ≤ 2 * (A * size m Ω u p h) := by
  simpa only [one_mul] using ray_jet hcap hu hs hm hΩ hw x zero_le_one (fun y _ => h₁ y)

end GsqgSingular.EarlyEnergy
