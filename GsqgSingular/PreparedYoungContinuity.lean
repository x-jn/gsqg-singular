/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungVariation
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-!
# Uniform continuity of the moving exterior modes

The norm takes the supremum in time and height separately for each
harmonic. At fixed scales a finite price controls each individual
harmonic. A uniform summable majorant then permits passage to the
complete lattice, even if the time interval has been reparametrized.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology

namespace GsqgSingular.PreparedYoung
open PeriodicYoung (target)
open PacketBudget (multiplier)
open Horizontal.Capped (Grid)

variable {α d R K ρ lo M ε a a' b b' : ℝ} {f g : Field} {Y : ℂ}

def DataBound (R lo ρ M : ℝ) (f : Field) (a b : ℝ) : Prop :=
  Integrable f ∧ confined R f ∧ size f ≤ M ∧ lo ≤ a ∧ 16*ρ ≤ a ∧ a ≤ M ∧ b ∈ Icc 0 M

def Close (ε : ℝ) (f g : Field) (a a' b b' : ℝ) : Prop :=
  size (f-g) ≤ ε ∧ |a-a'| ≤ ε ∧ |b-b'| ≤ ε

def gap (α d K ρ : ℝ) (G : Grid) (m : ℕ) (f g : Field) (a a' b b' : ℝ)
    (n : ℤ) (Y : ℂ) :=
  multiplier m K ρ (G.freq n) *
    ∑ i ∈ Finset.range (m+1),
      ‖iteratedDeriv i (coeff α d (mesh G a) b f n) Y -
        iteratedDeriv i (coeff α d (mesh G a') b' g n) Y‖

theorem gap_nonneg (α d K ρ : ℝ) (G : Grid) (m : ℕ) (f g : Field)
    (a a' b b' : ℝ) (n : ℤ) (Y : ℂ) : 0 ≤ gap α d K ρ G m f g a a' b b' n Y := by
  unfold gap multiplier
  positivity

theorem mesh_le (G : Grid) (ha : 0 ≤ a) : mesh G a ≤ a :=
  div_le_self ha (by exact_mod_cast (show 1 ≤ G.N from G.positive))

theorem mesh_dist (G : Grid) (a a' : ℝ) : |mesh G a - mesh G a'| ≤ |a-a'| := by
  rw [mesh,mesh,← sub_div,abs_div,abs_of_pos (grid_pos _)]
  exact mesh_le G (abs_nonneg _)

theorem gap_triangle (α d K ρ : ℝ) (G : Grid) (m : ℕ) (f g : Field)
    (a a' : ℝ) (hb : 0 ≤ b) (hb' : 0 ≤ b') (n : ℤ) (Y : ℂ) :
    gap α d K ρ G m f g a a' b b' n Y ≤
      value α d K ρ G m f a b n Y + value α d K ρ G m g a' b' n Y := by
  rw [gap,value,value,mul_assoc,mul_assoc,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold multiplier; positivity)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (norm_sub_le _ _).trans_eq (by
    rw [coeff_deriv,coeff_deriv,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hb, Real.norm_of_nonneg hb'])

theorem data_value (ha : 1 < α) (hb : α < 2) (hd : 1 ≤ d) (hl : 0 < lo)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hc : 4*ρ^2*K ≤ c₀^2*d*lo)
    (hf : DataBound R lo ρ M f a b) (G : Grid) (m : ℕ) (n : ℤ) (hy : Y ∈ target) :
    value α d K ρ G m f a b n Y ≤ M^3 * costFactor α lo m * ray G lo m n := by
  obtain ⟨hi,_,hs,hu,hr,hv,hp⟩ := hf
  refine weighted_mode ha hb hd hl hρ hK hc hi hu hr hp.1 ?_ G m n hy
  have hm := (hl.trans_le hu).le.trans hv
  have hx := mul_le_mul hp.2 hs (size_nonneg _) hm
  simpa only [pow_succ,pow_zero,one_mul] using
    mul_le_mul hx hv (hl.trans_le hu).le (mul_nonneg hm hm)

def majorPrice (α lo M : ℝ) (G : Grid) (m : ℕ) (n : ℤ) :=
  2 * (M^3 * costFactor α lo m) * ray G lo m n

theorem gap_bound (ha : 1 < α) (hb : α < 2) (hd : 1 ≤ d) (hl : 0 < lo)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hc : 4*ρ^2*K ≤ c₀^2*d*lo)
    (hf : DataBound R lo ρ M f a b) (hg : DataBound R lo ρ M g a' b')
    (G : Grid) (m : ℕ) (n : ℤ) (hy : Y ∈ target) :
    gap α d K ρ G m f g a a' b b' n Y ≤ majorPrice α lo M G m n := by
  have hp : 0 ≤ b := hf.2.2.2.2.2.2.1
  have hp' : 0 ≤ b' := hg.2.2.2.2.2.2.1
  refine (gap_triangle α d K ρ G m f g a a' hp hp' n Y).trans ?_
  exact (add_le_add (data_value ha hb hd hl hρ hK hc hf G m n hy)
    (data_value ha hb hd hl hρ hK hc hg G m n hy)).trans_eq (by rw [majorPrice]; ring)

def fixedPrice (α d R K ρ M : ℝ) (G : Grid) (m : ℕ) (n : ℤ) :=
  multiplier m K ρ (G.freq n) * variation α d R M n * jets m

theorem gap_small (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hl : 0 < lo)
    (hR : 0 ≤ R) (hf : DataBound R lo ρ M f a b) (hg : DataBound R lo ρ M g a' b')
    (he : Close ε f g a a' b b') (G : Grid) (m : ℕ) (n : ℤ) (hy : Y ∈ target) :
    gap α d K ρ G m f g a a' b b' n Y ≤ ε * fixedPrice α d R K ρ M G m n := by
  obtain ⟨hi,_,_,hu,_,hv,hp⟩ := hf
  obtain ⟨hj,hc,hs,_,_,_,hq⟩ := hg
  have hx : mesh G a ∈ Icc 0 M :=
    ⟨(mesh_pos G (hl.trans_le hu)).le,(mesh_le G (hl.trans_le hu).le).trans hv⟩
  have hdif (Z : ℂ) (hz : Z ∈ PeriodicYoung.domain) :=
    coeff_dist ha hb hd hR hi hj hc hx hp hq hs he.1
      ((mesh_dist G a a').trans he.2.1) he.2.2 n hz
  rw [gap,fixedPrice,show ε * (multiplier m K ρ (G.freq n) * variation α d R M n * jets m) =
    multiplier m K ρ (G.freq n) * (ε * variation α d R M n * jets m) by ring,
    jets]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold multiplier; positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact tube_difference (coeff_holomorphic ha hb d _ _ hi n)
    (coeff_holomorphic ha hb d _ _ hj n) hdif i hy

variable {T X : Type*} [Nonempty T] {F H : T → Field} {lam lam' u u' : T → ℝ}

def difference (α d K ρ : ℝ) (G : Grid) (m : ℕ)
    (F H : T → Field) (lam lam' u u' : T → ℝ) (n : ℤ) (p : T × target) :=
  gap α d K ρ G m (F p.1) (H p.1) (lam p.1) (lam' p.1) (u p.1) (u' p.1) n p.2

def distance (α d K ρ : ℝ) (G : Grid) (m : ℕ)
    (F H : T → Field) (lam lam' u u' : T → ℝ) (n : ℤ) :=
  ⨆ p, difference α d K ρ G m F H lam lam' u u' n p

theorem distance_bound (ha : 1 < α) (hb : α < 2) (hd : 1 ≤ d) (hl : 0 < lo)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hc : 4*ρ^2*K ≤ c₀^2*d*lo)
    (hf : ∀ t, DataBound R lo ρ M (F t) (lam t) (u t))
    (hg : ∀ t, DataBound R lo ρ M (H t) (lam' t) (u' t))
    (G : Grid) (m : ℕ) (n : ℤ) :
    BddAbove (Set.range (difference α d K ρ G m F H lam lam' u u' n)) ∧
      distance α d K ρ G m F H lam lam' u u' n ∈ Icc 0 (majorPrice α lo M G m n) := by
  let _ := target_nonempty
  have hh (p : T × target) : difference α d K ρ G m F H lam lam' u u' n p ≤
      majorPrice α lo M G m n :=
    gap_bound ha hb hd hl hρ hK hc (hf p.1) (hg p.1) G m n p.2.property
  have h : BddAbove (Set.range (difference α d K ρ G m F H lam lam' u u' n)) :=
    ⟨_,by rintro _ ⟨p,rfl⟩; exact hh p⟩
  let p : T × target := Classical.arbitrary _
  exact ⟨h,(gap_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans (le_ciSup h p),ciSup_le hh⟩

theorem distance_summable (ha : 1 < α) (hb : α < 2) (hd : 1 ≤ d) (hl : 0 < lo)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hc : 4*ρ^2*K ≤ c₀^2*d*lo)
    (hf : ∀ t, DataBound R lo ρ M (F t) (lam t) (u t))
    (hg : ∀ t, DataBound R lo ρ M (H t) (lam' t) (u' t))
    (G : Grid) (m : ℕ) :
    Summable (distance α d K ρ G m F H lam lam' u u') := by
  have h := distance_bound ha hb hd hl hρ hK hc hf hg G m
  exact Summable.of_nonneg_of_le (fun n => (h n).2.1) (fun n => (h n).2.2)
    ((ray_sum G hl m).1.mul_left _)

theorem distance_tendsto {p : Filter X} {f : X → T → Field} {a b : X → T → ℝ}
    (ha : 1 < α) (hb : α < 2) (hd : 1 ≤ d) (hl : 0 < lo) (hR : 0 ≤ R)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hc : 4*ρ^2*K ≤ c₀^2*d*lo)
    (hf : ∀ x t, DataBound R lo ρ M (f x t) (a x t) (b x t))
    (hg : ∀ t, DataBound R lo ρ M (H t) (lam' t) (u' t))
    (he : ∀ ε, 0 < ε → ∀ᶠ x in p, ∀ t, Close ε (f x t) (H t)
      (a x t) (lam' t) (b x t) (u' t))
    (G : Grid) (m : ℕ) :
    Tendsto (fun x => ∑' n, distance α d K ρ G m (f x) H (a x) lam' (b x) u' n)
      p (𝓝 0) := by
  let _ := target_nonempty
  let D (x : X) := distance α d K ρ G m (f x) H (a x) lam' (b x) u'
  have hu (x : X) (n : ℤ) : D x n ∈ Icc 0 (majorPrice α lo M G m n) :=
    (distance_bound ha hb hd hl hρ hK hc (hf x) hg G m n).2
  have h₁ (n : ℤ) : Tendsto (fun x => D x n) p (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let C := fixedPrice α d R K ρ M G m n
    have hp : 0 < |C| + 1 := by positivity
    let ε := δ / (|C|+1)
    have hε : 0 < ε := by unfold ε; positivity
    filter_upwards [he ε hε] with x hx
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hu x n).1]
    have hsmall : D x n ≤ ε * C :=
      ciSup_le fun w : T × target =>
        gap_small ha hb (zero_lt_one.trans_le hd) hl hR (hf x w.1) (hg w.1)
          (hx w.1) G m n w.2.property
    refine hsmall.trans_lt ?_
    exact (mul_lt_mul_of_pos_left (by linarith [le_abs_self C] : C < |C|+1) hε).trans_eq
      (div_mul_cancel₀ δ hp.ne')
  have h₂ : Summable (majorPrice α lo M G m) :=
    (ray_sum G hl m).1.mul_left (2 * (M^3 * costFactor α lo m))
  have h₃ : ∀ᶠ x in p, ∀ n, ‖D x n‖ ≤ majorPrice α lo M G m n :=
    Eventually.of_forall fun x n =>
      (Real.norm_of_nonneg (hu x n).1).le.trans (hu x n).2
  simpa only [tsum_zero] using
    (tendsto_tsum_of_dominated_convergence (f:=D) (g:=fun _ => 0) h₂ h₁ h₃)

end GsqgSingular.PreparedYoung
