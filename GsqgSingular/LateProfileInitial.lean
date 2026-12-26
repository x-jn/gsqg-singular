/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileSlab
public import GsqgSingular.LateProfileCutoff

@[expose] public section

/-!
# Initial trace after all moving-strip corrections

The slow graph cancels before differentiating. The leading primitive
and each correction are estimated one horizontal derivative higher,
while the higher carrier terms enter via their localized derivative.
-/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.LateProfile.Initial
open GraphLevel GraphLevel.Estimates Primitive

variable {e t l B A : ℝ} {m N : ℕ}
    {b : Event → ℝ} {u v : ℕ → Event → ℝ} {η : ℕ → ℝ → ℝ}
    {F R R' : Field}

def remaining (N : ℕ) (t : ℝ) (η : ℕ → ℝ → ℝ) (F : Field) (v : ℕ → Event → ℝ) : Field :=
  (fun z : Point => η 0 z.1 * F z) +
    ∑ i ∈ Finset.range N, (fun z : Point => η (i+1) z.1 * slice (v i) t z)

def cost (m : ℕ) (B : ℝ) := 1 + 3 * (2^(m+1) * B)

theorem remaining_bound (he : 0 < e) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hη : ∀ i ≤ N, Bounded (domain e) (m+1) B (fun z => η i z.1))
    (hF : Bounded (domain e) (m+1) A F)
    (hv : ∀ i < N, Bounded (domain e) (m+1) (A*(1/2:ℝ)^i) (slice (v i) t)) :
    Bounded (domain e) (m+1) (3*(2^(m+1)*B)*A) (remaining N t η F v) := by
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have h₀ := mul_bound hu hB hA (hη 0 (Nat.zero_le _)) hF
  have h (i : ℕ) (hi : i < N) :=
    mul_bound hu hB (by positivity : 0 ≤ A*(1/2:ℝ)^i) (hη (i+1) hi) (hv i hi)
  apply (add_bound hu h₀ (sum_bound hu N h)).enlarge
  rw [← Finset.mul_sum,← Finset.mul_sum]
  have hg := mul_le_mul_of_nonneg_left (geometric N)
    (show 0 ≤ 2^(m+1)*B*A by positivity)
  linarith only [hg]

theorem expanded
    (h₀ : ∀ x, ∀ y ∈ bands e, u 0 ((t,x),y) = η 0 x * F (x,y) + R (x,y))
    (hstep : ∀ i < N, ∀ x, ∀ y ∈ bands e, u (i+1) ((t,x),y) =
      u i ((t,x),y) + η (i+1) x * v i ((t,x),y))
    (x : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    u N ((t,x),y) = remaining N t η F v (x,y) + R (x,y) := by
  induction N with
  | zero => simpa only [remaining,Finset.range_zero,Finset.sum_empty,add_zero] using h₀ x y hy
  | succ n ih =>
    rw [hstep n (Nat.lt_succ_self n) x y hy,ih (fun i h => hstep i (Nat.lt_succ_of_lt h))]
    simp only [remaining,Finset.sum_range_succ,Pi.add_apply,slice]
    ring

theorem horizontal_differentiable (hF : Bounded (domain e) (m+1) A F)
    {y : ℝ} (hy : y ∈ bands e) :
    Differentiable ℝ (fun s => F (s,y)) := by
  have h : ContDiff ℝ (m+1 : ℕ) (fun s => F (s,y)) := contDiffOn_univ.mp
    (hF.reg.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ _ => ⟨trivial,hy⟩))
  exact h.differentiable (by simp)

theorem graph_trace (he : 0 < e) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hη : ∀ i ≤ N, Bounded (domain e) (m+1) B (fun z => η i z.1))
    (hF : Bounded (domain e) (m+1) A F)
    (hv : ∀ i < N, Bounded (domain e) (m+1) (A*(1/2:ℝ)^i) (slice (v i) t))
    (h₀ : ∀ x, ∀ y ∈ bands e, u 0 ((t,x),y) = η 0 x * F (x,y) + R (x,y))
    (hstep : ∀ i < N, ∀ x, ∀ y ∈ bands e, u (i+1) ((t,x),y) =
      u i ((t,x),y) + η (i+1) x * v i ((t,x),y))
    (hR : ∀ x, ∀ y ∈ bands e, HasDerivAt (fun s => R (s,y)) (R' (x,y)) x)
    (hR' : Bounded (domain e) m A R') (b : Event → ℝ) :
    Bounded (domain e) m (cost m B * A) (slice (graph b (u N)) t - slice b t) := by
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have h := remaining_bound he hA hB hη hF hv
  have hd := derivative_bound he h (-1) 1
  rw [neg_mul,one_mul,abs_neg,abs_one,one_mul] at hd
  have ha : 3*(2^(m+1)*B)*A + A = cost m B*A := by unfold cost; ring
  apply ((add_bound hu hd hR').enlarge ha.le).congr
  intro z hz
  have he' : (fun x => u N ((t,x),z.2)) =
      (fun x => remaining N t η F v (x,z.2) + R (x,z.2)) :=
    funext fun x => expanded h₀ hstep x hz.2
  have hd' := ((horizontal_differentiable h hz.2 z.1).hasDerivAt.add
    (hR z.1 z.2 hz.2)).deriv
  change b ((t,z.1),z.2) + deriv (fun x => u N ((t,x),z.2)) z.1 -
    b ((t,z.1),z.2) =
    -(-1:ℝ)*1 * deriv (fun x => remaining N t η F v (x,z.2)) z.1 + R' (z.1,z.2)
  rw [he',add_sub_cancel_left,neg_neg,one_mul,one_mul]
  exact hd'

open Real StripTimes

theorem cost_nonneg (m : ℕ) (hB : 0 ≤ B) : 0 ≤ cost m B := by unfold cost; positivity

/-- The order-dependent exponent includes the horizontal scale change. -/
def exponent (A : ℝ) (m : ℕ) := 1 + A + A*m

theorem physical_budget (he : 0 < e) (hA : 0 ≤ A) (hB : 0 ≤ B) (m : ℕ) :
    ∀ᶠ s : ℝ in atTop, ∀ r l : ℝ, 0 ≤ r → |l| ≤ q s ^ A →
      ∀ Z b : Event → ℝ, ∀ t, Bounded (domain e) m (cost m B * (q s ^ A*r))
        (slice Z t - slice b t) →
      Bounded (domain e) m (q s ^ exponent A m * r) (rescale Z t l - rescale b t l) := by
  filter_upwards [tendsto_q.eventually_ge_atTop (cost m B)] with s hs
  intro r l hr hl Z b t hf
  have hp := Real.rpow_pos_of_pos (q_pos s) A
  have hd := mul_nonneg (cost_nonneg m hB) (mul_nonneg hp.le hr)
  apply (stretch_bound he (Real.one_le_rpow (q_ge_one s) hA) hl hd hf).enlarge
  rw [exponent,Real.rpow_add (q_pos s),Real.rpow_add (q_pos s),Real.rpow_one,
    Real.rpow_mul_natCast (q_pos s).le]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (mul_nonneg hp.le hr)) (pow_nonneg hp.le m)).trans_eq
      (by ring)

end GsqgSingular.LateProfile.Initial
