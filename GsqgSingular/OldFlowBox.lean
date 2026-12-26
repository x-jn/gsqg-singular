/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowPaths

@[expose] public section

/-!
# A rectangular first-exit argument in the late variables

A finite sum of jumps and an integral of the perturbation enter additively.
The first exit can occur on an arc or at a jump. No spatial derivative of
the perturbation is needed.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter

variable {U : Velocity} {k d e f : ℝ → ℝ} {a b u v H V L m : ℝ}
    {X F : ℝ → Point} {x y : Point}

theorem Piece.coordinate (p : Piece U k u v X F d) (proj : Point →L[ℝ] ℝ)
    (hproj : ∀ x, |proj x| ≤ normE x) (hk : ∀ t ∈ Icc u v, k t ≤ L)
    (he : IntervalIntegrable e volume u v)
    (hU : ∀ t ∈ Ioo u v, |proj (U t (X t))| ≤ e t) :
    |proj (X v)| ≤ |proj (X u)| + (∫ r in u..v, e r) + L * ∫ r in u..v, d r := by
  have hc := proj.lipschitzWith.comp_absolutelyContinuousOnInterval p.path
  have hd := he.add (p.density.const_mul L)
  have h₁ := ac_increment p.time hc hd (by
    filter_upwards [p.deriv,p.force,p.nonneg,ae_interior u v] with r h₁ h₂ h₃ hi hr
    rw [(proj.hasFDerivAt.comp_hasDerivAt r (h₁ hr)).deriv,map_add]
    exact (abs_add_le _ _).trans (add_le_add (hU _ (hi hr))
      ((hproj _).trans ((h₂ hr).trans (mul_le_mul_of_nonneg_right (hk _ hr) (h₃ hr))))))
  rw [intervalIntegral.integral_add he (p.density.const_mul L),
    intervalIntegral.integral_const_mul] at h₁
  simp only [Function.comp_apply] at h₁
  linarith only [h₁,abs_sub_abs_le_abs_sub (proj (X v)) (proj (X u))]

structure Budget (e : ℝ → ℝ) (a b : ℝ) : Prop where
  integrable : IntervalIntegrable e volume a b
  nonneg : ∀ t ∈ Icc a b, 0 ≤ e t

theorem Budget.sub (h : Budget e a b) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    IntervalIntegrable e volume u v :=
  h.integrable.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hu,huv.trans hv⟩)
    (Icc_subset_uIcc ⟨hu.trans huv,hv⟩))

theorem Budget.pos (h : Budget e a b) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    0 ≤ ∫ t in u..v, e t := by
  exact intervalIntegral.integral_nonneg huv fun _ ht => h.nonneg _ (Icc_subset_Icc hu hv ht)

theorem Budget.part (h : Budget e a b) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    (∫ t in u..v, e t) ≤ ∫ t in a..b, e t := by
  have hl := h.sub le_rfl hu (huv.trans hv)
  have hm := h.sub hu huv hv
  have hr := h.sub (hu.trans huv) hv le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hl (h.sub hu (huv.trans hv) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals hm hr]
  exact le_add_of_nonneg_of_le (h.pos le_rfl hu (huv.trans hv))
    (le_add_of_nonneg_right (h.pos (hu.trans huv) hv le_rfl))

structure LateZone (U : Velocity) (k e f : ℝ → ℝ) (a b H V L : ℝ) : Prop where
  charge : 0 ≤ L
  small : ∀ t ∈ Icc a b, k t ≤ L
  horizontal : Budget e a b
  vertical : Budget f a b
  bound : ∀ t ∈ Ioo a b, ∀ z : Point, |z.1| < H → |z.2| < V →
    |(U t z).1| ≤ e t ∧ |(U t z).2| ≤ f t

namespace LateZone

variable (h : LateZone U k e f a b H V L)
include h

theorem pre_exit (p : Piece U k u v X F d) (hu : a ≤ u) (hv : v ≤ b)
    (hp : ∀ t ∈ Ico u v, |(X t).1| < H ∧ |(X t).2| < V) :
    |(X v).1| ≤ |(X u).1| + (∫ t in u..v, e t) + L * (∫ t in u..v, d t) ∧
    |(X v).2| ≤ |(X u).2| + (∫ t in u..v, f t) + L * (∫ t in u..v, d t) := by
  have ht (t : ℝ) (hr : t ∈ Ioo u v) :=
    h.bound t ⟨hu.trans_lt hr.1,hr.2.trans_le hv⟩ _
      (hp _ (Ioo_subset_Ico_self hr)).1 (hp _ (Ioo_subset_Ico_self hr)).2
  have hk (t : ℝ) (hr : t ∈ Icc u v) := h.small _ (Icc_subset_Icc hu hv hr)
  exact ⟨p.coordinate (.fst ℝ ℝ ℝ) normE_fst hk (h.horizontal.sub hu p.time hv)
    (fun t hr => (ht t hr).1),p.coordinate (.snd ℝ ℝ ℝ) normE_snd hk
    (h.vertical.sub hu p.time hv) (fun t hr => (ht t hr).2)⟩

theorem propagate (p : Reach U k u x v y m) (hu : a ≤ u) (hv : v ≤ b)
    (h₁ : |x.1| + (∫ t in u..v, e t) + L*m < H)
    (h₂ : |x.2| + (∫ t in u..v, f t) + L*m < V) :
    |y.1| ≤ |x.1| + (∫ t in u..v, e t) + L*m ∧
    |y.2| ≤ |x.2| + (∫ t in u..v, f t) + L*m := by
  induction p with
  | @arc u v X F d p =>
    have hc := p.path.continuousOn
    rw [uIcc_of_le p.time] at hc
    let j t := max (|(X t).1|-H) (|(X t).2|-V)
    have hj : ContinuousOn j (Icc u v) :=
      (hc.fst.abs.sub (continuousOn_const (c := H))).sup (hc.snd.abs.sub (continuousOn_const (c := V)))
    have hj' (r : ℝ) : j r < 0 ↔ |(X r).1| < H ∧ |(X r).2| < V := by
      unfold j
      rw [max_lt_iff,sub_neg,sub_neg]
    have hi : ∀ r ∈ Icc u v, j r < 0 := by
      apply stay hj
      intro r hr hgood
      have hp := p.restrict le_rfl hr.1 hr.2
      obtain ⟨hx,hy⟩ := h.pre_exit hp hu (hr.2.trans hv)
        (fun _ ht => (hj' _).mp (hgood _ ht))
      have hl := mul_le_mul_of_nonneg_left (p.partial hr) h.charge
      have he : Budget e u v := ⟨h.horizontal.sub hu p.time hv,
        fun _ ht => h.horizontal.nonneg _ (Icc_subset_Icc hu hv ht)⟩
      have hf : Budget f u v := ⟨h.vertical.sub hu p.time hv,
        fun _ ht => h.vertical.nonneg _ (Icc_subset_Icc hu hv ht)⟩
      exact (hj' r).mpr ⟨by linarith only [hx,h₁,hl,he.part le_rfl hr.1 hr.2],
        by linarith only [hy,h₂,hl,hf.part le_rfl hr.1 hr.2]⟩
    exact h.pre_exit p hu hv (fun r hr => (hj' _).mp (hi r (Ico_subset_Icc_self hr)))
  | @jump u x y m hm he =>
    have hj := he.trans (mul_le_mul_of_nonneg_right (h.small _ ⟨hu,hv⟩) hm)
    have hx : |y.1-x.1| ≤ L*m := (normE_fst (y-x)).trans hj
    have hy : |y.2-x.2| ≤ L*m := (normE_snd (y-x)).trans hj
    simp only [intervalIntegral.integral_same,add_zero]
    exact ⟨by linarith only [hx,abs_sub_abs_le_abs_sub y.1 x.1],
      by linarith only [hy,abs_sub_abs_le_abs_sub y.2 x.2]⟩
  | @trans u v t x y z m n p q ih₁ ih₂ =>
    have hl := h.horizontal.sub hu p.time (q.time.trans hv)
    have hr := h.horizontal.sub (hu.trans p.time) q.time hv
    have vl := h.vertical.sub hu p.time (q.time.trans hv)
    have vr := h.vertical.sub (hu.trans p.time) q.time hv
    rw [← intervalIntegral.integral_add_adjacent_intervals hl hr] at h₁ ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals vl vr] at h₂ ⊢
    have hn := mul_nonneg h.charge q.nonneg
    obtain ⟨hx,hy⟩ := ih₁ hu (q.time.trans hv)
      (by linarith only [h₁,hn,h.horizontal.pos (hu.trans p.time) q.time hv])
      (by linarith only [h₂,hn,h.vertical.pos (hu.trans p.time) q.time hv])
    obtain ⟨hx',hy'⟩ := ih₂ (hu.trans p.time) hv
      (by linarith only [hx,h₁]) (by linarith only [hy,h₂])
    exact ⟨by linarith only [hx,hx'],by linarith only [hy,hy']⟩

end LateZone
end GsqgSingular.OldFlow
end
