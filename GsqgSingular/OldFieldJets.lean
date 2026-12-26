/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldSetup

@[expose] public section

/-!
# Derivative estimates from rectangular plateaux

The orientation, width and amplitude of each older layer may differ.
The gradient bound is independent of the number of layers and the
horizontal coordinate within the inner part of each rectangle.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace GsqgSingular.OldField
open MovingFrame Synthesis PV
open PV.Convolution (component plateau_gevrey exteriorVelocity exterior_gevrey
  exterior_smooth radius_smul radius_le_twice)
open Causal.Exterior (ambient box)

variable {α δ d ν ρ H X Y L A B : ℝ} {e x : Point} {U : Point → Point}
  {S : Finset ℕ} {g : ℕ → Field} {f : Field} {r b l : ℕ → ℝ} {u : ℕ → Point}

/-- Half-widths in physical length units. -/
def rectangle (e : Point) (X Y : ℝ) : Set Point :=
  {x | |(transpose e x).1| ≤ X ∧ |(transpose e x).2| ≤ Y}

theorem rectangle_mono {X' Y' : ℝ} (hx : X ≤ X') (hy : Y ≤ Y') :
    rectangle e X Y ⊆ rectangle e X' Y' :=
  fun _ h => ⟨h.1.trans hx,h.2.trans hy⟩

theorem rectangle_small (he : dot e e = 1) (hx : radius x ≤ X) (hy : radius x ≤ Y) :
    x ∈ rectangle e X Y := by
  have h := (norm_le_radius (transpose e x)).trans_eq (radius_transpose he x)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at h
  exact ⟨h.1.trans hx,h.2.trans hy⟩

theorem rectangle_scaled (he : dot e e = 1) (hδ : 0 < δ) (z : Point)
    (hx : |z.1| ≤ X) (hy : |z.2| ≤ Y) :
    (δ • rotation e) z ∈ rectangle e (δ*X) (δ*Y) := by
  simp only [rectangle,mem_ofPred_eq,mat_smul_apply,map_smul,
    transpose_rotation he,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos hδ]
  exact ⟨mul_le_mul_of_nonneg_left hx hδ.le,mul_le_mul_of_nonneg_left hy hδ.le⟩

theorem rectangle_add {z : Point} (hx : x ∈ rectangle e X Y) (hz : z ∈ rectangle e A B) :
    x + z ∈ rectangle e (X+A) (Y+B) := by
  simp only [rectangle,mem_ofPred_eq,map_add,Prod.fst_add,Prod.snd_add]
  exact ⟨(abs_add_le _ _).trans (add_le_add hx.1 hz.1),
    (abs_add_le _ _).trans (add_le_add hx.2 hz.2)⟩

theorem rectangle_ball (he : dot e e = 1) (hδ : 0 < δ)
    (hx : x ∈ rectangle e (L - δ/4) (δ/4))
    (hf : ∀ y ∈ rectangle e L (δ/2), f y = f 0) :
    ∀ y : Point, radius (y-x) ≤ δ/4 → f y = f x := by
  intro y hy
  have hm := rectangle_add hx (rectangle_small he hy hy)
  rw [show x + (y-x) = y by abel,sub_add_cancel,show δ/4 + δ/4 = δ/2 by ring] at hm
  exact (hf y hm).trans (hf x (rectangle_mono (by linarith) (by linarith) hx)).symm

theorem rectangle_scaled_small (he : dot e e = 1) (hδ : 0 < δ)
    {R : ℝ} (hr : 4*δ*R ≤ X) {z : Point} (hz : z ∈ box R) :
    radius ((δ • rotation e) z) ≤ X := by
  rw [mat_smul_apply,radius_smul,radius_rotation he,abs_of_pos hδ]
  have hn := mem_closedBall_zero_iff.mp hz
  exact (mul_le_mul_of_nonneg_left ((radius_le_twice z).trans
    (mul_le_mul_of_nonneg_left hn zero_le_two)) hδ.le).trans ((by ring : δ*(2*(2*R)) = 4*δ*R).le.trans hr)

/-- Actual weighted scalar layers. The half-length l is measured in
physical coordinates. For a horizontally periodic plateau it suffices
to choose a finite l covering the observation region. -/
structure Layers (α ρ H : ℝ) (S : Finset ℕ) (g : ℕ → Field)
    (r b l : ℕ → ℝ) (u : ℕ → Point) : Prop where
  positive : 0 < ρ
  rate : 0 ≤ H
  rates : (∑ j ∈ S, b j) ≤ H
  lower : ∀ j ∈ S, ρ ≤ r j
  unit : ∀ j ∈ S, dot (u j) (u j) = 1
  length : ∀ j ∈ S, r j / 2 ≤ l j
  regular : ∀ j ∈ S, SmoothPeriodic (g j)
  even : ∀ j ∈ S, ∀ y, g j (-y) = g j y
  amplitude : ∀ j ∈ S, ∀ y, |g j y| ≤ b j * (r j)^α
  plateau : ∀ j ∈ S, ∀ y ∈ rectangle (u j) (l j) (r j/2), g j y = g j 0

def interior (S : Finset ℕ) (r l : ℕ → ℝ) (u : ℕ → Point) : Set Point :=
  {x | ∀ j ∈ S, x ∈ rectangle (u j) (l j - r j/4) (r j/4)}

def old (α : ℝ) (S : Finset ℕ) (g : ℕ → Field) : Point → Point :=
  ∑ j ∈ S, velocity α (g j)

theorem Layers.small (h : Layers α ρ H S g r b l u) (hx : radius x ≤ ρ/4) :
    x ∈ interior S r l u := by
  intro j hj
  apply rectangle_small (h.unit j hj) <;> linarith [h.lower j hj,h.length j hj]

theorem Layers.solenoidal (h : Layers α ρ H S g r b l u) (ha : 1 < α) (hb : α < 2) :
    Solenoidal (old α S g) :=
  Solenoidal.sum (fun j hj => solenoidal_velocity ha hb (h.regular j hj) (h.even j hj))

/-- Passing to the operator norm costs no factor in the product norm. -/
theorem vector_bound (hu : ContDiff ℝ ∞ U) (n : ℕ)
    {A B : ℝ} (hA : 0 < A)
    (h : ∀ i, A * ‖iteratedFDeriv ℝ n (fun y => component i (U y)) x‖ ≤ B) :
    A * ‖iteratedFDeriv ℝ n U x‖ ≤ B := by
  have hh := iteratedFDeriv_prodMk (x := x) (i := n) hu.fst.contDiffAt
    hu.snd.contDiffAt (by simp)
  change iteratedFDeriv ℝ n U x = _ at hh
  rw [hh, ContinuousMultilinearMap.opNorm_prod, mul_max_of_nonneg _ _ hA.le]
  exact max_le (h false) (h true)

/-- The sum of the old layers at arbitrary common horizontal positions. -/
theorem old_gevrey (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ H S g r b l u}, Layers α ρ H S g r b l u →
      ∀ {x}, x ∈ interior S r l u → ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
      δ^((n : ℝ)-1) * ‖iteratedFDeriv ℝ n (old α S g) x‖ ≤
        C^(n+1) * (n.factorial:ℝ)^2 * (H * (δ/ρ)^((n:ℝ)-1)) := by
  obtain ⟨C,hC,hg⟩ := plateau_gevrey ha hb
  refine ⟨C,hC,fun {ρ H S g r b l u} h {x} hx n hn δ hδ => ?_⟩
  let K := C^(n+1) * (n.factorial:ℝ)^2
  let p : ℝ := n - 1
  have hρ := h.positive
  have hp : 0 ≤ p := sub_nonneg.mpr (by exact_mod_cast hn)
  have hs (j : ℕ) (hj : j ∈ S) : ContDiffAt ℝ n (velocity α (g j)) x :=
    ((velocity_smooth hb.le (h.regular j hj)).of_le (by simp)).contDiffAt
  have hj (j : ℕ) (hj : j ∈ S) :
      ρ^p * ‖iteratedFDeriv ℝ n (velocity α (g j)) x‖ ≤ K * b j := by
    have hr := hρ.trans_le (h.lower j hj)
    have hz := rectangle_ball (h.unit j hj) hr (hx j hj) (h.plateau j hj)
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hρ.le (h.lower j hj) hp)
      (norm_nonneg _)).trans ?_
    exact vector_bound (velocity_smooth hb.le (h.regular j hj)) n
      (Real.rpow_pos_of_pos hr _) (hg n _ hr _ (h.regular j hj) _ (h.amplitude j hj) x hz)
  have hsum : ρ^p * ‖iteratedFDeriv ℝ n (old α S g) x‖ ≤ K * H := by
    rw [old,iteratedFDeriv_sum_apply hs]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg hρ.le _)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hj).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h.rates (by unfold K; positivity)
  have hr : (δ/ρ)^p * ρ^p = δ^p := by
    rw [Real.div_rpow hδ.le hρ.le,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hρ _).ne']
  change δ^p * _ ≤ K * (H * (δ/ρ)^p)
  rw [← hr,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (δ/ρ)^p)).trans_eq (by ring)

/-- The current and younger layers enter only through an amplitude bound.
The scalar f may be merely measurable. -/
theorem far_gevrey (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ d : ℝ}, 0 < δ → 0 < d → ∀ {e}, dot e e = 1 →
      ∀ {f : Field}, Measurable f → ∀ {ν : ℝ}, (∀ y, |f y| ≤ ν*δ^α) →
      ∀ n : ℕ, ∀ x : Point,
      δ^((n : ℝ)-1) *
        ‖iteratedFDeriv ℝ n (exteriorVelocity α (δ*d) (transpose e) f) x‖ ≤
      C^(n+1) * (n.factorial:ℝ)^2 * ν * d^(1-α-n) := by
  obtain ⟨C,hC,hg⟩ := exterior_gevrey ha hb
  refine ⟨C,hC,fun {δ d} hδ hd {e} he {f} hf {ν} hν n x => ?_⟩
  exact vector_bound (exterior_smooth ha (mul_pos hδ hd) (radius_transpose he) hf hν)
    n (Real.rpow_pos_of_pos hδ _) fun i => hg n δ hδ d hd _ (radius_transpose he) f hf ν hν i x

private theorem ambient_derivative (hc : ContDiff ℝ ∞ U) (w : List Bool) (z : Point)
    (m : ℕ) :
    ‖iteratedFDeriv ℝ m (ambient w U) z‖ ≤ ‖iteratedFDeriv ℝ (m + w.length) U z‖ := by
  induction w generalizing m with
  | nil => simp [ambient]
  | cons i w ih =>
    have hs := (Causal.Exterior.ambient_smooth (hc.contDiffAt (x := z)) w).fderiv_right
      (m := ∞) (by simp)
    have hv : ‖Causal.Exterior.direction i‖ = 1 := by
      cases i <;> simp [Causal.Exterior.direction,Prod.norm_def]
    rw [ambient]
    refine (norm_iteratedFDeriv_clm_apply_const hs (by simp)).trans ?_
    rw [hv,one_mul,norm_iteratedFDeriv_fderiv,List.length_cons,
      show m + (w.length+1) = m+1+w.length by omega]
    exact ih (m+1)

theorem ambient_bound (hc : ContDiff ℝ ∞ U) (w : List Bool) (z : Point) :
    PV.radius (ambient w U z) ≤ 2 * ‖iteratedFDeriv ℝ w.length U z‖ := by
  have h := ambient_derivative hc w z 0
  rw [norm_iteratedFDeriv_zero,zero_add] at h
  exact (radius_le_twice _).trans (mul_le_mul_of_nonneg_left h zero_le_two)

end GsqgSingular.OldField
end
