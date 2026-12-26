/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentResult
public import GsqgSingular.OldFieldRows
public import GsqgSingular.OldFieldLift
public import GsqgSingular.RecoveryEnergyRectangles
public import GsqgSingular.TrialWidthsOld

@[expose] public section

/-!
# Distance to all older plateau complements

Both the moved bare support and the added wave have a margin of one
tenth of the older width, measured in physical Euclidean distance.
For the first row the margin uses the fundamental period.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.BareTangent

open TorusFlow Scales LayerScale FrameChain TrialWidths
open MovingFrame (dot transpose)
open OldField (tube reach rectangle rectangle_mono rectangle_small rectangle_radius)
open RecoveryEnergy (span horizontal region coord)
open TrialUpdate (axis axis_unit)

variable {α b first c C R t : ℝ} {y : ℕ → Stage b} {M n i j : ℕ}
variable {V W : Set Point} {x : Point}

def clearance (α first : ℝ) (y : ℕ → Stage b) (t : ℝ) (i : ℕ) (V : Set Point) : Prop :=
  ∀ j < i+1, ∀ x ∈ V, ∀ z ∉ region α first y t j,
    span y first t j / 10 ≤ PV.radius (z-x)

theorem clearance.mono (h : clearance α first y t i V) (hW : W ⊆ V) :
    clearance α first y t i W := fun j hj x hx => h j hj x (hW hx)

theorem clearance.union (h : clearance α first y t i V) (hW : clearance α first y t i W) :
    clearance α first y t i (V ∪ W) := by
  rintro j hj x (hx|hx)
  · exact h j hj x hx
  · exact hW j hj x hx

theorem inside_region (ht : t ∈ Icc 0 (T b)) (hδ : 0 < span y first t j)
    (k : Mode) (hx : x-lattice k ∈ rectangle (axis y j t)
      (span y first t j * horizontal α b first j - span y first t j/4)
      (span y first t j/4))
    (z : Point) (hz : PV.radius (z-x) ≤ span y first t j / 10) :
    z ∈ region α first y t j := by
  have hm := OldField.rectangle_add (rectangle_small (axis_unit y j ht) hz hz) hx
  rw [sub_add_sub_cancel] at hm
  refine ⟨k,?_⟩
  have helem : ∀ (a : ℝ) (A : MovingFrame.Mat) (x : Point), (a • A) x = a • A x :=
    fun _ _ _ => rfl
  simp only [coord,helem,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hδ),inv_mul_lt_iff₀ hδ]
  exact ⟨by linarith only [hδ,hm.1],by linarith only [hδ,hm.2]⟩

theorem inner_rectangle (hf : 0 < first) (hf' : first ≤ 1)
    (hg : Growth b c C n (lengths y)) (hs : Separated b first n (lengths y))
    (hR : 1 ≤ R) (hr : OldField.Room α b R M)
    (hi : i ≤ n) (ht : t ∈ Icc 0 (T b))
    (hx : x ∈ tube first R y M i t) (hx' : ‖x‖ ≤ 1) (hj : j ≤ i) :
    x ∈ rectangle (axis y j t)
      (span y first t j * horizontal α b first j - span y first t j/4)
      (span y first t j/4) := by
  let δ := span y first t
  have hδ : 0 < δ i := hg.width hf hi ht
  have hδ' : 0 < δ j := hg.width hf (hj.trans hi) ht
  have hreach := OldField.reach_one hR b M i
  have hu := axis_unit y i ht
  change x ∈ rectangle (axis y i t) (δ i * reach b R M i) (δ i/4) at hx
  have hbig : x ∈ rectangle (axis y j t)
      (δ j * OldField.available α b R j - δ j/4) (δ j/4) := by
    rcases hj.eq_or_lt with hji|hlt
    · subst j
      exact rectangle_mono
        (by linarith only [mul_le_mul_of_nonneg_left (hr.1 i) hδ.le]) le_rfl hx
    · have hrad := rectangle_radius hu hx
        (show δ i/4 ≤ δ i*reach b R M i by nlinarith only [hδ,hreach])
      have hsep := hr.separated hg hs hf hi ht j hlt
      have hh := mul_le_mul_of_nonneg_left (hr.available_half hR j) hδ'.le
      change 8 * reach b R M i * δ i ≤ δ j at hsep
      change PV.radius x ≤ 2 * (δ i * reach b R M i) at hrad
      apply rectangle_small (axis_unit y j ht) <;> linarith only [hrad,hsep,hh]
  cases j with
  | succ k => exact hbig
  | zero =>
    refine ⟨?_,hbig.2⟩
    have hdx : PV.radius x ≤ 2 := by
      linarith only [PV.Convolution.radius_le_twice x,hx']
    have hx₁ := (rectangle_small (axis_unit y 0 ht) hdx hdx).1
    change _ ≤ first*((π+1)/first) - first/4
    rw [mul_div_cancel₀ _ hf.ne']
    linarith only [hx₁,hf',pi_gt_three]

theorem tube_clearance (hf : 0 < first) (hf' : first ≤ 1)
    (hg : Growth b c C n (lengths y)) (hs : Separated b first n (lengths y))
    (hR : 1 ≤ R) (hr : OldField.Room α b R M)
    (hi : i ≤ n) (ht : t ∈ Icc 0 (T b)) :
    clearance α first y t i (copies (tube first R y M i t ∩ Metric.closedBall 0 1)) := by
  rintro j hj x ⟨k,hx,hz⟩ z h
  have hji := Nat.le_of_lt_succ hj
  have hx' := inner_rectangle hf hf' hg hs hR hr hi ht hx (mem_closedBall_zero_iff.mp hz) hji
  exact le_of_not_gt fun hh => h (inside_region ht (hg.width hf (hji.trans hi) ht) k hx' z hh.le)

theorem packet_tube {D : ℝ} (hf : 0 < first) (hf' : first ≤ 1)
    (hg : Growth b c C n (lengths y)) (hs : Separated b first n (lengths y))
    (hR : 1 ≤ R) (hi : i ≤ n) (ht : t ∈ Icc 0 (T b)) (hD : 0 ≤ D)
    (hfit : 4 * span y first t (i+1) * (D*Q b (i+1)^1000) ≤ span y first t i/4) :
    copies (Metric.closedBall 0 (2*span y first t (i+1)*D)) ⊆
      copies (tube first R y M i t ∩ Metric.closedBall 0 1) := by
  rintro x ⟨k,hx⟩
  have hδ : 0 < span y first t (i+1) := TrialWidths.positive hg hf (Nat.succ_le_succ hi) ht
  have hd : 0 < span y first t i := hg.width hf hi ht
  have hfirst : span y first t i ≤ first :=
    hs.le hg hf (by omega : i ≤ n+1) (Nat.zero_le _) ht
  have hD' : D ≤ D*Q b (i+1)^1000 :=
    le_mul_of_one_le_right hD (one_le_pow₀ (one_le_Q _ _))
  have hrad : PV.radius (x-lattice k) ≤ span y first t i/4 := by
    linarith only [hfit,mul_le_mul_of_nonneg_left hD' hδ.le,
      PV.Convolution.radius_le_twice (x-lattice k),mem_closedBall_zero_iff.mp hx]
  have hreach : span y first t i ≤ span y first t i * reach b R M i :=
    le_mul_of_one_le_right hd.le (OldField.reach_one hR b M i)
  have h₁ : PV.radius (x-lattice k) ≤ span y first t i * reach b R M i := by
    linarith only [hreach,hrad,hd]
  exact ⟨k,rectangle_small (axis_unit y i ht) h₁ hrad,mem_closedBall_zero_iff.mpr
    ((PV.norm_le_radius _).trans (by linarith only [hrad,hfirst,hf']))⟩

theorem eventually_clearance (ha : 1 < α) (hu : α < 2) (floor C : ℝ) (M : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first → first ≤ 1 → L b 0 ^ (-floor) ≤ first ^ α →
      ∀ (n : ℕ) (y : ℕ → Stage b) {c R : ℝ},
      Growth b c C n (lengths y) → 1 ≤ R → ∀ i ≤ n, ∀ t ∈ Icc 0 (T b),
      let D := exp (α/100 * √(L b i))
      2 * span y first t (i+1) * D < 1 ∧
      clearance α first y t i (copies (tube first R y M i t ∩ Metric.closedBall 0 1)) ∧
      clearance α first y t i (copies (Metric.closedBall 0 (2*span y first t (i+1)*D))) := by
  filter_upwards [eventually_width (zero_lt_one.trans ha) floor C,
    eventually_fits ha hu,OldField.eventually_room ha hu M] with b hw hfits hroom
  intro first hf hf' hfloor n y c R hg hR i hi t ht D
  have hs := hw first hf hfloor hg
  have hc := tube_clearance hf hf' hg hs hR (hroom R) hi ht
  have hfit : 4 * span y first t (i+1) * (D*Q b (i+1)^1000) ≤ span y first t i/4 :=
    (hfits hf hg hs i hi t ht).1
  have hδ : 0 < span y first t (i+1) := TrialWidths.positive hg hf (Nat.succ_le_succ hi) ht
  have hδ' : span y first t i ≤ first :=
    hs.le hg hf (by omega : i ≤ n+1) (Nat.zero_le _) ht
  have hD : D ≤ D*Q b (i+1)^1000 :=
    le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ (one_le_Q _ _))
  refine ⟨?_,hc,hc.mono (packet_tube hf hf' hg hs hR hi ht (exp_pos _).le hfit)⟩
  linarith only [mul_le_mul_of_nonneg_left hD hδ.le,hfit,hδ',hf']

theorem bareEstimate.clearance {S a q : ℝ} {m : ℕ} {K : Parameters}
    {U : Velocity} {u : Regular S U} {f : Field} {P : Path}
    (hp : bareEstimate K u a q m f (copies V) P)
    (s : Icc 0 S) (hs : transported u V s ⊆ W)
    (hc : clearance α first y s i (copies W)) :
    clearance α first y s i (tsupport (P s)) := by
  apply hc.mono
  intro x hx
  obtain ⟨k,hk⟩ := (OldField.transported_copies (S := V) u s x).mp
    ((hp.2.2.2.2.2 s).2.2.1 hx)
  exact ⟨k,hs hk⟩

end GsqgSingular.BareTangent
