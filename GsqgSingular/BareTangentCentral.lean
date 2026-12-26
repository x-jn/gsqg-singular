/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentBack
public import GsqgSingular.BareTangentResult

@[expose] public section

/-!
# The exact central plateau

The terminal point need not be the centre of the strip. Backwards
motion keeps it on the image of an open initial plateau. The argument
therefore applies to the full nonlinear expansion, with no error term.
-/

noncomputable section
open Set
open scoped Real
namespace GsqgSingular.BareTangent
open TorusFlow
open MovingFrame (Frame Mat shear)
open Band (Bump)

variable {T S a B D η r w e q : ℝ} {M : ℝ → Mat} {U : Velocity} {K : Parameters}
variable {m : ℕ} {φ : ℝ → ℝ} {A : Set Point} {P : Path}

def prefixFrame (F : Frame S M) (hT : T ≤ S) : Frame T M where
  g := F.g
  e := F.e
  g_zero := F.g_zero
  e_zero := F.e_zero
  positive := fun s ht => F.positive s (Icc_subset_Icc_right hT ht)
  unit := fun s ht => F.unit s (Icc_subset_Icc_right hT ht)
  trace := fun s ht => F.trace s (Icc_subset_Icc_right hT ht)
  dg := fun s ht => (F.dg s (Icc_subset_Icc_right hT ht)).mono (Icc_subset_Icc_right hT)
  de := fun s ht => (F.de s (Icc_subset_Icc_right hT ht)).mono (Icc_subset_Icc_right hT)

def central (w r : ℝ) : Set Point :=
  {z | |z.1| < (3/5)*(w*r) ∧ |z.2| < (4/5)*w}

theorem central_open (w r : ℝ) : IsOpen (central w r) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

theorem central_seed (hφ : Bump e φ) (he : e ≤ 1/10)
    (hw : 0 < w) (hr : 2 ≤ r) (hs : w*r ≤ 1) :
    ∀ z ∈ central w r, seed φ w r z = 1 := by
  intro z hz
  obtain ⟨hx,hy⟩ := hz
  have hw' : w ≤ 1 := (le_mul_of_one_le_right hw.le (by linarith : 1 ≤ r)).trans hs
  have hx' : |z.1| ≤ π := by linarith [Real.pi_gt_three]
  have hy' : |z.2| ≤ π := by linarith [Real.pi_gt_three]
  have hz' : z ∈ cell :=
    ⟨⟨(abs_le.mp hx').1,(abs_le.mp hy').1⟩,⟨(abs_le.mp hx').2,(abs_le.mp hy').2⟩⟩
  exact seed_plateau hφ he hw hr hs hz' hx.le
    (hy.le.trans (mul_le_mul_of_nonneg_right (by linarith) hw.le))

theorem back_to_central (F : Frame S M) (u : Regular T U) (hT : T ≤ S)
    (hw : 0 < w) (hr : 2 ≤ r)
    (hg : ∀ a ∈ Icc 0 T, ∀ s ∈ Icc a T, F.g a ≤ 2*F.g s)
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hsmall : η*T ≤ 1/10)
    (hroom : 16*D + 4*(B+η)*T ≤ r/2)
    (hshear : ∀ s ∈ Icc 0 T, |shear (M s) (F.e s)| ≤ B)
    (he : ∀ s ∈ Icc 0 T, ∀ z, ‖z‖ ≤ r → ‖F.residual w U s z‖ ≤ η)
    (t : Icc 0 T) (x : Point) (hx : |x.1| ≤ 4*D) (hy : |x.2| ≤ 1/2) :
    F.A w t x ∈ transported u (central w r) t := by
  let z := tracePath u t (F.A w t x)
  let X := fun s => F.B w s (z s)
  have hs : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hT
  have hx' : X t = x := by
    unfold X z
    rw [trace_start,F.B_A hw (hs t.property)]
  have hp : StripPath F U w T X :=
    fun _ h => (prefixFrame F hT).trajectory u.positive hw (trace_solves u t (F.A w t x)) h
  have hm := hp.stay hT t.property (by linarith : 1 ≤ r)
    (fun a ha s hs' => hg a (Icc_subset_Icc_right t.property.2 ha) s
      (Icc_subset_Icc_right t.property.2 hs')) hB hη hsmall hroom hshear he
    (by rwa [hx']) (by rwa [hx']) 0 (left_mem_Icc.mpr t.property.1)
  have h₀ : 0 ∈ Icc (0:ℝ) S := hs (left_mem_Icc.mpr u.positive.le)
  have hzero : w • X 0 = z 0 := (F.A_zero w (X 0)).symm.trans (F.A_B hw h₀ _)
  rw [transported_mem]
  change z 0 ∈ central w r
  rw [← hzero]
  simp only [central,mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,
    abs_of_pos hw]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hm.1 hw.le,
      mul_pos hw (by linarith : 0 < r)]
  · nlinarith only [hw,mul_le_mul_of_nonneg_left hm.2 hw.le]

theorem bareEstimate.central_plateau {u : Regular T U}
    (hp : bareEstimate K u a q m (seed φ w r) A P)
    (hφ : Bump e φ) (he : e ≤ 1/10)
    (F : Frame S M) (hT : T ≤ S) (hw : 0 < w) (hr : 2 ≤ r) (hs : w*r ≤ 1)
    (hg : ∀ a ∈ Icc 0 T, ∀ s ∈ Icc a T, F.g a ≤ 2*F.g s)
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hsmall : η*T ≤ 1/10)
    (hroom : 16*D + 4*(B+η)*T ≤ r/2)
    (hshear : ∀ s ∈ Icc 0 T, |shear (M s) (F.e s)| ≤ B)
    (hext : ∀ s ∈ Icc 0 T, ∀ z, ‖z‖ ≤ r → ‖F.residual w U s z‖ ≤ η)
    (t : Icc 0 T) (x : Point) (hx : |x.1| ≤ 4*D) (hy : |x.2| ≤ 1/2) :
    F.pull w P t x = 1 :=
  hp.2.2.2.2.1 _ (central_open w r) _ (central_seed hφ he hw hr hs)
    t _ (back_to_central F u hT hw hr hg hB hη hsmall hroom hshear hext t x hx hy)

end GsqgSingular.BareTangent
