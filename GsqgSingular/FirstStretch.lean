/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/FirstStretch.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Stretch
public import GsqgSingular.FrameExistence
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

/-!
# First-strip initialization in Lemma 6.8(b)

The input is the first matrix in (S₁)(iii) and the allowed continuous perturbation.
Time runs from 0 to T = L⁴⁰. The rescaled variable is s = v-T. The estimates below
use pointwise bounds on the entries and the operator norm for the conclusions.
-/
noncomputable section
namespace GsqgSingular.FirstStretch
open GsqgSingular.MovingFrame GsqgSingular.Stretch Real Filter Set MeasureTheory
open scoped NNReal Topology

set_option maxRecDepth 4096

/-- A Lipschitz function with the quantitative a.e. derivative bound. -/
def Regular {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V) (I : Set ℝ) (D : ℝ) : Prop :=
  (∃ k : ℝ≥0, LipschitzOnWith k f I) ∧
    ∀ᵐ x, x ∈ I → DifferentiableAt ℝ f x ∧ ‖deriv f x‖ ≤ D

theorem Regular.of_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : ℝ → V} {a b D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖f x-f y‖ ≤ D*|x-y|) :
    Regular f (Icc a b) D := by
  have hl : LipschitzOnWith D.toNNReal f (Icc a b) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ hD] using h
  refine ⟨⟨_,hl⟩,?_⟩
  filter_upwards [hl.ae_differentiableWithinAt_of_mem_real,volume.ae_ne a,volume.ae_ne b]
    with x hdiff hxa hxb
  intro hx
  have hn := Icc_mem_nhds (lt_of_le_of_ne hx.1 hxa.symm) (lt_of_le_of_ne hx.2 hxb)
  refine ⟨(hdiff hx).differentiableAt hn, ?_⟩
  simpa only [Real.coe_toNNReal _ hD] using (norm_deriv_le_of_lipschitzOn hn hl)

theorem Regular.bound {f : ℝ → ℝ} {a b D x y : ℝ} (h : Regular f (Icc a b) D)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x-f y| ≤ D*|x-y| := by
  obtain ⟨⟨_,hl⟩,hd⟩ := h
  have hI := uIcc_subset_Icc hy hx
  have hft := (hl.mono hI).absolutelyContinuousOnInterval.integral_deriv_eq_sub
  rw [← Real.norm_eq_abs,← hft]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  filter_upwards [hd] with z hz
  exact fun hz' => (hz (hI (uIoc_subset_uIcc hz'))).2

/-- Uniform bounds on the four real entries. -/
structure Box (M : Mat) (D : ℝ) : Prop where
  a : |(entries M).a| ≤ D
  b : |(entries M).b| ≤ D
  c : |(entries M).c| ≤ D
  d : |(entries M).d| ≤ D

theorem Box.add {M N : Mat} {D E : ℝ} (h : Box M D) (k : Box N E) :
    Box (M+N) (D+E) :=
  ⟨(abs_add_le _ _).trans (add_le_add h.a k.a), (abs_add_le _ _).trans (add_le_add h.b k.b),
   (abs_add_le _ _).trans (add_le_add h.c k.c), (abs_add_le _ _).trans (add_le_add h.d k.d)⟩

theorem Box.mono {M : Mat} {D E : ℝ} (h : Box M D) (k : D ≤ E) :
    Box M E := ⟨h.a.trans k,h.b.trans k,h.c.trans k,h.d.trans k⟩

private theorem component_norm (e : ℝ × ℝ) : |e.1| ≤ ‖e‖ ∧ |e.2| ≤ ‖e‖ := by
  simpa only [Real.norm_eq_abs] using And.intro (norm_fst_le e) (norm_snd_le e)

theorem Box.opNorm {M : Mat} {D : ℝ} (h : Box M D) : ‖M‖ ≤ 2*D := by
  have hD := (abs_nonneg _).trans h.a
  apply M.opNorm_le_bound (by positivity)
  intro e
  have q (x y : ℝ) (h₁ : |x| ≤ D) (h₂ : |y| ≤ D) :
      |e.1*x+e.2*y| ≤ 2*D*‖e‖ := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    linarith only [mul_le_mul (component_norm e).1 h₁ (abs_nonneg _) (norm_nonneg _),
      mul_le_mul (component_norm e).2 h₂ (abs_nonneg _) (norm_nonneg _)]
  rw [FlowJacobian.vector_components M e]
  exact max_le (q _ _ h.a h.b) (q _ _ h.c h.d)

theorem unit_norm {e : ℝ × ℝ} (he : dot e e = 1) : ‖e‖ ≤ 1 := by
  change max |e.1| |e.2| ≤ 1
  unfold dot at he
  exact max_le (abs_le.mpr (by constructor <;> nlinarith [sq_nonneg e.2]))
    (abs_le.mpr (by constructor <;> nlinarith [sq_nonneg e.1]))

theorem unit_J {e : ℝ × ℝ} (he : dot e e = 1) : dot (J e) (J e) = 1 := by
  simp only [dot,J_apply] at *
  linarith

theorem J_norm (e : ℝ × ℝ) : ‖J e‖ = ‖e‖ := by
  change max |-e.2| |e.1| = max |e.1| |e.2|
  rw [abs_neg,max_comm]

theorem dot_bound (u v : ℝ × ℝ) : |dot u v| ≤ 2*‖u‖*‖v‖ := by
  unfold dot
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul (component_norm u).1 (component_norm v).1
    (abs_nonneg _) (norm_nonneg _), mul_le_mul (component_norm u).2 (component_norm v).2
    (abs_nonneg _) (norm_nonneg _)]

theorem dot_matrix (M : Mat) (u v : ℝ × ℝ) :
    |dot u (M v)| ≤ 2*‖M‖*‖u‖*‖v‖ := by
  calc
    _ ≤ 2*‖u‖*‖M v‖ := dot_bound _ _
    _ ≤ 2*‖u‖*(‖M‖*‖v‖) := mul_le_mul_of_nonneg_left (M.le_opNorm v) (by positivity)
    _ = _ := by ring

theorem shear_change (M : Mat) {u v : ℝ × ℝ} (hu : dot u u = 1) (hv : dot v v = 1) :
    |MovingFrame.shear M u - MovingFrame.shear M v| ≤ 8*‖M‖*‖u-v‖ := by
  have he : MovingFrame.shear M u - MovingFrame.shear M v =
      (dot (u-v) (M (J u)) + dot v (M (J (u-v)))) +
      (dot (J (u-v)) (M u) + dot (J v) (M (u-v))) := by
    simp only [MovingFrame.shear,omega,map_sub,dot,Prod.fst_sub,Prod.snd_sub]
    ring
  have h₁ := dot_matrix M (u-v) (J u)
  have h₂ := dot_matrix M v (J (u-v))
  have h₃ := dot_matrix M (J (u-v)) u
  have h₄ := dot_matrix M (J v) (u-v)
  rw [J_norm] at h₁ h₂ h₃ h₄
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
  have hu' := mul_le_of_le_one_right (show 0 ≤ 2*‖M‖*‖u-v‖ by positivity) (unit_norm hu)
  have hv' := mul_le_of_le_one_right (show 0 ≤ 2*‖M‖*‖u-v‖ by positivity) (unit_norm hv)
  linarith only [hu',hv',h₁,h₂,h₃,h₄]

theorem shear_lip {M N : Mat} {u v : ℝ × ℝ} (hu : dot u u = 1) (hv : dot v v = 1)
    {D : ℝ} (hMN : Box (M-N) D) :
    |MovingFrame.shear M u - MovingFrame.shear N v| ≤ 4*D+8*‖N‖*‖u-v‖ := by
  have he : MovingFrame.shear M u - MovingFrame.shear N v = MovingFrame.shear (M-N) u +
      (MovingFrame.shear N u - MovingFrame.shear N v) := by
    simp only [MovingFrame.shear,omega,dot,show ∀ z, (M-N) z = M z - N z from fun _ => rfl,
      Prod.fst_sub,Prod.snd_sub]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add
    (shear_bound _ hu hMN.a hMN.b hMN.c hMN.d) (shear_change _ hu hv))

/-- The Euclidean angular speed. On the first strip the entry in the
second row and first column is small, as are the two diagonal entries.
The large upper-right entry is multiplied by the square of the slope. -/
theorem omega_bound {N : Mat} {u : ℝ × ℝ} (hu : dot u u = 1)
    {D E Z : ℝ} (hd : |(entries N).d| ≤ D) (ha : |(entries N).a| ≤ D)
    (hc : |(entries N).c| ≤ D) (hb : |(entries N).b| ≤ E) (hz : |u.2| ≤ Z) :
    |omega N u| ≤ 3*D+E*Z^2 := by
  have h₁ := (component_norm u).1.trans (unit_norm hu)
  have h₂ := (component_norm u).2.trans (unit_norm hu)
  have he : omega N u =
      ((entries N).c * u.1^2 + ((entries N).d-(entries N).a)*(u.1*u.2)) +
      -((entries N).b*u.2^2) := by
    rw [omega,FlowJacobian.vector_components N u]
    simp only [entries,dot,J_apply,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_pow,abs_mul]
    have hm := mul_le_of_le_one_right (abs_nonneg (entries N).c)
      (pow_le_one₀ (abs_nonneg u.1) h₁ (n:=2))
    have hn := mul_le_of_le_one_right (abs_nonneg ((entries N).d-(entries N).a))
      ((mul_le_of_le_one_left (abs_nonneg _) h₁).trans h₂)
    linarith only [hm,hn,abs_sub (entries N).d (entries N).a,ha,hc,hd]
  · rw [abs_neg, abs_mul,abs_pow]
    exact mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg _) hz 2) (sq_nonneg _)
      ((abs_nonneg _).trans hb)

/-- Error envelope twice the perturbation size ρ₁. -/
def error (L : ℝ) := Real.exp (-(L ^ (1/10 : ℝ)))

theorem error_small : ∀ᶠ L : ℝ in atTop, error L ≤ (L⁻¹)^400 := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).const_mul_left
    (400:ℝ)).def zero_lt_one
  filter_upwards [eventually_gt_atTop 0,h] with L hL h₁
  rw [error,← Real.log_le_log_iff (exp_pos _) (by positivity),Real.log_exp,Real.log_pow,
    Real.log_inv]
  rw [one_mul,Real.norm_of_nonneg (Real.rpow_pos_of_pos hL _).le] at h₁
  push_cast
  linarith only [(Real.le_norm_self _).trans h₁]

def time (L : ℝ) := L^40
def full (L : ℝ) := Icc 0 (time L)
def terminal (L τ : ℝ) := Icc ((1-τ)*time L) (time L)
def source (L τ : ℝ) := Icc ((1-2*τ)*time L) (time L) ∩ full L
def freq (L : ℝ) := (L⁻¹)^78
def waveAt (L f v : ℝ) := wave L⁻¹ f (v-time L)
def start (L : ℝ) := - time L

variable {c C f f₀ f₁ τ L K κ v w : ℝ} {B R : ℝ → Mat}

theorem terminal_subset (hτ : τ ≤ 1/2) : terminal L τ ⊆ full L := by
  have h : 0 ≤ 1-τ := by linarith
  exact Icc_subset_Icc_left (mul_nonneg h (show 0 ≤ time L by unfold time; positivity))

theorem terminal_source (hτ : τ ≤ 1/2) : terminal L τ ⊆ source L τ := by
  intro v hv
  refine ⟨⟨?_,hv.2⟩,terminal_subset hτ hv⟩
  linarith only [hv.1,hv.2]

theorem source_translation :
    (fun v => v-time L) ⁻¹' (Icc (-2*τ*time L) 0 ∩ Icc (-time L) 0) = source L τ := by
  ext v
  simp only [mem_preimage,mem_inter_iff,mem_Icc,source,full]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem Regular.restrict {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {I J : Set ℝ} {D : ℝ} (h : Regular f I D) (hJI : J ⊆ I) :
    Regular f J D := by
  obtain ⟨⟨k,hk⟩,hd⟩ := h
  exact ⟨⟨k,hk.mono hJI⟩,hd.mono (fun _ ht hv => ht (hJI hv))⟩

/-- The entries of (S₁)(iii), in physical time. The derivative bounds
are needed only on I₁, which lies inside the stipulated interval. -/
structure Data (c C f τ L : ℝ) (B R : ℝ → Mat) : Prop where
  Bcont : ContinuousOn B (full L)
  Rcont : ContinuousOn R (full L)
  Btrace : ∀ v ∈ full L, traceless (B v)
  Rtrace : ∀ v ∈ full L, traceless (R v)
  B12 : ∀ v ∈ full L, c ≤ (entries (B v)).b ∧ (entries (B v)).b ≤ C
  B11 : ∀ v ∈ full L, |(entries (B v)).a| ≤ C*waveAt L f v + (L⁻¹)^400
  B21 : ∀ v ∈ full L, c*waveAt L f v - (L⁻¹)^400 ≤ (entries (B v)).c ∧
    (entries (B v)).c ≤ C*waveAt L f v + (L⁻¹)^400
  perturb : ∀ v ∈ full L, Box (R v) (error L/2)
  Breg11 : Regular (fun v => (entries (B v)).a) (source L τ) (C*freq L)
  Breg12 : Regular (fun v => (entries (B v)).b) (source L τ) (C*freq L)
  Breg21 : Regular (fun v => (entries (B v)).c) (source L τ) (C*freq L)
  Breg22 : Regular (fun v => (entries (B v)).d) (source L τ) (C*freq L)
  Rlip : ∀ v ∈ terminal L τ, ∀ w ∈ terminal L τ, Box (R v - R w) (L*|v-w|)

theorem Data.diff (p : Data c C f τ L B R) (hτ : τ ≤ 1/2)
    (hv : v ∈ terminal L τ) (hw : w ∈ terminal L τ) :
    Box (B v-B w) (C*freq L*|v-w|) :=
  ⟨(p.Breg11.restrict (terminal_source hτ)).bound hv hw,
    (p.Breg12.restrict (terminal_source hτ)).bound hv hw,
    (p.Breg21.restrict (terminal_source hτ)).bound hv hw,
    (p.Breg22.restrict (terminal_source hτ)).bound hv hw⟩

theorem Data.cont (p : Data c C f τ L B R) : ContinuousOn (B+R) (full L) :=
  p.Bcont.add p.Rcont

theorem Data.trace (p : Data c C f τ L B R) : ∀ v ∈ full L, traceless ((B+R) v) := by
  intro v hv
  have h₁ := p.Btrace _ hv
  have h₂ := p.Rtrace _ hv
  unfold traceless at *
  change (B v (1,0)).1+(R v (1,0)).1+((B v (0,1)).2+(R v (0,1)).2) = 0
  linarith

theorem Data.frame (p : Data c C f τ L B R) : Nonempty (Frame (time L) (B+R)) := by
  have ht : 0 ≤ time L := by unfold time; positivity
  obtain ⟨_,_,_,G,_⟩ := FrameExistence.exists_frame ht p.cont p.trace
  exact ⟨G⟩

/-- The first clock is a translation and the background frame is constant. -/
def trivialFrame (T : ℝ) : Frame T 0 where
  e := fun _ => (1,0)
  g := fun _ => 1
  g_zero := rfl
  e_zero := rfl
  unit := by intros; norm_num [dot]
  positive := by intros; norm_num
  trace := by intros; simp [traceless]
  dg := by
    intro v hv
    simpa [chi,dot] using (hasDerivWithinAt_const v (Icc 0 T) (1:ℝ))
  de := by
    intro v hv
    simpa [omega,dot] using
      (hasDerivWithinAt_const v (Icc 0 T) ((1,0) : ℝ × ℝ))

variable {N : ℝ → Mat} {T : ℝ}

theorem relative_first (G : Frame T N) (v : ℝ) :
    relative (trivialFrame T) G v = G.g v • G.e v := by
  simp [relative,trivialFrame,transpose_apply,dot,J_apply]

theorem matrix_first (N : ℝ → Mat) (v : ℝ) :
    relativeMatrix (trivialFrame T) (N := N) v = N v := by
  apply ContinuousLinearMap.ext
  intro z
  simp [relativeMatrix,trivialFrame,rotation_apply,transpose_apply,dot,J_apply,chi,omega]
def M (L : ℝ) (N : ℝ → Mat) (s : ℝ) := entries (N (s+time L))
def x (G : Frame (time L) N) (s : ℝ) := (relative (trivialFrame (time L)) G (s+time L)).1
def y (G : Frame (time L) N) (s : ℝ) := (relative (trivialFrame (time L)) G (s+time L)).2

theorem first_system (G : Frame (time L) N) :
    System (start L) 0 (M L N) (x G) (y G) := by
  have hm : MapsTo (fun s => s + time L) (Icc (start L) 0) (Icc 0 (time L)) := by
    intro s hs
    change 0 ≤ s + time L ∧ s + time L ≤ time L
    unfold start at hs
    constructor <;> linarith [hs.1,hs.2]
  have hd : ∀ s ∈ Icc (start L) 0,
      HasDerivWithinAt (fun v => v + time L) ((1:ℝ)⁻¹) (Icc (start L) 0) s := by
    intro s _
    rw [inv_one]
    exact ((hasDerivAt_id' _).add_const _).hasDerivWithinAt
  unfold M x y
  simpa only [inv_one,one_smul,matrix_first] using
    relative_system (trivialFrame (time L)) G (ν := fun _ => 1) hm hd

theorem Data.problem (p : Data c C f τ L B R) (he : error L ≤ (L⁻¹)^400)
    (G : Frame (time L) (B+R)) :
    Problem (start L) c C f L⁻¹ (M L (B+R)) (x G) (y G) := by
  refine ⟨first_system G,?_,?_,?_⟩
  · intro s hs
    have hv : s+time L ∈ full L := by
      change 0 ≤ s + time L ∧ s + time L ≤ time L
      unfold start at hs
      constructor <;> linarith [hs.1,hs.2]
    have h₁ := p.B11 _ hv
    have h₂ := p.B21 _ hv
    simp only [waveAt,add_sub_cancel_right] at h₁ h₂
    have hR := (p.perturb _ hv).mono (show error L/2 ≤ (L⁻¹)^400 by
      linarith [show 0 < error L from Real.exp_pos _])
    refine ⟨entries (B _), p.Btrace _ hv,p.B12 _ hv,h₁,h₂,?_,?_,?_,?_⟩
    · change |(entries (B _)).a + (entries (R _)).a - (entries (B _)).a| ≤ _
      rw [add_sub_cancel_left]
      exact hR.a
    · change |(entries (B _)).b + (entries (R _)).b - (entries (B _)).b| ≤ _
      rw [add_sub_cancel_left]
      exact hR.b
    · change |(entries (B _)).c + (entries (R _)).c - (entries (B _)).c| ≤ _
      rw [add_sub_cancel_left]
      exact hR.c
    · change |(entries (B _)).d + (entries (R _)).d - (entries (B _)).d| ≤ _
      rw [add_sub_cancel_left]
      exact hR.d
  · simp [x,start,relative_start]
  · simp [y,start,relative_start]
    positivity

/-- Entry bounds needed for the small angular speed and the global norm. -/
structure EntryControl (N : Mat) (L C : ℝ) : Prop where
  a : |(entries N).a| ≤ (C+2)*freq L
  b : |(entries N).b| ≤ C+2
  c : |(entries N).c| ≤ (C+2)*freq L
  d : |(entries N).d| ≤ (C+2)*freq L

theorem EntryControl.bound {N : Mat} (h : EntryControl N L C) (hL : 1 ≤ L) :
    ‖N‖ ≤ 2*(C+2) := by
  have ht : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hp := zero_lt_one.trans_le hL
  have hc : 0 ≤ C+2 := (abs_nonneg _).trans h.b
  have h₁ : (C+2)*freq L ≤ C+2 :=
    mul_le_of_le_one_right hc (pow_le_one₀ (by positivity) ht)
  exact Box.opNorm ⟨h.a.trans h₁,h.b,h.c.trans h₁,h.d.trans h₁⟩

theorem Data.control (p : Data c C f τ L B R) (hc : 0 < c) (hC : 0 < C)
    (hf : 0 < f) (hL : 1 ≤ L) (he : error L ≤ (L⁻¹)^400) (hv : v ∈ full L) :
    EntryControl ((B+R) v) L C ∧ ‖B v‖ ≤ 2*(C+2) := by
  have hLp := zero_lt_one.trans_le hL
  have ht := inv_pos.mpr hLp
  have ht' := inv_le_one_of_one_le₀ hL
  have he' : (L⁻¹)^400 ≤ freq L := pow_le_pow_of_le_one ht.le ht' (by norm_num)
  have h1 : freq L ≤ 1 := pow_le_one₀ ht.le ht'
  have hw : 0 < waveAt L f v := by unfold waveAt wave; positivity
  have hw' : waveAt L f v ≤ freq L := by
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hv.2)))
  have h1' := mul_le_mul_of_nonneg_left hw' hC.le
  have ha : |(entries (B v)).a| ≤ (C+1)*freq L := by linarith only [h1',p.B11 _ hv,he']
  have hb : |(entries (B v)).b| ≤ C := by
    rw [abs_of_pos (hc.trans_le (p.B12 _ hv).1)]
    exact (p.B12 _ hv).2
  have hd : |(entries (B v)).d| ≤ (C+1)*freq L := by
    have htr : (entries (B v)).a+(entries (B v)).d = 0 := p.Btrace _ hv
    rw [show (entries (B v)).d = -(entries (B v)).a by linarith,abs_neg]
    exact ha
  have hc' : |(entries (B v)).c| ≤ (C+1)*freq L := by
    apply abs_le.mpr
    have hpos : 0 ≤ C*freq L := by unfold freq; positivity
    constructor <;> linarith only [h1',mul_pos hc hw,he',p.B21 _ hv,hpos]
  have hr := (p.perturb _ hv).mono (show error L/2 ≤ freq L by
    linarith [show 0 < error L from Real.exp_pos _])
  have h₁ : (C+1)*freq L + freq L = (C+2)*freq L := by ring
  have h₂ : C + freq L ≤ C+2 := by linarith
  have h₃ : (C+1)*freq L ≤ (C+2)*freq L :=
    mul_le_mul_of_nonneg_right (by linarith) (by unfold freq; positivity)
  exact ⟨⟨(abs_add_le _ _).trans ((add_le_add ha hr.a).trans h₁.le),
    (abs_add_le _ _).trans ((add_le_add hb hr.b).trans h₂),
    (abs_add_le _ _).trans ((add_le_add hc' hr.c).trans h₁.le),
    (abs_add_le _ _).trans ((add_le_add hd hr.d).trans h₁.le)⟩,
    EntryControl.bound ⟨ha.trans h₃,hb.trans (by linarith),hc'.trans h₃,hd.trans h₃⟩ hL⟩


/-- The reference shear b₀ uses the axis of B+R. -/
def b₀ (B : ℝ → Mat) (G : Frame T N) (v : ℝ) := MovingFrame.shear (B v) (G.e v)

/-- Definition 6.7 at j = 1. Here H₁ = 1 and p₁ = 1 + L⁻¹⁰. -/
structure Member (cH CH τ L : ℝ) {N : ℝ → Mat} (G : Frame (time L) N)
    (b₀ : ℝ → ℝ) : Prop where
  cont : ContinuousOn N (full L)
  trace : ∀ v ∈ full L, traceless (N v)
  size : ∀ v ∈ full L, ‖N v‖ ≤ CH
  grow : Real.exp (cH*L) ≤ G.g (time L) ∧ G.g (time L) ≤ Real.exp (CH*L)
  ratio : ∀ v w, 0 ≤ v → v ≤ w → w ≤ time L → G.g v ≤ (1+(L⁻¹)^10)*G.g w
  chi : ∀ v ∈ terminal L τ, cH*(L⁻¹)^39 ≤ MovingFrame.chi (N v) (G.e v) ∧
    MovingFrame.chi (N v) (G.e v) ≤ CH*(L⁻¹)^39
  shear : ∀ v ∈ terminal L τ, cH ≤ MovingFrame.shear (N v) (G.e v) ∧
    MovingFrame.shear (N v) (G.e v) ≤ CH
  close : ∀ v ∈ terminal L τ, |MovingFrame.shear (N v) (G.e v)-b₀ v| ≤ 2*error L
  regN : Regular N (terminal L τ) (CH*L)
  regb : Regular b₀ (terminal L τ) (CH*freq L)
  final : cH ≤ ‖N (time L)‖

/-- Coefficient in the bound for the angular speed. -/
def speed (C K : ℝ) := (C+2)*(3+4*K^2)

/-- Explicit order of the choices of the common constants. -/
structure Limits (c C f₀ f₁ K κ cH CH : ℝ) : Prop where
  grow_lo : cH ≤ c*κ*window f₁/4
  grow_hi : 2*C*(1+K)/(f₀/2) + 3 ≤ CH
  chi_lo : cH ≤ c*κ/8
  chi_hi : 1 + 3*c*κ/16 + 4*C*K ≤ CH
  shear_lo : cH ≤ c/64
  shear_hi : 2*C+c*κ/8 ≤ CH
  matrix : 2*(C+2) ≤ CH
  lip : 4*C + 16*(C+2)*speed C K ≤ CH

theorem choose_limits (hc : 0 < c) (hf₁ : 0 < f₁) (hκ : 0 < κ) (C f₀ K : ℝ) :
    ∃ cH CH : ℝ, 0 < cH ∧ cH ≤ 1 ∧ 1 ≤ CH ∧ Limits c C f₀ f₁ K κ cH CH := by
  refine ⟨min 1 (min (c*κ*window f₁/4) (min (c*κ/8) (c/64))),
    max 1 (max (2*C*(1+K)/(f₀/2) + 3) (max (1 + 3*c*κ/16 + 4*C*K)
      (max (2*C+c*κ/8) (max (2*(C+2)) (4*C + 16*(C+2)*speed C K))))),
    by unfold window; positivity,min_le_left _ _,le_max_left _ _,?_⟩
  constructor <;> order

variable {cH CH : ℝ} (G : Frame (time L) N)

abbrev Solved (c C K κ f₀ f₁ : ℝ) :=
  Estimates (start L) c C K κ f₀ f₁ L⁻¹ (M L N) (x G) (y G)

theorem at_time (hv : v ∈ full L) : length (x G (v-time L)) (y G (v-time L)) = G.g v := by
  rw [x,y,sub_add_cancel]
  have hu := relative_length (trivialFrame (time L)) G hv
  simpa [trivialFrame] using hu.symm

theorem clock (hv : v ∈ full L) : v-time L ∈ Icc (start L) 0 :=
  ⟨by unfold start; linarith [hv.1],by linarith [hv.2]⟩

theorem solve_ratio (h : Solved G c C K κ f₀ f₁) (hv : 0 ≤ v) (hvw : v ≤ w)
    (hw : w ≤ time L) : G.g v ≤ (1+(L⁻¹)^10)*G.g w := by
  have hv' : v ∈ full L := ⟨hv,hvw.trans hw⟩
  have hw' : w ∈ full L := ⟨hv.trans hvw,hw⟩
  rw [← at_time G hv', ← at_time G hw']
  exact h.ratio _ _ (clock hv').1 (sub_le_sub_right hvw _) (clock hw').2

theorem solve_growth (h : Solved G c C K κ f₀ f₁)
    (lim : Limits c C f₀ f₁ K κ cH CH) (hL : 1 ≤ L) :
    Real.exp (cH*L) ≤ G.g (time L) ∧ G.g (time L) ≤ Real.exp (CH*L) := by
  have hLp := zero_lt_one.trans_le hL
  have ht : time L ∈ full L := right_mem_Icc.mpr (by unfold time; positivity)
  have hp := G.positive _ ht
  have he := at_time G ht
  rw [sub_self] at he
  have h₁ := h.lower
  have h₂ := h.upper
  rw [he,div_inv_eq_mul] at h₁ h₂
  exact ⟨(Real.le_log_iff_exp_le hp).mp
    ((mul_le_mul_of_nonneg_right lim.grow_lo hLp.le).trans h₁),
    (Real.log_le_iff_le_exp hp).mp
    (h₂.trans (mul_le_mul_of_nonneg_right lim.grow_hi hLp.le))⟩

theorem solve_vertical (h : Solved G c C K κ f₀ f₁) (hv : v ∈ full L) :
    |(G.e v).2| ≤ 2*K*(L⁻¹)^39 := by
  have hv' := clock hv
  have hx := h.positive _ hv'
  have hz := (h.slope _ hv').2
  simp only [x,y,sub_add_cancel,relative_first,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hx hz
  have hp := G.positive _ hv
  rw [mul_div_mul_left _ _ hp.ne'] at hz
  have h₁ : 0 < (G.e v).1 := pos_of_mul_pos_right hx hp.le
  have h₂ : |(G.e v).1| ≤ 1 :=
    (component_norm _).1.trans (unit_norm (G.unit _ hv))
  calc
    _ = |(G.e v).2/(G.e v).1| *|(G.e v).1| := by
      rw [← abs_mul,div_mul_cancel₀ _ h₁.ne']
    _ ≤ _ := (mul_le_of_le_one_right (abs_nonneg _) h₂).trans hz

theorem solve_speed (h : Solved G c C K κ f₀ f₁) (hv : v ∈ full L)
    (he : EntryControl (N v) L C) :
    ‖omega (N v) (G.e v) • J (G.e v)‖ ≤ speed C K*freq L := by
  rw [norm_smul,Real.norm_eq_abs,J_norm]
  apply (mul_le_of_le_one_right (abs_nonneg _) (unit_norm (G.unit _ hv))).trans
  apply (omega_bound (G.unit _ hv) he.d he.a he.c he.b (solve_vertical G h hv)).trans
  exact le_of_eq (by unfold speed freq; ring)

theorem solve_lip (h : Solved G c C K κ f₀ f₁)
    (he : ∀ v ∈ full L, EntryControl (N v) L C)
    (hv : v ∈ full L) (hw : w ∈ full L) :
    ‖G.e v-G.e w‖ ≤ speed C K*freq L*|v-w| := by
  rw [← Real.norm_eq_abs]
  exact (convex_Icc (0:ℝ) (time L)).norm_image_sub_le_of_norm_hasDerivWithin_le
    G.de (fun _ hz => solve_speed G h hz (he _ hz)) hw hv

theorem solve_rates (h : Solved G c C K κ f₀ f₁)
    (lim : Limits c C f₀ f₁ K κ cH CH) (hc : 0 < c)
    (hτ : τ ≤ window f₁) (hL : 1 ≤ L) (hv : v ∈ terminal L τ) :
    (cH*(L⁻¹)^39 ≤ chi (N v) (G.e v) ∧ chi (N v) (G.e v) ≤ CH*(L⁻¹)^39) ∧
    (cH ≤ MovingFrame.shear (N v) (G.e v) ∧ MovingFrame.shear (N v) (G.e v) ≤ CH) ∧
    cH ≤ ‖N v‖ := by
  have hLp := zero_lt_one.trans_le hL
  have hv' := terminal_subset (hτ.trans (min_le_left _ _)) hv
  have ht : 0 ≤ time L := by unfold time; positivity
  have hs : v-time L ∈ Icc (0-window f₁/(L⁻¹)^40) 0 := by
    rw [inv_pow,div_inv_eq_mul]
    change v-time L ∈ Icc (0-window f₁*time L) 0
    exact ⟨by linarith only [hv.1,mul_le_mul_of_nonneg_right hτ ht],(clock hv').2⟩
  have hn : chi ((0 : ℝ → Mat) v) ((trivialFrame (time L)).e v) = 0 := by
    simp [chi,dot]
  obtain ⟨l₁,u₁,l₂,u₂,hend⟩ := h.frame (trivialFrame (time L)) G hs (clock hv').1
    hv' (H:=1) (ν:=1) (by rw [x,sub_add_cancel]) (by rw [y,sub_add_cancel])
    (by rw [M,sub_add_cancel,matrix_first,inv_one,one_smul])
    zero_lt_one (by norm_num) le_rfl hn.ge (by rw [hn]; positivity)
  simp only [one_mul,mul_one] at l₁ u₁ l₂ u₂ hend
  have hp : 0 ≤ (L⁻¹)^39 := by positivity
  exact ⟨⟨(mul_le_mul_of_nonneg_right lim.chi_lo hp).trans l₁,
    u₁.trans (mul_le_mul_of_nonneg_right lim.chi_hi hp)⟩,
    ⟨by linarith [lim.shear_lo],u₂.trans lim.shear_hi⟩,lim.shear_lo.trans hend⟩

theorem Data.regular_matrix (p : Data c C f τ L B R) (hτ : τ ≤ 1/2)
    (hC : 0 < C) (hL : 1 ≤ L) (hCH : 2*(C+2) ≤ CH) :
    Regular (B+R) (terminal L τ) (CH*L) := by
  have hLp := zero_lt_one.trans_le hL
  have hCHp : 0 < CH := by linarith
  apply Regular.of_bound (by positivity)
  intro v hv w hw
  have hm : Box ((B+R) v-(B+R) w) (C*freq L*|v-w| + L*|v-w|) := by
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
    exact (p.diff hτ hv hw).add (p.Rlip _ hv _ hw)
  have ht : freq L ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL)
  have h1 : 2*(C*freq L+L) ≤ CH*L := by
    linarith only [mul_le_mul_of_nonneg_left (ht.trans hL) hC.le,
      mul_le_mul_of_nonneg_right hCH hLp.le,hLp]
  linarith only [hm.opNorm, mul_le_mul_of_nonneg_right h1 (abs_nonneg (v-w))]

theorem Data.regular_shear (p : Data c C f τ L B R)
    (G : Frame (time L) (B+R)) (h : Solved G c C K κ f₀ f₁)
    (lim : Limits c C f₀ f₁ K κ cH CH) (hC : 0 < C)
    (hL : 1 ≤ L) (hτ : τ ≤ 1/2)
    (he : ∀ v ∈ full L, EntryControl ((B+R) v) L C ∧ ‖B v‖ ≤ 2*(C+2)) :
    Regular (b₀ B G) (terminal L τ) (CH*freq L) := by
  have hCH : 0 < CH := by linarith [lim.matrix]
  have hLp := zero_lt_one.trans_le hL
  have hfreq : 0 ≤ freq L := by unfold freq; positivity
  apply Regular.of_bound (by positivity)
  intro v hv w hw
  have hv' := terminal_subset hτ hv
  have hw' := terminal_subset hτ hw
  have he' := solve_lip G h (fun z hz => (he z hz).1) hv' hw'
  have h₁ := shear_lip (G.unit _ hv') (G.unit _ hw') (p.diff hτ hv hw)
  have h₂ := mul_le_mul (he _ hw').2 he' (norm_nonneg _) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right lim.lip (mul_nonneg hfreq (abs_nonneg (v-w)))
  rw [Real.norm_eq_abs,b₀,b₀]
  linarith only [h₁,h₂,h₃]

theorem Data.member (p : Data c C f τ L B R)
    (G : Frame (time L) (B+R)) (h : Solved G c C K κ f₀ f₁)
    (lim : Limits c C f₀ f₁ K κ cH CH) (hc : 0 < c) (hC : 0 < C) (hf : 0 < f)
    (hL : 1 ≤ L) (hτ : 0 < τ) (hτ' : τ ≤ window f₁) (he : error L ≤ (L⁻¹)^400) :
    Member cH CH τ L G (b₀ B G) := by
  have hτ₁ := hτ'.trans (min_le_left _ _)
  have hctrl := fun v hv => p.control hc hC hf hL he (v := v) hv
  have hj := fun v hv => solve_rates G h lim hc hτ' hL (v := v) hv
  have ht : time L ∈ terminal L τ := by
    have ht₀ : 0 ≤ time L := by unfold time; positivity
    exact right_mem_Icc.mpr (by linarith [mul_nonneg hτ.le ht₀])
  refine ⟨p.cont,p.trace,fun v hv => ((hctrl v hv).1.bound hL).trans lim.matrix,
    solve_growth G h lim hL,fun _ _ => solve_ratio G h,fun v hv => (hj v hv).1,
    fun v hv => (hj v hv).2.1,?_,p.regular_matrix hτ₁ hC hL lim.matrix,
    p.regular_shear G h lim hC hL hτ₁ hctrl,(hj _ ht).2.2⟩
  intro v hv
  have hv' := terminal_subset hτ₁ hv
  have hr := p.perturb v hv'
  exact shear_error _ _ (G.unit v hv') hr.a hr.b hr.c hr.d

/-- Lemma 6.8(b). Both constants are independent of τ, the frequency
selection, the strip input and the size L. Every solution of the moving
frame equations satisfies the full first-strip conditions, and at least
one such frame exists. -/
theorem first_strip (hc : 0 < c) (hC : 0 < C)
    (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) :
    ∃ cH CH : ℝ, 0 < cH ∧ cH ≤ 1 ∧ 1 ≤ CH ∧
      ∀ᶠ L : ℝ in atTop, ∀ f τ : ℝ, f₀ ≤ f → f ≤ f₁ → 0 < τ → τ ≤ window f₁ →
        ∀ B R : ℝ → Mat, Data c C f τ L B R →
          Nonempty (Frame (time L) (B+R)) ∧
          ∀ G : Frame (time L) (B+R), Member cH CH τ L G (b₀ B G) := by
  obtain ⟨K,κ,_,hκ,hstretch⟩ := scalar_stretching hc hC hf₀ hf₁
  obtain ⟨cH,CH,hlo,hlo',hhi,lim⟩ := choose_limits hc hf₁ hκ C f₀ K
  refine ⟨cH,CH,hlo,hlo',hhi,?_⟩
  filter_upwards [eventually_ge_atTop 1, error_small, hstretch 1 zero_lt_one le_rfl]
    with L hL he hs
  intro f τ hf hf' hτ hτ' B R p
  refine ⟨p.frame,?_⟩
  intro G
  have h := hs f (start L) hf hf' (Or.inl rfl) _ _ _ (p.problem he G)
  exact p.member G h lim hc hC (hf₀.trans_le hf) hL hτ hτ' he


theorem Member.continuous_b {b : ℝ → ℝ} (h : Member cH CH τ L G b) :
    ContinuousOn b (terminal L τ) := by
  obtain ⟨_,hl⟩ := h.regb.1
  exact hl.continuousOn

theorem Regular.weaken {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {I : Set ℝ} {D E : ℝ} (h : Regular f I D) (hle : D ≤ E) :
    Regular f I E :=
  ⟨h.1,h.2.mono (fun _ hz hv => ⟨(hz hv).1,(hz hv).2.trans hle⟩)⟩

/-- The first initialization remains valid upon decreasing the common
lower constant or increasing the upper one for the later strips. -/
theorem Member.weaken {b : ℝ → ℝ} (h : Member cH CH τ L G b)
    {cH' CH' : ℝ} (hL : 0 < L) (hl : cH' ≤ cH) (hu : CH ≤ CH') :
    Member cH' CH' τ L G b := by
  have h₁ := mul_le_mul_of_nonneg_right hl hL.le
  have h₂ := mul_le_mul_of_nonneg_right hu hL.le
  have hp : 0 ≤ (L⁻¹)^39 := by positivity
  exact ⟨h.cont,h.trace,fun _ hv => (h.size _ hv).trans hu,
    ⟨(Real.exp_le_exp.mpr h₁).trans h.grow.1,h.grow.2.trans (Real.exp_le_exp.mpr h₂)⟩,
    h.ratio,fun _ hv => ⟨(mul_le_mul_of_nonneg_right hl hp).trans (h.chi _ hv).1,
      (h.chi _ hv).2.trans (mul_le_mul_of_nonneg_right hu hp)⟩,
    fun _ hv => ⟨hl.trans (h.shear _ hv).1,(h.shear _ hv).2.trans hu⟩,h.close,
    h.regN.weaken h₂,h.regb.weaken (mul_le_mul_of_nonneg_right hu (by unfold freq; positivity)),
    hl.trans h.final⟩

end GsqgSingular.FirstStretch
