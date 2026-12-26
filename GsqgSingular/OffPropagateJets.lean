/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffPropagateDefs
public import GsqgSingular.StripLimitC1
public import GsqgSingular.Quotient

@[expose] public section

/-! # Spatial and spectral bounds on a common slab -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace GsqgSingular.OffCenter

open SmoothLimit Galerkin UniformDecay

open SmoothStability
variable {ι : Type*} {I : Set ι} {J : Set ℝ} {g : ι → Path}
  {m : ℕ} {f : Field}

/-- These bounds concern smooth periodic slices. In the applications the
Fourier series in both definitions are absolutely convergent. -/
def SobBound (I : Set ι) (J : Set ℝ) (g : ι → Path) (m : ℕ) : Prop :=
  ∃ C : ℝ, ∀ i ∈ I, ∀ t ∈ J, hsEnergy m (fourier (g i t)) ≤ C

def MomentBound (I : Set ι) (J : Set ℝ) (g : ι → Path) (m : ℕ) : Prop :=
  ∃ C : ℝ, ∀ i ∈ I, ∀ t ∈ J,
    ∑' k, Decay.weight k ^ m * ‖fourier (g i t) k‖ ≤ C

/-- The same bound holds on the full periodic lift, in particular on
balls straddling the boundary of the chosen cell. -/
theorem JetBound.lift (h : JetBound I J g m)
    (hr : ∀ i ∈ I, ∀ t ∈ J, SmoothPeriodic (g i t)) :
    ∃ C : ℝ, ∀ i ∈ I, ∀ t ∈ J, ∀ w : List Bool, w.length ≤ m →
      ∀ x, |differential w (g i t) x| ≤ C := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun i hi t ht w hw x => ?_⟩
  obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell x
  rw [(StripLimit.differential_smooth w (hr i hi t ht)).2 y k]
  exact hC i hi t ht w hw y hy

theorem JetBound.sob (h : JetBound I J g m)
    (hr : ∀ i ∈ I, ∀ t ∈ J, SmoothPeriodic (g i t)) : SobBound I J g m := by
  obtain ⟨C,hC⟩ := h
  refine ⟨3 ^ m * |C| ^ 2, fun i hi t ht => ?_⟩
  let f : Smooth := ⟨g i t,hr i hi t ht⟩
  refine StripLimit.energy_le_of_jets m f fun w hw =>
    (ContinuousMap.norm_le _ (abs_nonneg C)).mpr fun x => ?_
  rw [jet_eq,Real.norm_eq_abs]
  exact (hC i hi t ht w hw x x.property).trans (le_abs_self C)

/-- The per-mode estimate costs no spatial derivatives. -/
theorem SobBound.decay (h : SobBound I J g m)
    (hr : ∀ i ∈ I, ∀ t ∈ J, SmoothPeriodic (g i t)) :
    ∃ M : ℝ, ∀ i ∈ I, ∀ t ∈ J, ∀ k, Decay.weight k ^ m * ‖fourier (g i t) k‖ ≤ M := by
  obtain ⟨B, hb⟩ := h
  refine ⟨Real.sqrt (3 ^ m * B), fun i hi t ht k => Real.le_sqrt_of_sq_le ?_⟩
  have hk := (Wiener.summable_hs (hr i hi t ht) m).le_tsum k
    (fun _ _ => mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _))
  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
  calc
    _ ≤ (3 * (1 + freq k ^ 2)) ^ m * ‖fourier (g i t) k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (Wiener.weight_sq_le k) m)
        (sq_nonneg _)
    _ ≤ 3 ^ m * B := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hk.trans (hb i hi t ht)) (by positivity)

/-- A fixed, finite two-dimensional summation constant. -/
def planeFactor : ℝ := Real.sqrt (∑' k : Mode, 1 / Decay.weight k ^ 4)

theorem planeFactor_nonneg : 0 ≤ planeFactor := Real.sqrt_nonneg _

/-- Two extra integer orders suffice to pass from a square sum to
an absolute Fourier moment on this two-dimensional lattice. -/
theorem moment_of_energy (m : ℕ) (hf : SmoothPeriodic f) :
    (∑' k, Decay.weight k ^ m * ‖fourier f k‖) ≤
      planeFactor * Real.sqrt (3^(m+2) * hsEnergy (m+2) (fourier f)) := by
  let A (k : Mode) : ℝ := 1 / Decay.weight k ^ 2
  let B (k : Mode) : ℝ := Decay.weight k ^ (m+2) * ‖fourier f k‖
  have hs (k : Mode) : Decay.weight k ^ m * ‖fourier f k‖ = A k * B k := by
    have hk := Decay.weight_pos k
    unfold A B
    rw [pow_add]
    field_simp
  have ha (k : Mode) : A k ^ 2 = 1 / Decay.weight k ^ 4 := by
    norm_num [A,div_pow,← pow_mul]
  have hb (k : Mode) : B k ^ 2 ≤ 3^(m+2) * (hsWeight (m+2) k * ‖fourier f k‖ ^ 2) := by
    unfold B
    rw [mul_pow,← pow_mul,mul_comm (m+2) 2,pow_mul]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg _) (Wiener.weight_sq_le k) (m+2))
      (sq_nonneg _)).trans_eq ?_
    rw [mul_pow,mul_assoc,hsWeight]
  apply (Decay.summable_fourier hf m).tsum_le_of_sum_le
  intro s
  have hA : Real.sqrt (∑ k ∈ s, A k ^ 2) ≤ planeFactor := by
    simp_rw [ha]
    exact Real.sqrt_le_sqrt (Decay.summable_plane.sum_le_tsum s
      (fun _ _ => one_div_nonneg.mpr (pow_nonneg (Decay.weight_pos _).le _)))
  have hB : Real.sqrt (∑ k ∈ s, B k ^ 2) ≤
      Real.sqrt (3^(m+2) * hsEnergy (m+2) (fourier f)) := by
    apply Real.sqrt_le_sqrt
    refine (Finset.sum_le_sum (s := s) (fun k _ => hb k)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((Wiener.summable_hs hf (m+2)).sum_le_tsum s
      (fun _ _ => mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _))) (by positivity)
  change (∑ k ∈ s, Decay.weight k ^ m * ‖fourier f k‖) ≤ _
  simp_rw [hs]
  exact (Real.sum_mul_le_sqrt_mul_sqrt s A B).trans
    (mul_le_mul hA hB (Real.sqrt_nonneg _) planeFactor_nonneg)

theorem SobBound.moment (h : SobBound I J g (m+2))
    (hr : ∀ i ∈ I, ∀ t ∈ J, SmoothPeriodic (g i t)) : MomentBound I J g m := by
  obtain ⟨C,hC⟩ := h
  refine ⟨planeFactor * Real.sqrt (3^(m+2) * C),fun i hi t ht =>
    (moment_of_energy m (hr i hi t ht)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hC i hi t ht) (by positivity)))
    planeFactor_nonneg

theorem differential_fst_bound (hf : SmoothPeriodic f) (b : Bool) (k : Mode) :
    ‖fourier (fun y => fderiv ℝ f y (Spatial.dir b)) k‖ ≤
      Decay.weight k * ‖fourier f k‖ := by
  cases b
  · change ‖fourier (fun y => fderiv ℝ f y (1,0)) k‖ ≤ _
    rw [FourierDeriv.fourier_fst (hf.1.of_le (by simp)) hf.2 k]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_right ((abs_fst_le_freq k).trans (Rate.freq_le k))
      (norm_nonneg _)
  · change ‖fourier (fun y => fderiv ℝ f y (0,1)) k‖ ≤ _
    rw [FourierDeriv.fourier_snd (hf.1.of_le (by simp)) hf.2 k]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_right ((abs_snd_le_freq k).trans (Rate.freq_le k))
      (norm_nonneg _)

theorem differential_bound (hf : SmoothPeriodic f) (w : List Bool) (hw : w.length ≤ m)
    (x : Point) :
    |differential w f x| ≤ ∑' k, Decay.weight k ^ m * ‖fourier f k‖ := by
  induction w generalizing f m with
  | nil =>
    have h : Summable (fun k => ‖fourier f k * Synthesis.basis k x‖) := by
      simpa only [norm_mul,Synthesis.basis_norm,mul_one] using Decay.summable_norm_fourier hf
    have hb : ‖Synthesis.series (fourier f) x‖ ≤ ∑' k, ‖fourier f k‖ := by
      simpa only [Synthesis.series,norm_mul,Synthesis.basis_norm,mul_one] using
        norm_tsum_le_tsum_norm h
    change |f x| ≤ _
    conv_lhs => rw [← Synthesis.inversion hf]
    refine (Complex.abs_re_le_norm _).trans (hb.trans ?_)
    exact (Decay.summable_norm_fourier hf).tsum_le_tsum
      (fun k => le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (Decay.one_le_weight k)))
      (Decay.summable_fourier hf m)
  | cons b w ih =>
    cases m with
    | zero => simp at hw
    | succ m =>
      have hg := Decay.smooth_periodic_deriv hf (Spatial.dir b)
      refine (ih hg (Nat.le_of_succ_le_succ hw)).trans
        ((Decay.summable_fourier hg m).tsum_le_tsum ?_ (Decay.summable_fourier hf (m+1)))
      intro k
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (differential_fst_bound hf b k)
        (pow_nonneg (Decay.weight_pos k).le _)

theorem MomentBound.jet (h : MomentBound I J g m)
    (hr : ∀ i ∈ I, ∀ t ∈ J, SmoothPeriodic (g i t)) : JetBound I J g m := by
  obtain ⟨M,hM⟩ := h
  exact ⟨M,fun i hi t ht w hw x _ =>
    (differential_bound (hr i hi t ht) w hw x).trans (hM i hi t ht)⟩

private theorem velocity_component (α : ℝ) (hu : α ≤ 2)
    {d : Mode → ℝ} (hd : ∀ k, |d k| ≤ Synthesis.weight k)
    (hodd : ∀ k, d (-k) = -d k)
    (h : MomentBound I J g (m+1))
    (hr : ∀ i ∈ I, ∀ t ∈ J, SmoothPeriodic (g i t)) :
    JetBound I J (fun i t => Synthesis.realSeries (Synthesis.coeff α (g i t) d)) m := by
  have hh : ∀ i ∈ I, ∀ t ∈ J, SmoothPeriodic
      (Synthesis.realSeries (Synthesis.coeff α (g i t) d)) := by
    intro i hi t ht
    exact ⟨Synthesis.realSeries_smooth
      (Synthesis.coeff_moments hu (Synthesis.moments (hr i hi t ht)) hd),
      Synthesis.realSeries_periodic _⟩
  refine MomentBound.jet ?_ hh
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun i hi t ht => le_trans ?_ (hC i hi t ht)⟩
  refine (Decay.summable_fourier (hh i hi t ht) m).tsum_le_tsum ?_
    (Decay.summable_fourier (hr i hi t ht) (m+1))
  intro k
  have he := Synthesis.coefficient (Synthesis.coeff_symmetric α (g i t) hodd)
    (Synthesis.coeff_moments hu (Synthesis.moments (hr i hi t ht)) hd).summable k
  rw [he]
  simp only [Synthesis.coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [pow_succ, mul_assoc (Decay.weight k ^ m)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Decay.weight_pos k).le _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_of_le_one_right (abs_nonneg (d k)) (Synthesis.symbol_bound _ hu k)).trans (hd k)

theorem MomentBound.velocity (h : MomentBound I J g (m+1)) {α : ℝ} (hu : α ≤ 2)
    (hr : ∀ i ∈ I, ∀ t ∈ J, SmoothPeriodic (g i t)) :
    VectorBound I J (fun i t => Synthesis.velocity α (g i t)) m :=
  ⟨velocity_component α hu Synthesis.west_bound (by intro k; simp [Synthesis.west]) h hr,
    velocity_component α hu Synthesis.north_bound (by intro k; simp [Synthesis.north]) h hr⟩

end GsqgSingular.OffCenter
