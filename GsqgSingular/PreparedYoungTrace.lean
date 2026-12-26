/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungGevrey
public import GsqgSingular.PeriodicYoungTube
public import GsqgSingular.PeriodicYoungHolomorphic

@[expose] public section

/-!
# The young source field on a common open tube

The auxiliary projection of the source height provides continuous kernels
on the whole source plane for the Bochner integrals. On the actual source
support it is exactly the identity. The horizontal coordinate is unchanged.
-/

noncomputable section
open Set Filter MeasureTheory Real Metric
open scoped Topology

namespace GsqgSingular.PreparedYoung
open PeriodicYoung (domain domain_open holomorphic_integral)
open GraphKernel (greenConstant)

variable {α d x R : ℝ} {Y : ℂ} {f g : Field}

def pin (s : ℝ) := max (-(1/32:ℝ)) (min (1/32) s)

theorem pin_continuous : Continuous pin := by unfold pin; fun_prop

theorem pin_le (s : ℝ) : |pin s| ≤ 1/32 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem pin_eq {s : ℝ} (hs : |s| ≤ 1/32) : pin s = s := by
  obtain ⟨hl,hr⟩ := abs_le.mp hs
  rw [pin,min_eq_right hr,max_eq_right hl]

theorem domain_separated (hy : Y ∈ domain) {s : ℝ} (hs : |s| ≤ 1/32) :
    separated (Y-s) := by
  obtain ⟨hr,_,hi⟩ := hy
  have hu : (14:ℝ)/32 ≤ |Y.re-s| := by linarith only [hr,hs,abs_sub_abs_le_abs_sub Y.re s]
  have h₁ := pow_le_pow_left₀ (by norm_num) hu 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hi.le 2
  rw [sq_abs] at h₁ h₂
  simp only [separated, pow_two,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,
    Complex.sub_im,Complex.ofReal_im,sub_zero]
  nlinarith only [h₁,h₂]

def shot (α d : ℝ) (Y : ℂ) (x : ℝ) (q : Point) : ℂ :=
  line α d (Y - pin q.2) (x-q.1)

theorem shot_bound (ha : 1 < α) (hb : α < 2) (d : ℝ) (hy : Y ∈ domain)
    (x : ℝ) (q : Point) :
    ‖shot α d Y x q‖ ≤ envelope α (x-q.1) :=
  line_bound ha hb d (domain_separated hy (pin_le _)) _

theorem shot_pos (hy : Y ∈ domain) (x : ℝ) (q : Point) :
    0 < (((↑(x-q.1) : ℂ)^2 + (Y - pin q.2)^2)).re :=
  lt_of_lt_of_le (by positivity)
    (square_lower (domain_separated hy (pin_le _))
      (mem_closedBall_self (by norm_num) : (↑(x-q.1) : ℂ) ∈ closedBall (↑(x-q.1)) (1/4)))

theorem shot_continuous (α d : ℝ) (hy : Y ∈ domain) :
    Continuous (Function.uncurry (shot α d Y)) := by
  let L : ℝ × Point → ℂ := fun p =>
    (↑(p.1-p.2.1):ℂ)^2 + (Y-pin p.2.2)^2
  have hl : Continuous L := by unfold L pin; fun_prop
  have hc : Continuous (fun p : ℝ × Point => cut d (p.1-p.2.1)) :=
    (cut_smooth d).continuous.comp (continuous_fst.sub continuous_snd.fst)
  have hp : Continuous (fun p => L p ^ ((-α/2:ℝ):ℂ)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (Complex.hasStrictDerivAt_cpow_const (x:=L p) (c:=((-α/2:ℝ):ℂ))
        (Complex.mem_slitPlane_iff.mpr (Or.inl (shot_pos hy p.1 p.2)))).hasDerivAt.continuousAt.comp
          hl.continuousAt
  exact hc.mul ((continuous_const (y:=(greenConstant α:ℂ))).mul hp)

theorem shot_holomorphic (α d x : ℝ) (q : Point) :
    DifferentiableOn ℂ (fun Y => shot α d Y x q) domain := by
  intro Y hy
  have hd : DifferentiableAt ℂ
      (fun Z : ℂ => (↑(x-q.1):ℂ)^2 + (Z-pin q.2)^2) Y := by fun_prop
  exact (((hd.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl (shot_pos hy x q)))).const_mul
    (greenConstant α:ℂ)).const_mul (cut d (x-q.1))).differentiableWithinAt

def stream (α d : ℝ) (f : Field) (Y : ℂ) (x : ℝ) : ℂ :=
  ∫ q : Point, (f q : ℂ) * shot α d Y x q

def size (f : Field) := ∫ q, |f q|

theorem size_nonneg (f : Field) : 0 ≤ size f := integral_nonneg fun _ => abs_nonneg _

theorem density_bound (ha : 1 < α) (hb : α < 2) (d : ℝ)
    (f : Field) (hy : Y ∈ domain) (x : ℝ) (q : Point) :
    ‖(f q:ℂ) * shot α d Y x q‖ ≤ |f q| * (64 * greenConstant α) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((shot_bound ha hb d hy x q).trans (envelope_bound ha hb _)) (abs_nonneg _)

theorem density_integrable (ha : 1 < α) (hb : α < 2) (d : ℝ)
    (hi : Integrable f) (hy : Y ∈ domain) (x : ℝ) :
    Integrable (fun q : Point => (f q:ℂ) * shot α d Y x q) := by
  have hw : Continuous (fun q : Point => (x,q)) := continuous_const.prodMk continuous_id
  have hh := (shot_continuous α d hy).comp hw
  have hs : Continuous (shot α d Y x) := by
    simpa only [Function.comp_def,Function.uncurry] using hh
  exact (hi.abs.mul_const (64 * greenConstant α)).mono'
    (hi.ofReal.aestronglyMeasurable.mul hs.aestronglyMeasurable)
    (Eventually.of_forall (density_bound ha hb d f hy x))

theorem stream_bound (ha : 1 < α) (hb : α < 2) (d : ℝ)
    (hi : Integrable f) (hy : Y ∈ domain) (x : ℝ) :
    ‖stream α d f Y x‖ ≤ size f * (64 * greenConstant α) :=
  (norm_integral_le_of_norm_le (hi.abs.mul_const (64 * greenConstant α))
    (Eventually.of_forall (density_bound ha hb d f hy x))).trans_eq
      (by rw [integral_mul_const]; rfl)

theorem stream_holomorphic (ha : 1 < α) (hb : α < 2) (d : ℝ)
    (hi : Integrable f) (x : ℝ) :
    DifferentiableOn ℂ (fun Y => stream α d f Y x) domain := by
  refine holomorphic_integral domain_open
    (F:=fun Y q => (f q:ℂ) * shot α d Y x q)
    (fun _ hy => density_integrable ha hb d hi hy x)
    (hi.abs.mul_const (64 * greenConstant α)) ?_ ?_
  · exact Eventually.of_forall fun q => (shot_holomorphic α d x q).const_mul _
  · exact Eventually.of_forall fun q _ hy => density_bound ha hb d f hy x q

theorem stream_continuous (ha : 1 < α) (hb : α < 2) (d : ℝ)
    (hi : Integrable f) (hy : Y ∈ domain) :
    Continuous (stream α d f Y) := by
  refine continuous_of_dominated (F:=fun x q => (f q:ℂ) * shot α d Y x q)
    (fun x => (density_integrable ha hb d hi hy x).aestronglyMeasurable)
    (fun x => Eventually.of_forall (density_bound ha hb d f hy x))
    (hi.abs.mul_const (64 * greenConstant α)) ?_
  filter_upwards with q
  have hw : Continuous (fun x : ℝ => (x,q)) := continuous_id.prodMk continuous_const
  have hh := (shot_continuous α d hy).comp hw
  have hs : Continuous (fun x => shot α d Y x q) := by
    simpa only [Function.comp_def,Function.uncurry] using hh
  exact continuous_const.mul hs

def narrow (f : Field) : Prop := ∀ q : Point, f q ≠ 0 → |q.2| ≤ 1/32

def confined (R : ℝ) (f : Field) : Prop := ∀ q : Point, f q ≠ 0 → |q.1| ≤ R

theorem stream_zero (α : ℝ) (hd : 0 < d) (hf : confined R f) (Y : ℂ)
    (hx : d + R ≤ |x|) : stream α d f Y x = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards with q
  by_cases hq : f q = 0
  · simp [hq]
  have hh : d ≤ |x-q.1| := by
    linarith only [hx,hf q hq,abs_sub_abs_le_abs_sub x q.1]
  rw [shot,line_zero α hd hh,mul_zero,Pi.zero_apply]

theorem stream_sub (ha : 1 < α) (hb : α < 2) (d : ℝ)
    (hi : Integrable f) (hj : Integrable g) (hy : Y ∈ domain) :
    stream α d (f-g) Y = stream α d f Y - stream α d g Y := by
  funext x
  rw [Pi.sub_apply,stream,stream,stream,← integral_sub
    (density_integrable ha hb d hi hy x) (density_integrable ha hb d hj hy x)]
  simp only [Pi.sub_apply,Complex.ofReal_sub,sub_mul]

end GsqgSingular.PreparedYoung
