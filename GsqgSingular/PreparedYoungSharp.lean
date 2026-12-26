/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungGeneral

@[expose] public section

/-!
# Sharp decay at two on nonzero younger inputs

A positive input gives a signed lower bound at the upper band, for both
the potential and the true horizontal velocity. Fourier inversion at a
single point transfers the lower bound to the full capped Wiener sum,
independently of the period. An explicit family attains every admissible
positive L¹ mass, even on shrinking prescribed boxes.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology

namespace GsqgSingular.PreparedYoung

open PV.Convolution (green)
open EarlyKernel (outer kdComp)
open GraphKernel (greenConstant greenConstant_pos)
open Horizontal.Capped (Grid)
open TrialYoung (rect)
open StripTimes (q q_pos)

variable {α d R r c l P T M K ρ : ℝ} {f : Field}

/-- The two kernels have a common definite sign on the upper test band. -/
theorem positive_test (ha : 1 < α) (hb : α < 2) (hd : 8 ≤ d)
    {w : Point} (hx : |w.1| ≤ 1) (hy : |w.2| ≤ 1/32) :
    let z := ((0,1):Point) - w
    greenConstant α / 5 ≤ (outer d * green α) z ∧
    greenConstant α / 162 ≤ kdComp α d false z := by
  intro z
  have hz : |z.1| ≤ 1 := by simpa only [z,Prod.fst_sub,zero_sub,abs_neg] using hx
  have hz' : z.2 ∈ Icc (1/2:ℝ) 2 := by
    have h := abs_le.mp hy
    change 1 - w.2 ∈ Icc (1/2:ℝ) 2
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  have hlen : 0 < PV.sqLen z := add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_pos (lt_of_lt_of_le (by norm_num) hz'.1))
  have hlen' : PV.sqLen z ≤ 5 := by
    have h₁ : z.1 ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (hz.trans (le_abs_self _))
    have h₂ := pow_le_pow_left₀ (show 0 ≤ z.2 by linarith [hz'.1]) hz'.2 2
    unfold PV.sqLen
    linarith only [h₁,h₂]
  have hr : 0 < PV.radius z := Real.sqrt_pos.mpr hlen
  have hr' : PV.radius z ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hlen']⟩
  have hs : PV.radius z < d/2 := by linarith
  have hd' : 0 < d := by linarith
  have hm : outer d z = 1 := by
    change PV.Convolution.square (EarlyKernel.dilate d z) = 1
    apply PV.Convolution.square_one
    rw [EarlyKernel.radius_dilate hd',inv_mul_le_iff₀ hd']
    linarith
  have hg := greenConstant_pos ha hb
  constructor
  · rw [Pi.mul_apply,hm,one_mul,GraphLevel.Principal.green_eq_potential ha hb,
      GraphKernel.potential,div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hg.le
    change (5:ℝ)⁻¹ ≤ PV.sqLen z ^ (-α/2)
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hlen hlen' (by linarith : -α/2 ≤ 0))
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hp : (1:ℝ)/81 ≤ PV.radius z ^ (-2-α) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hr hr' (by linarith : -2-α ≤ 0))
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (by linarith : (-4:ℝ) ≤ -2-α))
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
      show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  rw [kdComp,PV.Convolution.scaled,outer,
    PV.Convolution.mask_inner hd' (O:=.id ℝ Point) (fun _ => rfl) hs,
    Riesz.coefficient_eq ha hb,Real.one_rpow,one_mul]
  change _ ≤ -α * greenConstant α * (PV.radius z ^ (-2-α) * -z.2)
  calc
    _ = 1 * greenConstant α * ((1/81) * (1/2)) := by ring
    _ ≤ α * greenConstant α * (PV.radius z ^ (-2-α) * z.2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha.le hg.le)
        (mul_le_mul hp hz'.1 (by norm_num) (by positivity)) (by norm_num) (by positivity)
    _ = _ := by ring


def PositiveBox (f : Field) : Prop :=
  Integrable f ∧ (∀ z, 0 ≤ f z) ∧ (∀ z, f (-z) = f z) ∧ narrow f ∧ confined 1 f

theorem PositiveBox.center (h : PositiveBox f) (ha : 1 < α) (hb : α < 2) (hd : 8 ≤ d) :
    size f * (greenConstant α / 5) ≤ potential α d f (0,1) ∧
    size f * (greenConstant α / 162) ≤ (velocity α d f (0,1)).1 := by
  obtain ⟨hi,hp,he,hn,hf⟩ := h
  have hh : essential 1 (1/32) f :=
    Eventually.of_forall fun z => ⟨he z,fun hz => ⟨hf z hz,hn z hz⟩⟩
  have hd' : 1 ≤ d := by linarith
  have hy : 1/2 ≤ |((0,1):Point).2| := by norm_num
  obtain ⟨h₁,h₂⟩ := hh.potential le_rfl α hd' hi hy
  obtain ⟨h₃,h₄⟩ := hh.velocity le_rfl ha hd' hi hy false
  change (velocity α d f (0,1)).1 = _ at h₄
  rw [h₂,h₄,size,← integral_mul_const,← integral_mul_const]
  constructor
  · apply integral_mono (hi.abs.mul_const _) h₁
    intro w
    dsimp only
    rw [abs_of_nonneg (hp w)]
    by_cases hz : f w = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (positive_test ha hb hd (hf w hz) (hn w hz)).1 (hp w)
  · apply integral_mono (hi.abs.mul_const _) h₃
    intro w
    dsimp only
    rw [abs_of_nonneg (hp w)]
    by_cases hz : f w = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (positive_test ha hb hd (hf w hz) (hn w hz)).2 (hp w)

/-- Put all the allowed mass in a rectangle. The derivatives of the
discontinuous scalar are never used in the estimates. -/
def block (R r M : ℝ) : Field := TrialYoung.restrict R r (fun _ => M / (4*R*r))

theorem block_support {z : Point} (hz : block R r M z ≠ 0) :
    |z.1| ≤ R ∧ |z.2| ≤ r := by
  apply (TrialYoung.rect_mem _).mp
  by_contra hn
  exact hz (indicator_of_notMem hn (fun _ : Point => M / (4*R*r)))

theorem block_pos (hR : 0 < R) (hr : 0 < r) (hM : 0 < M) (z : Point) :
    0 ≤ block R r M z := by
  by_cases h : z ∈ rect R r
  · rw [block,TrialYoung.restrict,indicator_of_mem h]
    positivity
  simp only [block,TrialYoung.restrict,indicator_of_notMem h,le_refl]

theorem size_block (hR : 0 < R) (hr : 0 < r) (hM : 0 < M) :
    size (block R r M) = M := by
  have he : (fun z => |block R r M z|) = block R r M :=
    funext (fun z => abs_of_nonneg (block_pos hR hr hM z))
  rw [size,he,block,TrialYoung.restrict,integral_indicator (TrialYoung.rect_compact _ _).measurableSet,
    setIntegral_const,TrialYoung.rect_area hR.le hr.le,smul_eq_mul]
  field_simp

theorem block_box (hR : 0 < R) (hr : 0 < r) (hM : 0 < M) (hR' : R ≤ 1) (hr' : r ≤ 1/32) :
    PositiveBox (block R r M) :=
  ⟨TrialYoung.restrict_integrable _ _ continuous_const,block_pos hR hr hM,
    TrialYoung.restrict_even _ _ (fun _ => rfl),
    fun _ h => (block_support h).2.trans hr',fun _ h => (block_support h).1.trans hR'⟩

theorem positive_path (P c T : ℝ) (hl : 32 ≤ l) (X : Type*) [TopologicalSpace X] :
    ∃ f : Field, PositiveBox f ∧ 0 < size f ∧ size f = dataMass P c l ∧
      DataPath P c l T (fun _ : X => fun _ => f) := by
  let R := min 1 (q l ^ P)
  let r := (l ^ 30)⁻¹
  let M := dataMass P c l
  have hq := q_pos l
  have hl' : 0 < l := by linarith
  have hR : 0 < R := by unfold R; positivity
  have hr : 0 < r := by unfold r; positivity
  have hM : 0 < M := by unfold M dataMass; positivity
  have h := block_box hR hr hM (min_le_left _ _) (thin hl)
  have he := size_block hR hr hM
  refine ⟨block R r M,h,hM.trans_eq he.symm,he,?_,?_⟩
  · exact TrialYoung.uniformL1_of_rect hR.le hr.le
      (fun (_ : X) _ _ => M / (4*R*r)) continuous_const
  intro _ _ _
  refine ⟨Eventually.of_forall fun z => ⟨h.2.2.1 z,fun hz => ?_⟩,he.le⟩
  exact ⟨(block_support hz).1.trans (min_le_right _ _),(block_support hz).2⟩


def staticBudget (α d K ρ : ℝ) (G : Grid) (m : ℕ) (f : Field) :=
  budget α d K ρ G m (fun _ : Unit => f) (fun _ => 1) (fun _ => 1)

/-- The lower estimate holds for every period satisfying the separation
condition. In particular a very fine mesh does not weaken it. -/
theorem PositiveBox.modes (h : PositiveBox f) (ha : 1 < α) (hb : α < 2) (hd : 8 ≤ d)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hu : 16*ρ ≤ 1) (hc : 4*ρ^2*K ≤ c₀^2*d)
    (G : Grid) (m : ℕ) (hp : 4*d < 2*π/mesh G 1) :
    Summable (staticBudget α d K ρ G m f) ∧
    (∑' n, staticBudget α d K ρ G m f n) ∈
      Icc (size f * (greenConstant α / 5)) (size f * totalCost α 1 m) := by
  obtain ⟨h₁,h₂,h₃⟩ := weighted_sum ha hb (by linarith : 1 ≤ d) zero_lt_one hρ hK
    (by simpa only [mul_one] using hc) (F:=fun _ : Unit => f)
    (lam:=fun _ => 1) (invClock:=fun _ => 1) (fun _ => h.1) (fun _ => le_rfl)
    (fun _ => hu) (fun _ => zero_le_one) (S:=size f) (fun _ => by simp) G m
  refine ⟨h₂,?_,h₃⟩
  have hh := mode_inversion ha hb hd h.1 h.2.2.2.1 h.2.2.2.2
    (by norm_num : 1/2 ≤ |(1:ℝ)|) (by norm_num) (mesh_pos G zero_lt_one)
    (by linarith : d+1 ≤ 2*d) hp (by rw [abs_zero]; linarith : |(0:ℝ)| ≤ 2*d)
  have hn : potential α d f (0,1) ≤ ‖(potential α d f (0,1):ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  refine (h.center ha hb hd).1.trans (hn.trans (hh.norm_le_of_bounded h₂.hasSum ?_))
  intro n
  let p : Unit × PeriodicYoung.target :=
    ((),⟨((1:ℝ):ℂ),PeriodicYoung.target_real (by norm_num) (by norm_num)⟩)
  rw [norm_mul,PreparedOld.norm_phase,mul_one]
  refine le_trans ?_ (le_ciSup (h₁ n) p)
  have hm : 1 ≤ PacketBudget.multiplier m K ρ (G.freq n) := by
    unfold PacketBudget.multiplier
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
      (Real.one_le_exp (by positivity))
  dsimp only [p,packet,value]
  rw [mul_one]
  refine le_trans ?_ (le_mul_of_one_le_left (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hm)
  simpa only [iteratedDeriv_zero] using Finset.single_le_sum
    (f:=fun i => ‖iteratedDeriv i (mode α d (mesh G 1) f n) ((1:ℝ):ℂ)‖)
    (s:=Finset.range (m+1)) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos m))

/-- Both constants are uniform in the source, period and cutoff width.
The lower bound also tests the horizontal velocity itself. -/
theorem sharp_at_two (m : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {α d K ρ : ℝ}, 3/2 ≤ α → α < 2 → 8 ≤ d →
      0 ≤ K → 0 ≤ ρ → 16*ρ ≤ 1 → 4*ρ^2*K ≤ c₀^2*d →
      ∀ (G : Grid), 4*d < 2*π/mesh G 1 →
      ∀ {f : Field}, PositiveBox f →
      Summable (staticBudget α d K ρ G m f) ∧
      (∑' n, staticBudget α d K ρ G m f n) ∈
        Icc (size f * (c * (2-α))) (size f * (C * (2-α))) ∧
      size f * (c * (2-α)) ≤ (velocity α d f (0,1)).1 := by
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr one_le_two)
    normal_continuous
  obtain ⟨C,hC,hcost⟩ := uniform_cost 1 m
  have hp := normal_pos ha
  refine ⟨normal a / 162,2*C,by positivity,by positivity,?_⟩
  intro α d K ρ hα hb hd hK hρ hu hc G hG f hf
  have h₁ : 1 < α := by linarith
  have h₂ := hm (show α ∈ Icc 1 2 from ⟨h₁.le,hb.le⟩)
  have h₃ : normal a / 162 * (2-α) ≤ greenConstant α / 162 := by
    rw [normal_green hb,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (sub_pos.mpr hb).le)
      (by norm_num)
  have h₄ : factor α ≤ 2 * (2-α) := by
    rw [factor,div_le_iff₀ (sub_pos.mpr h₁)]
    nlinarith only [mul_nonneg (sub_pos.mpr hb).le (sub_nonneg.mpr hα)]
  have hv := hf.modes h₁ hb hd hK hρ hu hc G m hG
  refine ⟨hv.1,⟨?_,?_⟩,le_trans (mul_le_mul_of_nonneg_left h₃ (size_nonneg _))
    (hf.center h₁ hb hd).2⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (h₃.trans
      (by linarith only [greenConstant_pos h₁ hb] : greenConstant α / 162 ≤ greenConstant α / 5))
        (size_nonneg _)) hv.2.1
  refine hv.2.2.trans (mul_le_mul_of_nonneg_left ((hcost α ⟨h₁,hb⟩).trans ?_) (size_nonneg _))
  exact (mul_le_mul_of_nonneg_left h₄ hC.le).trans_eq (by ring)

end GsqgSingular.PreparedYoung

