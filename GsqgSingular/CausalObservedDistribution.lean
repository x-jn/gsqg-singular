/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedHome

@[expose] public section

/-!
# A doubly exponential spatial distribution estimate

The bound is uniform on the closed time interval. It is first a
metric statement on each small ball. The estimate on the derivative
below thus also applies to the ordinary derivative wherever it exists.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real

namespace GsqgSingular.Causal.Observed.EndMap

open Scales

local instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

variable {b A D P l₀ c : ℝ} {v : Velocity} {V : Point → Point} {i j : ℕ}

theorem control_mono (hb : 0 < b) (hA : 0 < A) (hD : 0 < D) :
    Monotone (control b A D) := by
  intro i j hij
  apply mul_le_mul_of_nonneg_left _ hA.le
  exact Real.rpow_le_rpow (Q_pos _ _).le ((Q_strictMono hb).monotone
    (Nat.add_le_add_right hij 1)) hD.le

theorem crossing (hb : 0 < b) (hA : 0 < A) (hD : 0 < D) (h : control b A D 0 ≤ l₀) :
    ∃ i : ℕ, control b A D i ≤ l₀ ∧ l₀ < control b A D (i+1) := by
  have he : ∃ i, l₀ < control b A D (i+1) := by
    have htop := ((tendsto_rpow_atTop hD).comp (tendsto_Q hb)).const_mul_atTop hA
    obtain ⟨n,hn⟩ := eventually_atTop.mp (htop.eventually (eventually_gt_atTop l₀))
    exact ⟨n,hn (n+1+1) (by omega)⟩
  refine ⟨Nat.find he,?_,Nat.find_spec he⟩
  cases hi : Nat.find he with
  | zero => exact h
  | succ i =>
    have hii : i < Nat.find he := by rw [hi]; exact Nat.lt_succ_self i
    exact le_of_not_gt (Nat.find_min he hii)

theorem closed_cost (h : Envelope b P v) (hP : 0 < P) (hv : TendstoUniformly v (v P) (𝓝[<] P)) :
    ∃ A > 0, ∃ D > 0, ∀ᶠ i in atTop, ∀ t ∈ Icc 0 P, LocalCost b A D i (v t) := by
  obtain ⟨A,hA,D,hD,h⟩ := h
  refine ⟨A,hA,D,hD,?_⟩
  filter_upwards [h] with i hi
  intro t ht
  rcases ht.2.eq_or_lt with rfl|h'
  · intro x hx y hy z hz
    exact le_of_tendsto ((hv.tendsto_at y).dist (hv.tendsto_at z))
      ((show ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t from Ioo_mem_nhdsLT hP).mono
        fun s hs => hi s (Ioo_subset_Ico_self hs) x hx y hy z hz)
  exact hi t ⟨ht.1,h'⟩

theorem LocalCost.gradient (h : LocalCost b A D i V) (hA : 0 < A)
    (x : Point) (hx : x ∈ cell) (hr : 4 * tube b i ≤ ‖x‖) :
    ‖fderiv ℝ V x‖ ≤ control b A D i := by
  rw [← projection_norm hx] at hr
  apply norm_fderiv_le_of_lip' ℝ (control_pos b hA D i).le
  filter_upwards [closedBall_mem_nhds x (tube_pos b i)] with y hy
  simpa only [dist_eq_norm] using h x hr y hy x (mem_closedBall_self (tube_pos b i).le)

def exceptional (b : ℝ) (i : ℕ) := Terminal.box 0 (4 * tube b i)

theorem exceptional_compact (b : ℝ) (i : ℕ) : IsCompact (exceptional b i) :=
  isCompact_Icc.prod isCompact_Icc

theorem exceptional_measure (b : ℝ) (i : ℕ) :
    volume.real (exceptional b i) = 64 * w b i := by
  rw [exceptional,Terminal.box_area 0 (mul_pos (by norm_num : (0:ℝ)<4) (tube_pos b i)),
    mul_pow,tube_sq]
  ring

theorem outside {x : Point} (hx : x ∉ exceptional b i) : 4 * tube b i ≤ ‖x‖ := by
  by_contra! h
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  apply hx
  simp only [exceptional,Terminal.box,Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add,mem_prod,
    mem_Icc]
  exact ⟨abs_le.mp h₁.le,abs_le.mp h₂.le⟩

theorem LocalCost.level (h : LocalCost b A D i V) (hA : 0 < A)
    (hl : control b A D i ≤ l₀) :
    volume.real {x ∈ cell | l₀ < ‖fderiv ℝ V x‖} ≤ 64 * w b i := by
  rw [← exceptional_measure]
  apply measureReal_mono _ (exceptional_compact b i).measure_lt_top.ne
  intro x hx
  by_contra h'
  exact hx.2.not_ge ((h.gradient hA _ hx.1 (outside h')).trans hl)

theorem cutoff (hb : 0 < b) :
    ∀ᶠ i : ℕ in atTop, 64 * w b i ≤ Real.exp (-(L b i ^ ((1:ℝ)/2))) := by
  have h := (Subexponential.const hb (by norm_num : (0:ℝ) < 9/10)
    (by norm_num : (0:ℝ) < 64)).mul (Subexponential.exp_power hb
      (by norm_num : (1:ℝ)/2 < 9/10) 1)
  filter_upwards [h.absorb (zero_lt_one : (0:ℝ) < 1)] with i hi
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
  simp only [neg_zero,neg_one_mul,one_mul,zero_mul,Real.exp_zero] at hi
  rw [mul_right_comm] at hi
  exact hi

theorem area_above (hb : 0 < b) (hA : 0 < A) (hD : 0 < D) :
    ∃ c > 0, ∀ᶠ i : ℕ in atTop, ∀ l₀ : ℝ, 1 ≤ l₀ → l₀ ≤ control b A D (i+1) →
      64 * w b i ≤ Real.exp (-Real.exp (c * √(Real.log l₀))) := by
  let E := 1 + D * ((5/4:ℝ)^2)^2
  have hE : 0 < E := by unfold E; positivity
  refine ⟨(2 * √E)⁻¹,by positivity,?_⟩
  filter_upwards [cutoff hb,(tendsto_log_Q hb).eventually_ge_atTop (Real.log A),
    (tendsto_log_L hb).eventually_ge_atTop 0] with i hi hq hl
  intro l hl' hc
  change Real.log A ≤ Real.log (Q b i) at hq
  change 0 ≤ Real.log (L b i) at hl
  rw [log_Q] at hq
  have hlog := Real.log_le_log (zero_lt_one.trans_le hl') hc
  rw [control,Real.log_mul hA.ne' (Real.rpow_pos_of_pos (Q_pos _ _) _).ne',
    Real.log_rpow (Q_pos _ _),log_Q,show i+1+1 = i+2 from rfl,log_L_add] at hlog
  have hlog' : Real.log l ≤ E * (Real.log (L b i))^2 := by
    unfold E
    linarith only [hlog,hq]
  apply hi.trans
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  rw [Real.rpow_def_of_pos (L_pos _ _),Real.exp_le_exp]
  apply (inv_mul_le_iff₀ (by positivity : 0 < 2 * √E)).mpr
  have hs := Real.sqrt_le_sqrt hlog'
  rw [Real.sqrt_mul hE.le,Real.sqrt_sq hl] at hs
  exact hs.trans_eq (by ring)

theorem upper_distribution (hb : 0 < b) (h : Envelope b P v)
    (hP : 0 < P) (hv : TendstoUniformly v (v P) (𝓝[<] P)) :
    ∃ c > 0, ∀ᶠ l₀ : ℝ in atTop, ∀ t ∈ Icc 0 P,
      volume.real {x ∈ cell | l₀ < ‖fderiv ℝ (v t) x‖} ≤ Real.exp (-Real.exp (c * √(Real.log l₀))) := by
  obtain ⟨A,hA,D,hD,hc⟩ := closed_cost h hP hv
  obtain ⟨c,hc',ha⟩ := area_above hb hA hD
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hc.and ha)
  refine ⟨c,hc',?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (control b A D k)] with l hl hk'
  obtain ⟨i,hi,hli⟩ := crossing hb hA hD ((control_mono hb hA hD (Nat.zero_le k)).trans hk')
  have hki : k ≤ i := by
    by_contra! hlt
    exact hli.not_ge ((control_mono hb hA hD hlt).trans hk')
  intro t ht
  exact ((hk i hki).1 t ht |>.level hA hi).trans ((hk i hki).2 _ hl hli.le)

end GsqgSingular.Causal.Observed.EndMap

namespace GsqgSingular.Causal.Observed.Diagonal

open EndMap

variable {α b P M : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}

theorem History.upper_distribution (h : History α b P f χ v z M A B) (hb : 0 < b) :
    ∃ c > 0, ∀ᶠ l₀ : ℝ in atTop, ∀ t ∈ Icc 0 P,
      volume.real {x ∈ cell | l₀ < ‖fderiv ℝ (v t) x‖} ≤ Real.exp (-Real.exp (c * √(Real.log l₀))) :=
  EndMap.upper_distribution hb h.2.2.2.2.2.2.1 h.1.blowup.2.1 h.1.velocity.2.2.2.2.2.2.1

end GsqgSingular.Causal.Observed.Diagonal
