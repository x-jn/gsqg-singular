/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedRank

@[expose] public section

/-!
# A lower bound for the tail of the tilt

The component of the normalized derivative along the current first
column is small. Its symmetric shear is bounded below. Comparing
the two rates with a coefficient frozen at the earlier time forces
a quantitative gap between the tilt and its terminal value.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame Scales FirstStretch FrameExistence
open Shear (model normalized curl)

variable {e f p q : Point} {A : Mat} {U t s T K : ℝ} {P Q : ℝ → Point}

theorem modulus_mono {r u : ℝ} (hr : 0 < r) (hu : r ≤ u) : modulus r ≤ modulus u := by
  unfold modulus
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (Real.log_le_log (inv_pos.mpr (hr.trans_le hu)) (inv_anti₀ hr hu))) exponent_pos.le

theorem shear_curl (A : Mat) (he : dot e e = 1) :
    MovingFrame.shear A e = curl A + 2 * omega A e := by
  have hh := congrArg (fun z : ℝ => curl A*z) he
  unfold MovingFrame.shear omega
  rw [FlowJacobian.vector_components A (J e),FlowJacobian.vector_components A e]
  simp only [dot,curl,J_apply,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul] at hh ⊢
  linarith only [hh]

theorem model_column (hz : 0 < curl A) (he : dot e e = 1) (hf : dot f f = 1) :
    |dot f (A e)| ≤ 2*‖normalized A - model e‖*curl A := by
  have h := FirstStretch.dot_matrix (normalized A - model e) f e
  have hz' := mul_le_of_le_one_right
    (by positivity : 0 ≤ 2*‖normalized A - model e‖) (unit_norm hf)
  have hh := h.trans ((mul_le_of_le_one_right (by positivity) (unit_norm he)).trans hz')
  have hm : model e e = 0 := by
    rw [Shear.model_apply,show dot (J e) e = 0 by rw [J_apply,dot]; ring,zero_smul]
  have h₁ : (normalized A - model e) e = (curl A)⁻¹ • A e := by
    change normalized A e - model e e = _
    rw [hm,sub_zero]
    rfl
  rw [h₁,dot_mul_right,← div_eq_inv_mul,abs_div,abs_of_pos hz,div_le_iff₀ hz] at hh
  exact hh

theorem aligned (hz : 0 < curl A) (he : dot e e = 1)
    (hf : dot f f = 1) {ε : ℝ} (hε : ε ≤ 1/40)
    (he' : ‖e-f‖ ≤ ε) (hM : ‖normalized A - model f‖ ≤ ε) :
    chi A e ≤ 10*ε*curl A ∧ curl A/2 ≤ MovingFrame.shear A e := by
  have hb := Shear.model_lipschitz hf he
  rw [norm_sub_rev f e] at hb
  have hd : ‖normalized A - model e‖ ≤ 5*ε := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub (normalized A) (model f) (model e),hb,hM,he']
  have hh : dot (J e) (J e) = 1 := by
    rw [J_apply,dot]
    rw [dot] at he
    linarith only [he]
  constructor
  · unfold chi
    linarith only [(abs_le.mp (model_column hz he he)).2,mul_le_mul_of_nonneg_right hd hz.le]
  rw [shear_curl A he]
  unfold omega
  linarith only [(abs_le.mp (model_column hz he hh)).1,mul_le_mul_of_nonneg_right hd hz.le,
    mul_le_mul_of_nonneg_right hε hz.le]

theorem shear_size (A : Mat) (he : dot e e = 1) : |MovingFrame.shear A e| ≤ 4*‖A‖ := by
  have h₁ := dot_matrix A e (J e)
  have h₂ := dot_matrix A (J e) e
  rw [J_norm] at h₁ h₂
  have h₃ : 2*‖A‖*‖e‖*‖e‖ ≤ 2*‖A‖ :=
    (mul_le_of_le_one_right (by positivity) (unit_norm he)).trans
      (mul_le_of_le_one_right (by positivity) (unit_norm he))
  unfold MovingFrame.shear omega
  apply (abs_add_le _ _).trans
  linarith only [h₁,h₂,h₃]

theorem tiltRate_eq (hp : p ≠ 0) (A : Mat) :
    tiltRate A p = MovingFrame.shear A (axis p) / dot p p := by
  have h₁ : MovingFrame.shear A (axis p) =
      (FrameExistence.length p)⁻¹ ^ 2 * (dot (A p) (J p) + dot p (A (J p))) := by
    simp only [MovingFrame.shear,omega,axis,map_smul,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [tiltRate,h₁,inv_pow,FrameExistence.length,Real.sq_sqrt (FrameExistence.dot_pos hp).le]
  rw [div_eq_mul_inv,← inv_pow,div_eq_mul_inv]
  ring

theorem reciprocal_rate (hp : P t ≠ 0) (hP : HasDerivAt P (A (P t)) t) :
    HasDerivAt (fun s => (dot (P s) (P s))⁻¹)
      (-(2*chi A (axis (P t)))/dot (P t) (P t)) t := by
  have hd := FrameExistence.dot_pos hp
  have hc : chi A (axis (P t)) = (dot (P t) (P t))⁻¹ * dot (P t) (A (P t)) := by
    rw [← Real.sq_sqrt hd.le,← inv_pow]
    simp only [axis,chi,map_smul,FrameExistence.length,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  refine ((dot_rate hP hP).inv hd.ne').congr_deriv ?_
  rw [hc,show dot (A (P t)) (P t) = dot (P t) (A (P t)) by unfold dot; ring]
  field_simp
  ring

theorem compare_tilt {g d : ℝ → ℝ} {D : ℝ} (ht : t < T)
    (hd : Tendsto d (𝓝[<] T) (𝓝 D))
    (hg : Tendsto g (𝓝[<] T) (𝓝 0))
    (hr : ∀ s ∈ Ico t T, ∃ v, 0 ≤ v ∧ HasDerivAt (fun r => K*d r + g r) v s) :
    g t ≤ K*(D-d t) := by
  let u := fun r => K*d r + g r
  have hm : MonotoneOn u (Ico t T) := by
    have hh (s) (hs : s ∈ Ico t T) : HasDerivAt u (deriv u s) s ∧ 0 ≤ deriv u s := by
      obtain ⟨v,hv,ha⟩ := hr s hs
      change HasDerivAt u v s at ha
      rw [ha.deriv]
      exact ⟨ha,hv⟩
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := deriv u) (convex_Ico t T)
      (fun s hs => (hh s hs).1.continuousAt.continuousWithinAt)
      (fun s hs => (hh s (interior_subset hs)).1.hasDerivWithinAt)
      (fun s hs => (hh s (interior_subset hs)).2)
  have hl : Tendsto u (𝓝[<] T) (𝓝 (K*D+0)) := (hd.const_mul K).add hg
  have hh : K*d t + g t ≤ K*D+0 := by
    apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    exact hm ⟨le_rfl,ht⟩ ⟨hs.1.le,hs.2⟩ hs.1.le
  linarith only [hh]

end GsqgSingular.Causal.Observed.Turn

end

/-!
# Size of the compressed column

Time comparison is needed only in the forward direction. We freeze the
modulus at t to estimate the derivative throughout [t,T). For the upper
bound we use the mean value theorem before taking the endpoint limit.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame FrameExistence
open Shear (model normalized curl)

variable {q : Point} {M : ℝ → Mat} {U D t s T K : ℝ} {P Q : ℝ → Point}

def lag (p r : Point) (D : ℝ) := dot p p * (D - tilt p r)

theorem lag_lower (hU : 0 < U) (hq : dot q q = 1)
    (hd : Tendsto (fun t => tilt (P t) (Q t)) (𝓝[<] T) (𝓝 D))
    (hg : Tendsto (fun t => FrameExistence.length (P t)) (𝓝[<] T) atTop)
    (ht : t < T)
    (hh : ∀ s ∈ Ico t T, FlowJacobian.wedge (P s) (Q s) = 1 ∧
      HasDerivAt P (M s (P s)) s ∧ HasDerivAt Q (M s (Q s)) s ∧
      0 < curl (M s) ∧ ‖axis (P s) - q‖ ≤ U*modulus (T-s) ∧
      ‖normalized (M s) - model q‖ ≤ U*modulus (T-s) ∧ U*modulus (T-s) ≤ 1/40) :
    1 ≤ 40*U*modulus (T-t)*lag (P t) (Q t) D := by
  let K := 40*U*modulus (T-t)
  have hl : Tendsto (fun s => (dot (P s) (P s))⁻¹) (𝓝[<] T) (𝓝 0) := by
    have hs := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hg)
    refine hs.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with r hr
    change (FrameExistence.length (P r)^2)⁻¹ = _
    rw [FrameExistence.length,
      Real.sq_sqrt (FrameExistence.dot_pos (wedge_ne (hh r ⟨hr.1.le,hr.2⟩).1)).le]
  have hrate (s) (hs : s ∈ Ico t T) :
      ∃ v, 0 ≤ v ∧ HasDerivAt (fun r => K*tilt (P r) (Q r) + (dot (P r) (P r))⁻¹) v s := by
    obtain ⟨hw,hp,hr,hz,he,hM,hε⟩ := hh s hs
    have hne := wedge_ne hw
    have h₁ := aligned hz (axis_unit hne) hq hε he hM
    have h₂ := modulus_mono (sub_pos.mpr hs.2) (sub_le_sub_left hs.1 T)
    have h₃ : 0 < modulus (T-t) := Real.exp_pos _
    have h₄ : 0 < K := by unfold K; positivity
    refine ⟨_,?_,((tilt_rate hw hp hr).const_mul K).add (reciprocal_rate hne hp)⟩
    rw [tiltRate_eq hne,← mul_div_assoc,← add_div]
    apply div_nonneg _ (FrameExistence.dot_pos hne).le
    have h₅ := mul_le_mul_of_nonneg_left h₁.2 h₄.le
    unfold K at h₅ ⊢
    linarith only [h₅,h₁.1,mul_le_mul_of_nonneg_right h₂ (mul_pos hU hz).le]
  have h₆ := compare_tilt ht hd hl hrate
  have h₇ := FrameExistence.dot_pos (wedge_ne (hh t ⟨le_rfl,ht⟩).1)
  have h₈ := mul_le_mul_of_nonneg_left h₆ h₇.le
  rw [mul_inv_cancel₀ h₇.ne'] at h₈
  unfold lag
  exact h₈.trans_eq (by unfold K; ring)

theorem lag_algebra (m : ℕ) {g G A u τ : ℝ} (hg : 0 < g) (hG : 0 < G)
    (h : g ≤ 2*G) (ha : 0 ≤ A) (hA : A^(m+1) ≤ G)
    (hu : 0 ≤ u) (hτ : 0 ≤ τ) (hh : u ≤ 4*A/G^2*τ) :
    (g^2*u)^(m+1) ≤ g*(16*τ)^(m+1) := by
  have h₂ : g/G ≤ 2 := (div_le_iff₀ hG).mpr h
  have h₁ : g^2*u ≤ g/G*(8*A*τ) := by
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
    have he : g^2*(4*A/G^2*τ) = g/G*(g/G)*(4*A*τ) := by field_simp
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (g/G)*A*τ by positivity)]
  refine (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hu) h₁ _).trans ?_
  rw [mul_pow,show 8*A*τ = A*(8*τ) by ring,mul_pow,pow_succ (g/G)]
  calc
    _ ≤ (2^m*(g/G))*(G*(8*τ)^(m+1)) := by
      gcongr
    _ ≤ _ := by
      rw [show 16*τ = 2*(8*τ) by ring,mul_pow (2:ℝ) (8*τ),pow_succ (2:ℝ)]
      have he : (2^m*(g/G))*(G*(8*τ)^(m+1)) = g*(2^m*(8*τ)^(m+1)) := by
        field_simp
      rw [he]
      linarith only [show 0 ≤ g*2^m*(8*τ)^(m+1) by positivity]

theorem lag_upper (m : ℕ) (ht : t < T)
    (hd : Tendsto (fun t => tilt (P t) (Q t)) (𝓝[<] T) (𝓝 D))
    (hh : ∀ s ∈ Ico t T, FlowJacobian.wedge (P s) (Q s) = 1 ∧
      HasDerivAt P (M s (P s)) s ∧ HasDerivAt Q (M s (Q s)) s ∧
      ‖M s‖^(m+1) ≤ FrameExistence.length (P s) ∧
      FrameExistence.length (P t) ≤ 2*FrameExistence.length (P s)) :
    |lag (P t) (Q t) D|^(m+1) ≤ FrameExistence.length (P t)*(16*(T-t))^(m+1) := by
  let d := fun s => tilt (P s) (Q s)
  let d' := fun s => tiltRate (M s) (P s)
  have hd' (s) (hs : s ∈ Ico t T) : HasDerivAt d (d' s) s :=
    tilt_rate (hh _ hs).1 (hh _ hs).2.1 (hh _ hs).2.2.1
  have hp := wedge_ne (hh t ⟨le_rfl,ht⟩).1
  have he := FrameExistence.dot_pos hp
  rw [lag,abs_mul,abs_of_pos he,abs_sub_comm]
  refine le_of_tendsto (((hd.const_sub (tilt (P t) (Q t))).abs.const_mul
    (dot (P t) (P t))).pow (m+1)) ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with r hr
  have hs : Icc t r ⊆ Ico t T := fun _ hu => ⟨hu.1,hu.2.trans_lt hr.2⟩
  obtain ⟨s,hs',he'⟩ := exists_hasDerivAt_eq_slope d d' hr.1
    (fun u hu => (hd' _ (hs hu)).continuousAt.continuousWithinAt)
    (fun u hu => hd' _ (hs (Ioo_subset_Icc_self hu)))
  obtain ⟨hw,_,_,hA,hg⟩ := hh _ (hs (Ioo_subset_Icc_self hs'))
  have hne := wedge_ne hw
  have hu : |d t - d r| ≤ 4*‖M s‖/(FrameExistence.length (P s))^2*(T-t) := by
    rw [abs_sub_comm,← (eq_div_iff (sub_pos.mpr hr.1).ne').mp he',abs_mul,abs_of_pos (sub_pos.mpr hr.1)]
    unfold d'
    rw [tiltRate_eq hne,abs_div,abs_of_pos (FrameExistence.dot_pos hne)]
    have hh' : (FrameExistence.length (P s))^2 = dot (P s) (P s) :=
      Real.sq_sqrt (FrameExistence.dot_pos hne).le
    rw [hh']
    exact mul_le_mul (div_le_div_of_nonneg_right (shear_size _ (axis_unit hne))
      (FrameExistence.dot_pos hne).le) (sub_le_sub_right hr.2.le t)
      (sub_pos.mpr hr.1).le (div_nonneg (by positivity) (FrameExistence.dot_pos hne).le)
  have h₀ := lag_algebra m (length_pos hp) (length_pos hne) hg (norm_nonneg _)
    hA (abs_nonneg _) (sub_pos.mpr ht).le hu
  rw [show (FrameExistence.length (P t))^2 = dot (P t) (P t) from Real.sq_sqrt he.le] at h₀
  exact h₀

end GsqgSingular.Causal.Observed.Turn

end

/-!
# The fixed vector in the kernel of the limiting matrix
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame FrameExistence FirstStretch

variable {p q e : Point} {A : Mat} {a b k D : ℝ}

def line (D : ℝ) : Point := (-D,1)

theorem line_kernel (D : ℝ) (q : Point) : rankOne q D (line D) = 0 := by
  rw [rankOne_apply]
  simp [line]

theorem line_nonzero (D : ℝ) : line D ≠ 0 := by
  simp [line]

theorem line_split (h : FlowJacobian.wedge p q = 1) (D : ℝ) :
    FrameExistence.length p • ((-D) • p + q) =
      J (axis p) - lag p q D • axis p := by
  have hp := wedge_ne h
  have h₀ := FrameExistence.dot_pos hp
  have h₁ : dot p p • ((-D) • p + q) = J p - lag p q D • p := by
    rw [smul_add,split_column h,← mul_smul,sub_eq_neg_add,← add_assoc,← add_smul,← neg_smul]
    have he : dot p p * -D + dot p q = -lag p q D := by
      rw [lag,tilt]
      field_simp
      ring
    rw [he]
  apply (smul_right_injective Point (length_pos hp).ne')
  change FrameExistence.length p • (FrameExistence.length p • ((-D) • p + q)) = _
  rw [← mul_smul,← sq,FrameExistence.length,Real.sq_sqrt h₀.le]
  change _ = FrameExistence.length p • (J (axis p) - lag p q D • axis p)
  rw [_root_.smul_sub,← map_smul,smul_comm (FrameExistence.length p) (lag p q D),length_axis hp]
  exact h₁

theorem line_image (A : Mat) (D : ℝ) : A (line D) = (-D) • A (1,0) + A (0,1) := by
  rw [FlowJacobian.vector_components A (line D)]
  simp only [line,one_smul]

theorem length_smul (ha : 0 < a) (p : Point) :
    FrameExistence.length (a • p) = a*FrameExistence.length p := by
  have he : dot (a • p) (a • p) = a^2*dot p p := by
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [FrameExistence.length,he,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le]
  rfl

theorem line_geometry (he : dot e e = 1) (ha : 0 < a)
    (h : a • p = J e - k • e) (hk : 1 ≤ k) :
    k ≤ a*FrameExistence.length p ∧ a*FrameExistence.length p ≤ 2*k ∧
    ‖axis p + e‖ ≤ 2/k := by
  let l := a*FrameExistence.length p
  have h₀ : 0 ≤ l := mul_nonneg ha.le (Real.sqrt_nonneg _)
  have h₁ : l^2 = 1+k^2 := by
    have h₂ : dot (J e - k • e) (J e - k • e) = 1+k^2 := by
      rw [show 1+k^2 = (1+k^2)*dot e e by rw [he,mul_one]]
      simp only [dot,J_apply,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    unfold l
    rw [← length_smul ha,h,FrameExistence.length,h₂,Real.sq_sqrt (by positivity)]
  have h₂ : k ≤ l := by nlinarith only [h₀,h₁]
  have h₃ : l ≤ k+1 := by nlinarith only [h₁,hk]
  have h₄ : 0 < k := zero_lt_one.trans_le hk
  have h₅ := h₄.trans_le h₂
  refine ⟨h₂,by change l ≤ _; linarith only [h₃,hk],?_⟩
  have hp : p ≠ 0 := by
    intro hp
    simp [l,hp,FrameExistence.length,dot] at h₅
  have h₆ : l • (axis p + e) = J e + (l-k) • e := by
    have h₇ : l • axis p = a • p := by rw [show l = a*FrameExistence.length p by rfl,mul_smul,length_axis hp]
    rw [smul_add,h₇,h,sub_eq_add_neg l,add_smul,neg_smul]
    abel
  have hb : l*‖axis p + e‖ ≤ 2 := by
    rw [← Real.norm_of_nonneg h₅.le,← norm_smul,h₆]
    apply (norm_add_le _ _).trans
    rw [J_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₂)]
    exact (add_le_add (unit_norm he) ((mul_le_of_le_one_right (sub_nonneg.mpr h₂)
      (unit_norm he)).trans (by linarith only [h₃] : l-k ≤ 1))).trans_eq (by norm_num)
  rw [le_div_iff₀ h₄,mul_comm]
  exact (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans hb

theorem line_estimate (h : A.det = 1) (hD : 1 ≤ lag (A (1,0)) (A (0,1)) D) :
    lag (A (1,0)) (A (0,1)) D ≤ FrameExistence.length (A (1,0))*FrameExistence.length (A (line D)) ∧
    FrameExistence.length (A (1,0))*FrameExistence.length (A (line D)) ≤ 2*lag (A (1,0)) (A (0,1)) D ∧
    ‖axis (A (line D)) + axis (A (1,0))‖ ≤ 2/lag (A (1,0)) (A (0,1)) D := by
  have hw := (FlowJacobian.det_eq A).symm.trans h
  have hp := wedge_ne hw
  rw [line_image]
  exact line_geometry (axis_unit hp) (length_pos hp) (line_split hw D) hD

theorem line_power (m : ℕ) {g f τ : ℝ} (hg : 0 < g) (hf : 0 ≤ f)
    (hk : 1 ≤ k) (h : g*f ≤ 2*k) (ha : |k|^(m+1) ≤ g*(16*τ)^(m+1)) :
    f^(m+1)*g^m ≤ (32*τ)^(m+1) := by
  rw [abs_of_pos (zero_lt_one.trans_le hk)] at ha
  apply le_of_mul_le_mul_left _ hg
  calc
    _ = (g*f)^(m+1) := by rw [mul_pow,pow_succ g]; ring
    _ ≤ (2*k)^(m+1) := pow_le_pow_left₀ (mul_nonneg hg.le hf) h _
    _ ≤ 2^(m+1)*(g*(16*τ)^(m+1)) := by rw [mul_pow]; gcongr
    _ = _ := by rw [show 32*τ = 2*(16*τ) by ring,mul_pow (2:ℝ) (16*τ)]; ring

end GsqgSingular.Causal.Observed.Turn

end

/-!
# Compression along a fixed line

The limiting first column and the limiting tilt determine a fixed
direction. Along that direction the actual deformation gradient tends
to zero. The length is nevertheless much larger than the reciprocal
of the expanding column. The normalized image points backwards.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame FrameExistence Scales TorusFlow SmoothStability
open Shear (model normalized curl)

variable {q : Point} {M F : ℝ → Mat} {b U D α : ℝ}
  {v : Velocity} {χ : Path} {f : Smooth}

theorem tail_event {p : ℝ → Prop} {T : ℝ} (h : ∀ᶠ s in 𝓝[<] T, p s) :
    ∀ᶠ t in 𝓝[<] T, ∀ s ∈ Ico t T, p s := by
  obtain ⟨a,ha,hs⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp h
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht s hu
  exact hs (show s ∈ Ico a T from ⟨ht.1.le.trans hu.1,hu.2⟩)

/-- The product of the two column lengths diverges. The powers
quantify how close the exceptional column is to reciprocal stretch. -/
def Compression (b : ℝ) (F : ℝ → Mat) (q : Point) (D : ℝ) : Prop :=
  let g := fun t => FrameExistence.length (F t (1,0))
  let z := fun t => F t (line D)
  let h := fun t => FrameExistence.length (z t)
  Tendsto h (𝓝[<] (T b)) (𝓝 0) ∧
  Tendsto (fun t => g t*h t) (𝓝[<] (T b)) atTop ∧
  Tendsto (fun t => axis (z t)) (𝓝[<] (T b)) (𝓝 (-q)) ∧
  (∃ C > (0 : ℝ), ∀ᶠ t in 𝓝[<] (T b),
    1 ≤ C*modulus (T b-t)*(g t*h t) ∧ ‖axis (z t)+q‖ ≤ C*modulus (T b-t)) ∧
  (∀ m : ℕ, ∀ᶠ t in 𝓝[<] (T b), h t^(m+1)*g t^m ≤ (32*(T b-t))^(m+1)) ∧
  (∀ᶠ t in 𝓝[<] (T b),
    let u := lag (F t (1,0)) (F t (0,1)) D
    1 ≤ u ∧ u ≤ g t*h t ∧ g t*h t ≤ 2*u)

theorem compression (hU : 0 < U) (hq : dot q q = 1)
    (hd : Tendsto (fun t => tilt (F t (1,0)) (F t (0,1))) (𝓝[<] (T b)) (𝓝 D))
    (hg : Tendsto (fun t => FrameExistence.length (F t (1,0))) (𝓝[<] (T b)) atTop)
    (hf : Fast b M (fun t => FrameExistence.length (F t (1,0))))
    (hr : ∀ᶠ s in 𝓝[<] (T b), (F s).det = 1 ∧
      (∀ x, HasDerivAt (fun t => F t x) (M s (F s x)) s) ∧
      0 < curl (M s) ∧ ‖axis (F s (1,0)) - q‖ ≤ U*modulus (T b-s) ∧
      ‖normalized (M s) - model q‖ ≤ U*modulus (T b-s)) :
    Compression b F q D := by
  let P := fun t => F t (1,0)
  let Q := fun t => F t (0,1)
  let g := fun t => FrameExistence.length (P t)
  let z := fun t => F t (line D)
  let h := fun t => FrameExistence.length (z t)
  let k := fun t => lag (P t) (Q t) D
  let w := fun t => modulus (T b-t)
  have hw : ∀ t, 0 < w t := fun _ => Real.exp_pos _
  have hsmall : ∀ᶠ s in 𝓝[<] (T b), U*w s ≤ 1/40 := by
    have hx : Tendsto (fun s => U*w s) (𝓝[<] (T b)) (𝓝 0) := by
      simpa only [mul_zero] using (Shear.modulus_zero b).const_mul U
    exact (hx.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/40))).mono fun _ hh => hh.le
  have hl : ∀ᶠ t in 𝓝[<] (T b), 1 ≤ 40*U*w t*k t ∧ 1 ≤ k t := by
    filter_upwards [tail_event (hr.and hsmall),Ioo_mem_nhdsLT (T_pos b)] with t ht ht₀
    have h₁ : 1 ≤ 40*U*w t*k t := by
      refine lag_lower (M := M) hU hq hd hg ht₀.2 ?_
      intro s hs
      obtain ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,h₆⟩ := ht s hs
      exact ⟨(FlowJacobian.det_eq _).symm.trans h₁,h₂ _,h₂ _,h₃,h₄,h₅,h₆⟩
    have h₂ : 40*U*w t ≤ 1 := by linarith only [(ht t ⟨le_rfl,ht₀.2⟩).2]
    have h₃ : 0 < 40*U*w t := mul_pos (by positivity) (hw t)
    exact ⟨h₁,le_of_mul_le_mul_left (by rw [mul_one]; exact h₂.trans h₁) h₃⟩
  have ha : ∀ᶠ t in 𝓝[<] (T b), 1 ≤ 81*U*w t*(g t*h t) ∧ ‖axis (z t)+q‖ ≤ 81*U*w t := by
    filter_upwards [hl,hr] with t ht hh
    obtain ⟨h₁,_,h₂⟩ := line_estimate hh.1 ht.2
    have hp := mul_pos hU (hw t)
    have h₃ := zero_lt_one.trans_le ht.2
    have h₄ : 2/k t ≤ 80*U*w t := (div_le_iff₀ h₃).mpr (by linarith only [ht.1])
    constructor
    · refine ht.1.trans (mul_le_mul ?_ h₁ h₃.le ?_)
      · linarith only [hp]
      linarith only [hp]
    have h₅ : ‖axis (z t)+q‖ ≤ ‖axis (z t)+axis (P t)‖ + ‖axis (P t)-q‖ := by
      have he : axis (z t)+q = (axis (z t)+axis (P t)) - (axis (P t)-q) := by abel
      rw [he]
      exact norm_sub_le _ _
    apply h₅.trans
    exact (add_le_add (h₂.trans h₄) hh.2.2.2.1).trans_eq (by unfold w; ring)
  have hb (m : ℕ) : ∀ᶠ t in 𝓝[<] (T b), h t^(m+1)*g t^m ≤ (32*(T b-t))^(m+1) := by
    filter_upwards [hl,tail_event (hr.and (hf.2 (m+1))),Ioo_mem_nhdsLT (T_pos b)] with t ht hh ht₀
    have h₁ := (hh t ⟨le_rfl,ht₀.2⟩).1.1
    have hp := wedge_ne ((FlowJacobian.det_eq _).symm.trans h₁)
    refine line_power m (length_pos hp) (Real.sqrt_nonneg _) ht.2
      (line_estimate h₁ ht.2).2.1 (lag_upper (M := M) m ht₀.2 hd ?_)
    intro s hs
    obtain ⟨⟨h₁,h₂,_⟩,h₃⟩ := hh s hs
    have h₄ : ‖M s‖^(m+1) ≤ g s := (pow_le_pow_left₀ (norm_nonneg _)
      (le_add_of_nonneg_left zero_le_one) _).trans h₃
    exact ⟨(FlowJacobian.det_eq _).symm.trans h₁,h₂ _,h₂ _,h₄,hf.1 t s ht₀.1.le hs.1 hs.2⟩
  have hh : ∀ᶠ t in 𝓝[<] (T b), 1 ≤ k t ∧ k t ≤ g t*h t ∧ g t*h t ≤ 2*k t := by
    filter_upwards [hl,hr] with t ht hs
    have hx := line_estimate hs.1 ht.2
    exact ⟨ht.2,hx.1,hx.2.1⟩
  refine ⟨?_,?_,?_,⟨81*U,by positivity,ha⟩,hb,hh⟩
  · have hx : Tendsto (fun t => 32*(T b-t)) (𝓝[<] (T b)) (𝓝 0) := by
      have hx := (tendsto_const_nhds (x := T b)).sub
        (show Tendsto id (𝓝[<] (T b)) (𝓝 (T b)) from nhdsWithin_le_nhds)
      simpa only [id_eq,sub_self,mul_zero] using hx.const_mul 32
    exact squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
      (by simpa only [zero_add,pow_one,pow_zero,mul_one] using hb 0) hx
  · refine tendsto_atTop.2 fun K => ?_
    have hx : Tendsto (fun t => 81*U*w t*K) (𝓝[<] (T b)) (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using ((Shear.modulus_zero b).const_mul (81*U)).mul_const K
    filter_upwards [hx.eventually (gt_mem_nhds zero_lt_one),ha] with t ht hs
    exact le_of_mul_le_mul_left (ht.le.trans hs.1) (mul_pos (by positivity) (hw t))
  refine Shear.norm_tendsto (B := 81*U) ?_
  filter_upwards [ha] with t ht
  rw [sub_neg_eq_add]
  exact ht.2

end GsqgSingular.Causal.Observed.Turn

end

/-!
# Terminal gradients from finite, physically recovered chains

The only differentiation at the origin uses the true flow before
the singular time. No spatial derivative of the terminal map is used.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame Scales FrameChain TorusFlow SmoothStability

variable {α b c C τ c₀ : ℝ} {d : WaveBounds}

/-- The fixed compressed line is exactly the kernel of the limiting
rank one matrix. The normalization uses the first column length. -/
def PhysicalDirection (b : ℝ) (v : Velocity) (h : ∀ S, 0 < S → S < T b → Regular S v) : Prop :=
  ∃ (q : Point) (D : ℝ), dot q q = 1 ∧
    Tendsto (Shear.direction v h) (𝓝[<] (T b)) (𝓝 q) ∧
    Tendsto (fun t => Shear.normalized (fderiv ℝ (v t) 0)) (𝓝[<] (T b)) (𝓝 (Shear.model q)) ∧
    Tendsto (fun t => (length v h t)⁻¹ • flowMatrix v h t) (𝓝[<] (T b)) (𝓝 (rankOne q D)) ∧
    Tendsto (fun t => tilt (flowMatrix v h t (1,0)) (flowMatrix v h t (0,1))) (𝓝[<] (T b)) (𝓝 D) ∧
    Compression b (flowMatrix v h) q D

theorem recovered_physical (hα : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hτ' : τ ≤ Stretch.window d.hi)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) :
    ∀ᶠ b : ℝ in atTop, ∀ {X : ℕ → Type} [∀ n, TopologicalSpace (X n)] {E : ℕ → Type}
      {init : ∀ n, (X n → Wave) → E n → Prop}
      {step : ∀ n, ℕ → (X n → Stage b) → (X n → Wave) → E n → Prop}
      {N : ℕ → ℕ} {o : ∀ n, ℕ → Output (X n) (E n) b} {x : ∀ n, X n}
      {g : ℕ → Smooth} {θ : ℕ → Path} {u : ℕ → Velocity} {f : Smooth} {χ : Path} {v : Velocity},
      laws d α b c C τ c₀ → Tendsto N atTop atTop →
      (∀ n, chain (init n) (step n) d α c C τ c₀ (N n) (o n)) →
      (∀ n, Solves α (g n).val (T b) (θ n) (u n)) →
      Tendsto g atTop (𝓝 f) →
      (∀ n r, r ∈ Icc 0 (T b) → u n r 0 = 0) →
      (∀ n r, r ∈ Icc 0 (T b) → ((o n (N n)).y (x n)).M r = fderiv ℝ (u n r) 0) →
      ∀ (hm : Maximal α (center f.val) χ v) (hl : lifetime α (center f.val) = ENNReal.ofReal (T b)),
        let hv := Shear.regular_of_lifetime hm hl
        PhysicalDirection b v hv ∧ StretchOrders b (length v hv) ∧
          Shear.Terminal b (Shear.direction v hv) v ∧ StripLimit.PhysicalOrders (T b) v ∧
          Fast b (fun t => fderiv ℝ (v t) 0) (length v hv) := by
  filter_upwards [recovered_rank hα hu hd hc hC hτ hτ' hc₀ hc₀']
    with b hraw X inst E init step N o x g θ u f χ v hlaws hN ho h hg h₀ hM hm hl
  let hv := Shear.regular_of_lifetime hm hl
  obtain ⟨hr,hs,hdir,horder,hfast⟩ := hraw (x := x) hlaws hN ho h hg h₀ hM hm hl
  obtain ⟨q,D,hq,he,hgrad,hcol,hd⟩ := hr
  refine ⟨⟨q,D,hq,he,hgrad,hcol,hd,?_⟩,hs,hdir,horder,hfast⟩
  obtain ⟨q',_,he',_,_,U,_,hU,hr,_⟩ := hdir
  have heq : q' = q := tendsto_nhds_unique he' he
  subst q'
  have hf := Shear.remove_mean hm hl
  have hz := velocity_fixed hα hu.le hf hg h h₀
  refine compression hU hq hd hs.1 hfast ?_
  filter_upwards [hr,Ioo_mem_nhdsLT (T_pos b)] with t ht ht₀
  rw [direction_eq] at ht
  exact ⟨matrix_det hv hf ⟨ht₀.1.le,ht₀.2⟩,matrix_derivative hα hu.le hv hf hz ht₀,ht⟩

end GsqgSingular.Causal.Observed.Turn
