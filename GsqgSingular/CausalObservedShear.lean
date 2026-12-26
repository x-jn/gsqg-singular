/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedDirection
public import GsqgSingular.CausalObservedTurn

@[expose] public section

/-!
# Normalization by the shear

The functional is the negative of scalar vorticity. All statements use
the maximum norm of the two physical components, with its induced matrix
norm. No division by the vorticity is made before positivity is proved.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Shear

open MovingFrame EarlyStretch FirstStretch
open OldField (norm_rotation norm_transpose mat_smul_apply)
variable {e f : Point} {M N : Mat} {a μ A B D K ε : ℝ}

def curl (M : Mat) : ℝ := (M (0,1)).1 - (M (1,0)).2

def rot (e : Point) (M : Mat) : Mat := (rotation e).comp (M.comp (transpose e))

def model (e : Point) : Mat := rot e (base 1)

def residual (e : Point) (M : Mat) : Mat := M - curl M • model e

theorem curl_add (M N : Mat) : curl (M+N) = curl M + curl N := by
  change (M (0,1)).1 + (N (0,1)).1 - ((M (1,0)).2 + (N (1,0)).2) = _
  unfold curl
  ring

theorem curl_sub (M N : Mat) : curl (M-N) = curl M - curl N := by
  change (M (0,1)).1 - (N (0,1)).1 - ((M (1,0)).2 - (N (1,0)).2) = _
  unfold curl
  ring

theorem curl_smul (a : ℝ) (M : Mat) : curl (a • M) = a * curl M := by
  change a*(M (0,1)).1 - a*(M (1,0)).2 = _
  rw [curl,mul_sub]

theorem curl_le (M : Mat) : |curl M| ≤ 2 * ‖M‖ := by
  have h : |(M (1,0)).2| ≤ ‖M‖ := (norm_snd_le _).trans
    ((M.le_opNorm _).trans_eq (by simp [Prod.norm_def]))
  exact (abs_sub _ _).trans (by linarith only [h,upper_entry_bound M])

theorem model_apply (e z : Point) : model e z = dot (J e) z • e := by
  ext <;> simp [model,rot,transpose_apply,base_apply,rotation_apply,mul_comm]

theorem curl_model (he : dot e e = 1) : curl (model e) = 1 := by
  simp only [curl,model_apply,dot,J_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  unfold dot at he
  linarith only [he]

theorem model_le (he : dot e e = 1) : ‖model e‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  rw [model_apply,norm_smul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) (unit_norm he)).trans ((dot_bound _ _).trans ?_)
  rw [J_norm]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (unit_norm he))
    (norm_nonneg _)

theorem dot_sub_left (u v z : Point) : dot (u-v) z = dot u z - dot v z := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  ring

theorem model_lipschitz (he : dot e e = 1) (hf : dot f f = 1) :
    ‖model e - model f‖ ≤ 4 * ‖e-f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have heq : (model e - model f) z =
      dot (J e) z • (e-f) + dot (J (e-f)) z • f := by
    change model e z - model f z = _
    rw [model_apply,model_apply,map_sub,dot_sub_left,_root_.smul_sub,sub_smul]
    abel
  have hh : |dot (J e) z| ≤ 2*‖z‖ := by
    refine (dot_bound _ _).trans ?_
    rw [J_norm]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (unit_norm he))
      (norm_nonneg _)
  have ht := dot_bound (J (e-f)) z
  rw [J_norm] at ht
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg (e-f)),
    (mul_le_of_le_one_right (abs_nonneg _) (unit_norm hf)).trans ht]

theorem model_lower (he : dot e e = 1) (hf : dot f f = 1) (h : ‖f-e‖ < 1/2) :
    ‖f-e‖ ≤ 4*‖model e - model f‖ := by
  let u := transpose e f
  have hu : dot u u = 1 := (Stretch.transpose_dot he _ _).trans hf
  have hp : 0 < u.1 := by
    have hle : |dot (f-e) e| ≤ 2*‖f-e‖ := (dot_bound _ _).trans
      (mul_le_of_le_one_right (by positivity) (unit_norm he))
    rw [dot_sub_left,he] at hle
    have heq : u.1 = dot f e := by
      simp [u,transpose_apply,dot,mul_comm]
    rw [heq]
    linarith only [(abs_le.mp hle).1,h]
  have hturn : ‖f-e‖ ≤ 2*|u.2| := by
    have he₁ : rotation e (1,0) = e := by simp [rotation_apply]
    have hh := ((rotation e).le_opNorm (u - (1,0))).trans
      (mul_le_mul (norm_rotation he) (Turn.unit_diff hu hp) (norm_nonneg _) (by norm_num))
    rwa [map_sub,show rotation e u = f from rotation_transpose he _,he₁] at hh
  have heq : u.2 = dot e ((model e - model f) f) := by
    have h₁ : dot (J f) f = 0 := by rw [J_apply,dot]; ring
    have h₂ : dot e (dot (J e) f • e) = dot (J e) f := by
      simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      exact (show e.1*(dot (J e) f * e.1) + e.2*(dot (J e) f * e.2) =
                   dot (J e) f * dot e e by simp only [dot]; ring).trans (by rw [he,mul_one]; rfl)
    change (transpose e f).2 = dot e (model e f - model f f)
    rw [model_apply,model_apply,h₁,zero_smul,sub_zero,h₂,transpose_apply]
  have hle : |u.2| ≤ 2*‖model e - model f‖ := by
    rw [heq]
    exact (dot_matrix _ _ _).trans ((mul_le_of_le_one_right (by positivity) (unit_norm hf)).trans
      (mul_le_of_le_one_right (by positivity) (unit_norm he)))
  linarith only [hturn,hle]

theorem residual_add (e : Point) (M N : Mat) :
    residual e (M+N) = residual e M + residual e N := by
  rw [residual,curl_add,add_smul,residual,residual]
  abel

theorem residual_sub (e : Point) (M N : Mat) :
    residual e (M-N) = residual e M - residual e N := by
  rw [residual,curl_sub,sub_eq_add_neg (curl M),add_smul,neg_smul,residual,residual]
  abel

theorem residual_norm (he : dot e e = 1) (M : Mat) : ‖residual e M‖ ≤ 5*‖M‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  linarith only [mul_le_mul (curl_le M) (model_le he) (norm_nonneg _)
    (by positivity : 0 ≤ 2*‖M‖)]

theorem model_residual (he : dot e e = 1) (hf : dot f f = 1) (ha : 0 ≤ a) :
    ‖residual f (a • model e)‖ ≤ 4*a*‖e-f‖ := by
  unfold residual
  rw [curl_smul,curl_model he,mul_one,
    show a • model e - a • model f = a • (model e - model f) from
      (_root_.smul_sub a _ _).symm,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left (model_lipschitz he hf) ha).trans_eq (by ring)

theorem rot_norm (he : dot e e = 1) (M : Mat) : ‖rot e M‖ ≤ 4*‖M‖ := by
  unfold rot
  refine ((rotation e).opNorm_comp_le _).trans ?_
  refine (mul_le_mul (norm_rotation he) ((M.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (norm_transpose he) (norm_nonneg _))) (norm_nonneg _) (by norm_num)).trans_eq ?_
  ring

theorem rot_base (e : Point) (a : ℝ) : rot e (base a) = a • model e := by
  apply ContinuousLinearMap.ext
  intro z
  rw [rot,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,base_apply,transpose_apply,
    mat_smul_apply,model_apply,← mul_smul,rotation_apply]
  ext <;> simp [mul_comm]

theorem rot_sub (e : Point) (M N : Mat) : rot e (M-N) = rot e M - rot e N := by
  apply ContinuousLinearMap.ext
  intro z
  change rotation e (M (transpose e z) - N (transpose e z)) =
    rotation e (M (transpose e z)) - rotation e (N (transpose e z))
  exact map_sub _ _ _

theorem approximate (he : dot e e = 1) (ha : 0 ≤ a)
    (h : ‖M - a • model e‖ ≤ ε) :
    a ≤ curl M + 2*ε ∧ ∀ f, dot f f = 1 →
      ‖residual f M‖ ≤ 4*a*‖e-f‖ + 5*ε := by
  constructor
  · have hh := curl_le (M - a • model e)
    rw [curl_sub,curl_smul,curl_model he,mul_one] at hh
    linarith only [(abs_le.mp hh).1,h]
  intro f hf
  have hh := residual_norm hf (M - a • model e)
  rw [residual_sub] at hh
  exact (norm_le_norm_sub_add _ (residual f (a • model e))).trans
    (by linarith only [hh,h,model_residual he hf ha])

theorem triangle (he : dot e e = 1) (ha : 0 ≤ a) (hc : 0 < K) (hd : K ≤ (M (0,1)).1)
    (hu : (M (0,1)).1 ≤ D) (h : ‖M-base ((M (0,1)).1)‖ ≤ D*ε) (hR : ‖N‖ ≤ ε)
    (hε : 8*D*ε ≤ K/2) :
    K/2*a ≤ curl (a • rot e M + N) + 2*ε ∧
    ∀ f, dot f f = 1 → ‖residual f (a • rot e M + N)‖ ≤
      5*ε + (4*D*‖e-f‖ + 20*D*ε)*a := by
  let ζ := (M (0,1)).1
  have hζ : 0 ≤ ζ := hc.le.trans hd
  have hr := rot_norm he (M-base ζ)
  rw [rot_sub,rot_base] at hr
  have heq : a • rot e M + N - (a*ζ) • model e = a • (rot e M - ζ • model e) + N := by
    have hs (V W : Mat) : a • (V-W) = a • V - a • W := _root_.smul_sub a _ _
    rw [hs,mul_smul]
    abel
  have h₁ : ‖a • rot e M + N - (a*ζ) • model e‖ ≤ ε + 4*D*ε*a := by
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    have h' : ‖rot e M - ζ • model e‖ ≤ 4*(D*ε) :=
      hr.trans (mul_le_mul_of_nonneg_left h (by norm_num))
    linarith only [hR,mul_le_mul_of_nonneg_left h' ha]
  obtain ⟨hl,hf⟩ := approximate he (mul_nonneg ha hζ) h₁
  constructor
  · have hd' : K ≤ ζ := hd
    linarith only [hl,mul_le_mul_of_nonneg_left hd' ha,mul_le_mul_of_nonneg_left hε ha]
  intro f h'
  have hu' : ζ ≤ D := hu
  linarith only [hf _ h',mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu' ha)
    (norm_nonneg (e-f))]

theorem continuous_model : Continuous model := by
  unfold model rot
  exact rotation.continuous.clm_comp (continuous_const.clm_comp transpose.continuous)

theorem continuous_curl : Continuous curl := by
  have h₁ : Continuous (fun M : Mat => M (0,1)) := continuous_id.clm_apply continuous_const
  have h₂ : Continuous (fun M : Mat => M (1,0)) := continuous_id.clm_apply continuous_const
  exact h₁.fst.sub h₂.snd

theorem continuous_residual : Continuous (fun p : Point × Mat => residual p.1 p.2) :=
  continuous_snd.sub ((continuous_curl.comp continuous_snd).smul (continuous_model.comp continuous_fst))

end GsqgSingular.Causal.Observed.Shear
