/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszReplica
public import GsqgSingular.RieszEverywhere

@[expose] public section

/-!
# Exponentially small image kernels at fixed period

For a whole compact positive frequency interval we bound a difference
quotient by a lower-frequency heat kernel, before periodizing.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open Band (damp base)

variable {a k h R q u L α v : ℝ}

theorem damp_step (ha : 0 < a) (hk : a ≤ k) (hh : k ≤ h) (hR : h ≤ R) (hu : 0 < u) :
    damp k u - damp h u ≤ (4*R/a^2)*(h-k)*damp (a/2) u := by
  let x := -(k^2/(4*u))
  let y := -(h^2/(4*u))
  let z := -((a/2)^2/(4*u))
  have h₀ (v : ℝ) : (v-x+1)*exp x ≤ exp v := by
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (v-x)) (exp_pos x).le
    rwa [← exp_add,sub_add_cancel] at ht
  have h₁ : exp x - exp y ≤ (x-y)*exp x := by linarith only [h₀ y]
  have h₂ : (a^2/(8*u))*exp x ≤ exp z := by
    refine (mul_le_mul_of_nonneg_right ?_ (exp_pos x).le).trans (h₀ z)
    unfold x z
    field_simp
    nlinarith [pow_le_pow_left₀ ha.le hk 2]
  have h₃ : x-y ≤ 4*R/a^2*(h-k)*(a^2/(8*u)) := by
    unfold x y
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 2*R-(h+k) by linarith)]
  have hR' : 0 < R := by linarith
  change exp x - exp y ≤ 4*R/a^2*(h-k)*exp z
  refine h₁.trans ((mul_le_mul_of_nonneg_right h₃ (exp_pos _).le).trans ?_)
  rw [mul_assoc (4*R/a^2*(h-k))]
  exact mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by positivity) (sub_nonneg.mpr hh))

theorem G_frequency_step (hq : q ∈ Ioo (0:ℝ) 1) (ha : 0 < a)
    (hk : a ≤ k) (hh : k ≤ h) (hR : h ≤ R) (hv : 0 < v) :
    Band.G q k v - Band.G q h v ≤ (4*R/a^2)*(h-k)*Band.G q (a/2) v := by
  rw [Band.G_integral hq k hv,Band.G_integral hq h hv,Band.G_integral hq (a/2) hv,
    ← mul_sub,← integral_sub (Band.G_density_integrable hq k hv)
      (Band.G_density_integrable hq h hv),mul_left_comm,
    ← integral_const_mul (4*R/a^2*(h-k))]
  apply mul_le_mul_of_nonneg_left _ (Band.pref_pos hq).le
  refine setIntegral_mono_on ((Band.G_density_integrable hq k hv).sub
    (Band.G_density_integrable hq h hv))
    ((Band.G_density_integrable hq (a/2) hv).const_mul _) measurableSet_Ioi ?_
  intro t ht
  have h₀ : 0 < t := ht
  have hd := mul_le_mul_of_nonneg_left (damp_step ha hk hh hR h₀)
    (Band.heat_pos (q:=q) (v:=v) h₀).le
  rw [mul_sub,mul_left_comm (Band.heat q v t)] at hd
  exact hd

theorem G_frequency_mono (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ k) (hh : k ≤ h) (hv : 0 < v) :
    Band.G q h v ≤ Band.G q k v := by
  rw [Band.G_integral hq k hv,Band.G_integral hq h hv]
  apply mul_le_mul_of_nonneg_left _ (Band.pref_pos hq).le
  refine setIntegral_mono_on (Band.G_density_integrable hq h hv)
    (Band.G_density_integrable hq k hv) measurableSet_Ioi ?_
  intro t ht
  have ht' : 0 < t := ht
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_right (pow_le_pow_left₀ hk hh 2)
      (show 0 ≤ 4*t by positivity)))) (Band.heat_pos ht').le

theorem replica_hasSum (ha : 1 < α) (hu : α < 2) (hk : 0 < k) (hL : 10 < L) (v : ℝ) :
    HasSum (fun j : ℤ => if j = 0 then 0 else block (α-1) k (v+(j:ℝ)*L))
      (replica α L k v) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  refine ((periodicBlock_series hq hk.ne' hL v).sub
    (hasSum_ite_eq (0:ℤ) (block (α-1) k v))).congr_fun fun j => ?_
  by_cases hj : j = 0 <;> simp [hj]

theorem replica_nonneg (ha : 1 < α) (hu : α < 2) (hk : 0 < k) (hL : 10 < L)
    (v : ℝ) : 0 ≤ replica α L k v := by
  refine hasSum_le ?_ hasSum_zero (replica_hasSum ha hu hk hL v)
  intro j
  split_ifs
  · exact le_rfl
  exact block_nonneg ⟨by linarith,by linarith⟩ _ _

theorem distant_separation (hL : 10 < L) (hv : |v| ≤ 4) {j : ℤ} (hj : j ≠ 0) :
    L/2*|(j:ℝ)| ≤ |v+(j:ℝ)*L| := by
  have ht : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have h : |(j:ℝ)*L| ≤ |v+(j:ℝ)*L| + |v| := by
    simpa using abs_sub (v+(j:ℝ)*L) v
  rw [abs_mul,abs_of_pos (by linarith : 0 < L)] at h
  linarith only [h,ht,hv,mul_le_mul_of_nonneg_right hL.le (abs_nonneg (j:ℝ))]

theorem replica_exp (ha : 1 < α) (hu : α < 2) (ha' : 0 < a) (hk : a/2 ≤ k)
    (hL : 10 < L) (h₀ : 16 ≤ a*L) (hv : |v| ≤ 4) :
    replica α L k v ≤ tailConstant (α-1) * exp (-(a*L)/16) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hk' := (half_pos ha').trans_le hk
  have hd := Band.d_pos hq
  apply hasSum_le _ (replica_hasSum ha hu hk' hL v)
    ((weightExp_summable.hasSum.mul_left (Band.d (α-1))).mul_right _)
  intro j
  by_cases hj : j = 0
  · rw [ite_eq_left hj,weightExp]
    positivity
  let V := |v+(j:ℝ)*L|
  have h₁ : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have h₂ : L/2*|(j:ℝ)| ≤ V := distant_separation hL hv hj
  have h₃ : L/2 ≤ V := (le_mul_of_one_le_right (by linarith : 0 ≤ L/2) h₁).trans h₂
  have h₄ : 0 < V := by linarith
  have h₅ : -(k*V)/2 ≤ -|(j:ℝ)| + -(a*L)/16 := by
    linarith only [mul_le_mul_of_nonneg_right hk h₄.le,
      mul_le_mul_of_nonneg_left h₂ ha'.le,mul_le_mul_of_nonneg_left h₃ ha'.le,
      mul_le_mul_of_nonneg_right h₀ (abs_nonneg (j:ℝ))]
  have hb : base (α-1) (V/2) ≤ Band.d (α-1) := by
    rw [Band.base_eq (half_pos h₄)]
    exact div_le_self hd.le (one_le_rpow (by linarith) hq.1.le)
  rw [ite_eq_right hj,block,abs_of_pos hk',weightExp,mul_assoc,← exp_add]
  apply (G_exp_le hq k h₄).trans
  rw [mul_comm]
  exact mul_le_mul hb (exp_le_exp.mpr h₅) (exp_pos _).le hd.le

end GsqgSingular.Riesz
