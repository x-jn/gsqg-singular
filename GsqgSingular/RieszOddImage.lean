/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszReplicaGraph

@[expose] public section

/-!
# A two-power gain in the odd block

The even image sum has vanishing first derivative at the origin.
Consequently the difference of its two reflected rows has size
δ^(α+1), even at the lowest active integer. This is smaller than
the low-frequency coercivity scale δ².
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump density)

variable {α δ L x y ε R : ℝ} {n : ℤ} {φ : ℝ → ℝ}

private theorem jet_eq (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : n ≠ 0) (hx : |δ*x| ≤ 1) :
    angularJet α n δ 0 x = replica α L (δ*n) x := by
  rw [replica,periodicBlock_sharp ha hu hδ hper hn hx,angularJet,Nat.cast_zero,add_zero]

theorem angular_first_zero (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : n ≠ 0) :
    angularJet α n δ 1 0 = 0 := by
  have hd := angularJet_vertical ha hu hδ n 0 (v:=0) (by simp)
  have he : angularJet α n δ 0 =ᶠ[𝓝 0] fun x => angularJet α n δ 0 (-x) := by
    have hc : ContinuousAt (fun x => |δ*x|) 0 := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds (show |δ*0| < 1 by simp))] with x hx
    rw [jet_eq ha hu hδ hper hn (le_of_lt hx),
      jet_eq ha hu hδ hper hn (x:=-x) (by rw [mul_neg,abs_neg]; exact le_of_lt hx),
      replica,replica,periodicBlock_even,block,block,abs_neg]
  have ht := hd.comp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have hv := hd.unique (ht.congr_of_eventuallyEq he)
  simp only [mul_neg,mul_one] at hv
  linarith only [hv]

private theorem image_window (hδ : 0 < δ) (hd : δ ≤ 1/5) (hx : |x| ≤ 4) : |δ*x| ≤ 1 := by
  rw [abs_mul,abs_of_pos hδ]
  linarith [mul_le_mul_of_nonneg_left hx hδ.le]

private theorem jet₂_pos (ha : 1 < α) (hu : α < 2) : 0 < Cjet α 2 := by
  have hh := modeConstant_pos ha hu
  unfold Cjet
  positivity

theorem angular_second (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ)
    (hd : δ ≤ 1/5) (n : ℤ) (hx : |x| ≤ 4) :
    ‖angularJet α n δ 2 x‖ ≤ Cjet α 2 * δ^(α+1) := by
  rw [angularJet,show α-1+(↑(2:ℕ):ℝ) = α+1 by norm_num; ring,
    norm_mul,Real.norm_of_nonneg (rpow_pos_of_pos hδ _).le,Real.norm_eq_abs,mul_comm]
  have hw := image_window hδ hd hx
  exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans
    (unitModeJet_bound ha hu _ (v:=δ*x) (by linarith [two_le_pi]) 2)) (by positivity)

theorem angular_first (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hd : δ ≤ 1/5) (hn : n ≠ 0) (hx : |x| ≤ 4) :
    ‖angularJet α n δ 1 x‖ ≤ Cjet α 2 * δ^(α+1) * 4 := by
  have ht := (convex_Icc (-4:ℝ) 4).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=angularJet α n δ 1) (f':=angularJet α n δ 2)
    (fun z hz => (angularJet_vertical ha hu hδ n 1 (image_window hδ hd
      (abs_le.mpr hz))).hasDerivWithinAt)
    (fun z hz => angular_second ha hu hδ hd n (abs_le.mpr hz))
    (show (0:ℝ) ∈ Icc (-4:ℝ) 4 by norm_num) (abs_le.mp hx)
  rw [angular_first_zero ha hu hδ hper hn,sub_zero,sub_zero,Real.norm_eq_abs x] at ht
  have hc := jet₂_pos ha hu
  exact ht.trans (mul_le_mul_of_nonneg_left hx (by positivity))

theorem replica_difference (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hd : δ ≤ 1/5) (hn : n ≠ 0) (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
    ‖replica α L (δ*n) x - replica α L (δ*n) y‖ ≤ 32*Cjet α 2 * δ^(α+1) := by
  have ht := (convex_Icc (-4:ℝ) 4).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=angularJet α n δ 0) (f':=angularJet α n δ 1)
    (fun z hz => (angularJet_vertical ha hu hδ n 0 (image_window hδ hd
      (abs_le.mpr hz))).hasDerivWithinAt)
    (fun z hz => angular_first ha hu hδ hper hd hn (abs_le.mpr hz))
    (abs_le.mp hy) (abs_le.mp hx)
  rw [jet_eq ha hu hδ hper hn (image_window hδ hd hx),
    jet_eq ha hu hδ hper hn (image_window hδ hd hy),Real.norm_eq_abs (x-y)] at ht
  have hc := jet₂_pos ha hu
  have hxy : |x-y| ≤ 8 := (abs_sub _ _).trans (by linarith)
  exact ht.trans ((mul_le_mul_of_nonneg_left hxy (by positivity)).trans_eq (by ring))

def oddPrice (α : ℝ) := 20*Cboth α 1 + 32*Cjet α 2

theorem odd_small (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : n ≠ 0) (s : Scales (α-1) R ε) (p : Bump ε φ) :
    Small (density φ) (shearError (density φ) α L) (imageKernel α L (δ*n) 0)
      (oddPrice α * δ^(α+1)) := by
  let _ := p.probability
  have h₀ : 0 < L := by linarith [pi_pos]
  have hd : δ ≤ 1/5 := (mul_le_mul_iff_of_pos_right h₀).mp (by linarith)
  have hc := Cboth_pos ha hu 1
  have hm := jet₂_pos ha hu
  have H := image_small ha hu hL hδ hper hn s p (by norm_num : |(0:ℝ)-1| ≤ 1)
  refine ⟨by unfold oddPrice; positivity,H.diagonal,H.kernel,H.symmetric,?_,?_⟩
  · filter_upwards [p.profile.strip] with z hz
    have he := s.point hz
    have hw := shearError_bound ha hu (by linarith [s.thin]) p.profile hL
      (show |z| ≤ 3 from abs_le.mpr ⟨by linarith,by linarith⟩) 0
    rw [iteratedDeriv_zero] at hw
    rw [oddPrice,add_mul,Real.norm_eq_abs]
    refine (((le_add_of_nonneg_right (abs_nonneg _)).trans hw).trans_eq ?_).trans
      (le_add_of_nonneg_right (by positivity))
    rw [show -(α-1)-2 = -(α+1) by ring,(eq_div_iff h₀.ne').mpr hper,
      div_rpow two_pi_pos.le h₀.le,rpow_neg h₀.le,div_eq_mul_inv,mul_assoc]
  · filter_upwards [p.profile.pairs] with w hw
    obtain ⟨h₁,h₂⟩ := s.point hw.1
    obtain ⟨h₃,h₄⟩ := s.point hw.2
    have ha' : |Band.a w| ≤ 4 := by
      rw [Band.a,abs_abs]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hr : |Band.r w| ≤ 4 := abs_le.mpr ⟨by unfold Band.r; linarith,by unfold Band.r; linarith⟩
    rw [oddPrice,add_mul,imageKernel,zero_sub,neg_one_mul,← sub_eq_add_neg]
    exact (replica_difference ha hu hδ hper hd hn ha' hr).trans
      (le_add_of_nonneg_left (by positivity))

end GsqgSingular.Riesz
