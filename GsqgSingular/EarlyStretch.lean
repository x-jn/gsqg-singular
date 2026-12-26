/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/EarlyStretch.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.FirstStretch

@[expose] public section

/-!
# Early triangular propagation in Lemma 6.8

A direct integrating-factor argument gives the estimate in Step 3. It avoids
an exponential loss over the long physical interval. Using g² as integrating
factor for the vertical component only costs a factor of four since the
previous almost-monotonicity bound is g(u) ≤ 2g(v) for u ≤ v.
-/
noncomputable section
namespace GsqgSingular.EarlyStretch
open GsqgSingular.MovingFrame GsqgSingular.Stretch Real Filter Set
set_option maxRecDepth 4096

variable {a B E R T t : ℝ} {g χ b : ℝ → ℝ} {v f : ℝ → ℝ × ℝ}

/-- The two equations after splitting off the unperturbed triangular shear. -/
structure Triangular (a B E : ℝ) (g χ b : ℝ → ℝ) (v f : ℝ → ℝ × ℝ) : Prop where
  time : 0 ≤ a
  nonnegB : 0 ≤ B
  nonnegE : 0 ≤ E
  pos : ∀ r ∈ Icc 0 a, 0 < g r
  ratio : ∀ r s, 0 ≤ r → r ≤ s → s ≤ a → g r ≤ 2*g s
  initial : v 0 = (1,0)
  dg : ∀ r ∈ Icc 0 a, HasDerivWithinAt g (χ r * g r) (Icc 0 a) r
  dv : ∀ r ∈ Icc 0 a, HasDerivWithinAt v
    (b r * (v r).2 + (f r).1, -2*χ r*(v r).2 + (f r).2) (Icc 0 a) r
  upper : ∀ r ∈ Icc 0 a, |b r| ≤ B
  residual : ∀ r ∈ Icc 0 a, ‖f r‖ ≤ E*‖v r‖

/-- Loss in the inhomogeneous estimate, prior to absorption. -/
def cost (a B E : ℝ) := (4*B*a+4)*a*E

namespace Triangular
variable (h : Triangular a B E g χ b v f)
include h

theorem vertical_identity {r : ℝ} (hr : r ∈ Icc 0 a) :
    HasDerivWithinAt (fun z => (g z)^2*(v z).2) ((g r)^2*(f r).2) (Icc 0 a) r := by
  have hv := (h.dv r hr).hasFDerivWithinAt.snd.hasDerivWithinAt
  apply (((h.dg r hr).pow 2).mul hv).congr_deriv
  simp
  ring

theorem vertical (hR : 0 ≤ R) (hM : ∀ r ∈ Icc 0 a, ‖v r‖ ≤ R)
    (ht : t ∈ Icc 0 a) : |(v t).2| ≤ 4*a*E*R := by
  have hE := h.nonnegE
  have ht' := h.pos _ ht
  have hsub : Icc 0 t ⊆ Icc 0 a := Icc_subset_Icc_right ht.2
  have hd (r : ℝ) (hr : r ∈ Icc 0 t) :=
    (h.vertical_identity (hsub hr)).mono hsub
  have hb (r : ℝ) (hr : r ∈ Ico 0 t) : ‖(g r)^2*(f r).2‖ ≤ (2*g t)^2*(E*R) := by
    have hr' := hsub (Ico_subset_Icc_self hr)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),← Real.norm_eq_abs]
    refine mul_le_mul (pow_le_pow_left₀ (h.pos _ hr').le
      (h.ratio r t hr.1 hr.2.le ht.2) 2) ?_ (norm_nonneg _) (sq_nonneg _)
    exact (norm_snd_le _).trans ((h.residual r hr').trans
      (mul_le_mul_of_nonneg_left (hM r hr') hE))
  have hi := norm_image_sub_le_of_norm_deriv_le_segment' hd hb t (right_mem_Icc.mpr ht.1)
  simp only [h.initial,mul_zero,sub_zero,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (sq_nonneg (g t))] at hi
  apply (mul_le_mul_iff_right₀ (show 0 < (g t)^2 by positivity)).mp
  linarith only [hi,mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ (2*g t)^2*(E*R) by positivity)]

theorem horizontal (hR : 0 ≤ R) (hM : ∀ r ∈ Icc 0 a, ‖v r‖ ≤ R)
    (ht : t ∈ Icc 0 a) : |(v t).1-1| ≤ cost a B E*R := by
  have hE := h.nonnegE
  have hB := h.nonnegB
  have ha := h.time
  have hd (r : ℝ) (hr : r ∈ Icc 0 a) : HasDerivWithinAt (fun z => (v z).1)
      (b r*(v r).2+(f r).1) (Icc 0 a) r := by
    apply (h.dv _ hr).hasFDerivWithinAt.fst.hasDerivWithinAt.congr_deriv
    simp
  have hb (r : ℝ) (hr : r ∈ Ico 0 a) : ‖b r*(v r).2+(f r).1‖ ≤ B*(4*a*E*R)+E*R := by
    have hr' := Ico_subset_Icc_self hr
    apply (norm_add_le _ _).trans
    rw [Real.norm_eq_abs,abs_mul]
    exact add_le_add (mul_le_mul (h.upper _ hr') (h.vertical hR hM hr') (abs_nonneg _) hB)
      ((norm_fst_le _).trans ((h.residual r hr').trans
        (mul_le_mul_of_nonneg_left (hM r hr') hE)))
  have hi := norm_image_sub_le_of_norm_deriv_le_segment' hd hb t ht
  simp only [h.initial,sub_zero,Real.norm_eq_abs] at hi
  unfold cost
  linarith only [hi,mul_le_mul_of_nonneg_left ht.2
    (show 0 ≤ B*(4*a*E*R)+E*R by positivity),show 0 ≤ a*E*R by positivity]

theorem forced (hR : 0 ≤ R) (hM : ∀ r ∈ Icc 0 a, ‖v r‖ ≤ R)
    (ht : t ∈ Icc 0 a) : ‖v t-(1,0)‖ ≤ cost a B E*R := by
  change max |(v t).1-1| |(v t).2-0| ≤ _
  rw [sub_zero]
  apply max_le (h.horizontal hR hM ht)
  have hE := h.nonnegE
  have hB := h.nonnegB
  apply (h.vertical hR hM ht).trans
  unfold cost
  linarith only [show 0 ≤ B*a^2*E*R by positivity]

theorem absorb (hsmall : cost a B E ≤ 1/2) :
    ∀ r ∈ Icc 0 a, ‖v r-(1,0)‖ ≤ 2*cost a B E := by
  have ha := h.time
  have hE := h.nonnegE
  have hB := h.nonnegB
  have hc : ContinuousOn v (Icc 0 a) := fun r hr => (h.dv _ hr).continuousWithinAt
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha) hc.norm
  have hM : ∀ r ∈ Icc 0 a, ‖v r‖ ≤ ‖v s‖ := fun _ hr => hm hr
  have hbound := h.forced (norm_nonneg (v s)) hM hs
  have htri := norm_sub_norm_le (v s) (1,0)
  have hnorm : ‖((1,0) : ℝ × ℝ)‖ = 1 := by simp
  have hR : ‖v s‖ ≤ 2 := by
    linarith only [hbound,htri,hnorm,mul_le_mul_of_nonneg_right hsmall (norm_nonneg (v s))]
  intro r hr
  apply (h.forced (norm_nonneg (v s)) hM hr).trans
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left hR (by unfold cost; positivity)

end Triangular

open GsqgSingular.FirstStretch
variable {M : ℝ → Mat} (F : Frame T M)

/-- The matrix in `ou:Mj`, with A expressed in the moving axes and P
the small error in the fixed axes. -/
def update (ν : ℝ → ℝ) (A P : ℝ → Mat) (r : ℝ) : Mat :=
  M r + ν r • (rotation (F.e r)).comp ((A r).comp (transpose (F.e r))) + P r

/-- Conjugation of the error into the relative coordinates. -/
def rotated (P : Mat) (e : ℝ × ℝ) :=
  (transpose e).comp (P.comp (rotation e))

def base (β : ℝ) : Mat :=
  (β • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0

theorem base_apply (β : ℝ) (z : ℝ × ℝ) : base β z = (β*z.2,0) := rfl

theorem update_action (ν : ℝ → ℝ) (A P : ℝ → Mat) (r : ℝ) (z : ℝ × ℝ) :
    update F ν A P r z =
      M r z + ν r • rotation (F.e r) (A r (transpose (F.e r) z)) + P r z := rfl

theorem relative_action (ν : ℝ → ℝ) (A P : ℝ → Mat) (ht : t ∈ Icc 0 T)
    (z : ℝ × ℝ) :
    relativeMatrix F (N := update F ν A P) t z =
      (MovingFrame.shear (M t) (F.e t)*z.2,-2*chi (M t) (F.e t)*z.2) +
      ν t • A t z + rotated (P t) (F.e t) z := by
  change transpose (F.e t) (update F ν A P t (rotation (F.e t) z)) -
      chi (M t) (F.e t) • z - omega (M t) (F.e t) • J z = _
  rw [update_action,map_add,map_add,map_smul,transpose_rotation (F.unit _ ht),
    transpose_rotation (F.unit _ ht),conjugation (F.trace _ ht)]
  unfold rotated
  ext <;> simp only [J_apply,ContinuousLinearMap.comp_apply,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

/-- Error after extracting the constant nilpotent part of A. -/
def residual (ν : ℝ → ℝ) (A P : ℝ → Mat) (β r : ℝ) : Mat :=
  ν r • (A r - base β) + rotated (P r) (F.e r)

theorem split_action (ν : ℝ → ℝ) (A P : ℝ → Mat) (β : ℝ) (ht : t ∈ Icc 0 T)
    (z : ℝ × ℝ) :
    relativeMatrix F (N := update F ν A P) t z =
      ((MovingFrame.shear (M t) (F.e t)+β*ν t)*z.2 + (residual F ν A P β t z).1,
        -2*chi (M t) (F.e t)*z.2 + (residual F ν A P β t z).2) := by
  have he : residual F ν A P β t z = ν t • (A t z - base β z) + rotated (P t) (F.e t) z := rfl
  rw [relative_action F ν A P ht,he,base_apply]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem rotated_bound {P : Mat} {e : ℝ × ℝ} (he : dot e e = 1) (hP : Box P E) :
    ‖rotated P e‖ ≤ 8*E := by
  have hp (x : ℝ × ℝ) : |x.1| ≤ ‖x‖ ∧ |x.2| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using And.intro (norm_fst_le x) (norm_snd_le x)
  have hc := unit_norm he
  have h₁ := (hp e).1.trans hc
  have h₂ := (hp e).2.trans hc
  have hr : Box (rotation e) 1 := by
    constructor <;> simp [entries,rotation_apply,h₁,h₂]
  have ht : Box (transpose e) 1 := by
    constructor <;> simp [entries,transpose_apply,dot,J_apply,h₁,h₂]
  have hE := (abs_nonneg _).trans hP.a
  calc
    _ ≤ ‖transpose e‖ * ‖P.comp (rotation e)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 2*1 * (2*E*(2*1)) := mul_le_mul ht.opNorm
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hP.opNorm hr.opNorm (norm_nonneg _) (by positivity))) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

variable {Q H β : ℝ} {ν : ℝ → ℝ} {A P : ℝ → Mat}

/-- Quantitative inputs on the early interval, after one has chosen the
large scale. The power 499 absorbs the constant C₅₀₀ in (S4). -/
structure Early (F : Frame T M) (ν : ℝ → ℝ) (A P : ℝ → Mat) (β Q H a : ℝ) : Prop where
  nonneg : 0 ≤ a
  time : a ≤ T
  length : T ≤ Q
  large : 16 ≤ Q
  scale : H ≤ Q^3
  beta : 0 ≤ β ∧ β ≤ Q
  past : ∀ r s, 0 ≤ r → r ≤ s → s ≤ T → F.g r ≤ 2*F.g s
  norm : ∀ r ∈ Icc 0 a, ‖M r‖ ≤ Q*H
  speed : ∀ r ∈ Icc 0 a, |ν r| ≤ 4*H
  s4 : ∀ r ∈ Icc 0 a, Box (A r - base β) ((Q⁻¹)^499)
  perturb : ∀ r ∈ Icc 0 a, Box (P r) ((Q⁻¹)^500)

namespace Early
variable {F} (h : Early F ν A P β Q H a)
include h

theorem B_bound (ht : t ∈ Icc 0 a) :
    |MovingFrame.shear (M t) (F.e t) + β*ν t| ≤ Q^5 := by
  have hQ : 0 < Q := by linarith [h.large]
  have ht' := Icc_subset_Icc_right h.time ht
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg h.beta.1]
  have hm := (shear_opNorm (M t) (F.unit _ ht')).trans
    (mul_le_mul_of_nonneg_left (h.norm t ht) (by norm_num))
  have hn := mul_le_mul h.beta.2 (h.speed _ ht) (abs_nonneg _) hQ.le
  linarith only [hm,hn,mul_le_mul_of_nonneg_left h.scale hQ.le,
    mul_le_mul_of_nonneg_right h.large (show 0 ≤ Q^4 by positivity),show 0 < Q^4 by positivity]

theorem residual_bound (ht : t ∈ Icc 0 a) : ‖residual F ν A P β t‖ ≤ (Q⁻¹)^495 := by
  have hQ : 0 < Q := by linarith [h.large]
  have ht' := Icc_subset_Icc_right h.time ht
  have hm := rotated_bound (F.unit _ ht') (h.perturb _ ht)
  have htQ : Q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.large])
  unfold residual
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ 4*Q^3 * (2*(Q⁻¹)^499) + 8*(Q⁻¹)^500 := add_le_add
      (mul_le_mul ((h.speed _ ht).trans
        (mul_le_mul_of_nonneg_left h.scale (by norm_num))) (h.s4 _ ht).opNorm
          (norm_nonneg _) (by positivity)) hm
    _ ≤ 8*(Q⁻¹)^496 + 8*(Q⁻¹)^496 := add_le_add
      (le_of_eq (by field_simp; norm_num))
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) htQ
        (by norm_num)) (by norm_num))
    _ ≤ Q*(Q⁻¹)^496 := by
      linarith only [mul_le_mul_of_nonneg_right h.large
        (show 0 ≤ (Q⁻¹)^496 by positivity)]
    _ = _ := by field_simp

theorem system (G : Frame T (update F ν A P)) :
    Triangular a (Q^5) ((Q⁻¹)^495) F.g (fun r => chi (M r) (F.e r))
      (fun r => MovingFrame.shear (M r) (F.e r) + β*ν r)
      (relative F G) (fun r => residual F ν A P β r (relative F G r)) := by
  have hQ : 0 < Q := by linarith [h.large]
  have hs : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc_right h.time
  refine ⟨h.nonneg,by positivity,by positivity,fun _ ht => F.positive _ (hs ht),
    fun u t hu hut ht => h.past u t hu hut (ht.trans h.time),
    relative_start F G,fun _ ht => (F.dg _ (hs ht)).mono hs,?_,fun _ ht => h.B_bound ht,?_⟩
  · intro r hr
    exact ((relative_deriv F G (hs hr)).mono hs).congr_deriv (split_action F _ _ _ β (hs hr) _)
  · intro r hr
    exact ((residual F ν A P β r).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h.residual_bound hr) (norm_nonneg _))

theorem cost_bound : cost a (Q^5) ((Q⁻¹)^495) ≤ (Q⁻¹)^480 := by
  have hQ : 0 < Q := by linarith [h.large]
  have hQ₁ : 1 ≤ Q := by linarith [h.large]
  have ha := h.time.trans h.length
  have hi := h.nonneg
  have hpow : 1 ≤ Q^6 := one_le_pow₀ hQ₁
  have he : 4*Q^5*a+4 ≤ 8*Q^6 := by
    linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ Q^5 by positivity),hpow]
  calc
    _ ≤ 8*Q^6*Q*(Q⁻¹)^495 := mul_le_mul_of_nonneg_right
      (mul_le_mul he ha hi (by positivity)) (by positivity)
    _ ≤ Q*Q^6*Q*(Q⁻¹)^495 := by
      gcongr
      linarith [h.large]
    _ = (Q⁻¹)^487 := by field_simp
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hQ₁) (by norm_num)

theorem close (G : Frame T (update F ν A P)) :
    ∀ r ∈ Icc 0 a, ‖relative F G r-(1,0)‖ ≤ 2*(Q⁻¹)^480 := by
  have hQ : 0 < Q := by linarith [h.large]
  have hi : Q⁻¹ ≤ 1/2 := (inv_le_iff_one_le_mul₀ hQ).mpr (by linarith [h.large])
  have hl : (Q⁻¹)^480 ≤ 1/2 := (pow_le_of_le_one (inv_nonneg.mpr hQ.le)
    (hi.trans (by norm_num)) (by norm_num : (480:ℕ) ≠ 0)).trans hi
  intro r hr
  exact ((h.system G).absorb (h.cost_bound.trans hl) _ hr).trans
    (mul_le_mul_of_nonneg_left h.cost_bound (by norm_num))

end Early

/-- Operator bound for the triangular term generated by the old field. -/
theorem old_bound {N : Mat} {e : ℝ × ℝ} (he : dot e e = 1) (z : ℝ × ℝ) :
    ‖(MovingFrame.shear N e * z.2,-2*chi N e * z.2)‖ ≤ 4*‖N‖*‖z‖ := by
  have hχ : |chi N e| ≤ 2*‖N‖ := by
    apply (dot_matrix N e e).trans
    apply (mul_le_of_le_one_right (by positivity) (unit_norm he)).trans
    exact mul_le_of_le_one_right (by positivity) (unit_norm he)
  have hz : |z.2| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le z
  change max |MovingFrame.shear N e * z.2| |-2*chi N e * z.2| ≤ _
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact max_le (mul_le_mul (shear_opNorm N he) hz (abs_nonneg _) (by positivity))
    (mul_le_mul (by linarith) hz (abs_nonneg _) (by positivity))

/-- Difference between the actual rescaled relative matrix and the strip
datum. This identifies the perturbation used in Step 4 from the two fields. -/
theorem scaled_difference (ht : t ∈ Icc 0 T) (hn : 0 < ν t) (hP : Box (P t) E) :
    ‖(ν t)⁻¹ • relativeMatrix F (N := update F ν A P) t - A t‖ ≤
      (ν t)⁻¹ * (4*‖M t‖ + 8*E) := by
  have hE := (abs_nonneg _).trans hP.a
  have hu := F.unit _ ht
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  let p := (MovingFrame.shear (M t) (F.e t)*z.2,-2*chi (M t) (F.e t)*z.2)
  have he : ((ν t)⁻¹ • relativeMatrix F (N := update F ν A P) t - A t) z =
    (ν t)⁻¹ • (p + rotated (P t) (F.e t) z) := by
    change (ν t)⁻¹ • relativeMatrix F (N := update F ν A P) t z - A t z = _
    rw [relative_action F ν A P ht,smul_add,smul_add,inv_smul_smul₀ hn.ne',smul_add]
    unfold p
    abel
  rw [he,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_add_le _ _).trans (add_le_add (old_bound hu z)
    (((rotated (P t) (F.e t)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (rotated_bound hu hP) (norm_nonneg _))))

theorem box_of_norm {N : Mat} (he : ‖N‖ ≤ E) : Box N E := by
  have h1 : ‖N (1,0)‖ ≤ E := (N.le_opNorm _).trans (by simpa)
  have h2 : ‖N (0,1)‖ ≤ E := (N.le_opNorm _).trans (by simpa)
  constructor
  all_goals rw [← Real.norm_eq_abs]
  · exact (norm_fst_le _).trans h1
  · exact (norm_fst_le _).trans h2
  · exact (norm_snd_le _).trans h1
  · exact (norm_snd_le _).trans h2

variable {L c C freq₀ : ℝ}

/-- The old gradient and the perturbation enter only via this scale budget. -/
theorem scaled_box (ht : t ∈ Icc 0 T) (hH : 0 < H) (hn : H/2 ≤ ν t)
    (hP : Box (P t) E) (hsmall : 8*‖M t‖+16*E ≤ H*(L⁻¹)^400) :
    Box ((ν t)⁻¹ • relativeMatrix F (N := update F ν A P) t - A t) ((L⁻¹)^400) := by
  have hp : 0 < ν t := by linarith
  apply box_of_norm
  apply (scaled_difference F ht hp hP).trans
  rw [inv_mul_le_iff₀ hp]
  linarith only [hsmall,mul_le_mul_of_nonneg_right hn (show 0 ≤ (L⁻¹)^400 by positivity)]

variable {s₀ : ℝ} {clock : ℝ → ℝ}

/-- The inverse clock maps strip time to physical time. The upper and lower
bounds on ν are needed only on this terminal interval. -/
structure Clock (s₀ a T H : ℝ) (clock ν : ℝ → ℝ) : Prop where
  start : clock s₀ = a
  finish : clock 0 = T
  origin : s₀ ≤ 0
  maps : MapsTo clock (Icc s₀ 0) (Icc 0 T)
  speed : ∀ s ∈ Icc s₀ 0, H/2 ≤ ν (clock s) ∧ ν (clock s) ≤ H
  deriv : ∀ s ∈ Icc s₀ 0,
    HasDerivWithinAt clock ((ν (clock s))⁻¹) (Icc s₀ 0) s

/-- Pointwise late bounds from (S4) and the old frame. -/
structure LateData (M A P : ℝ → Mat) (clock : ℝ → ℝ) (s₀ c C freq₀ L E H : ℝ) : Prop where
  trace : ∀ s ∈ Icc s₀ 0, traceless (A (clock s))
  upper : ∀ s ∈ Icc s₀ 0,
    c ≤ (entries (A (clock s))).b ∧ (entries (A (clock s))).b ≤ C
  diag : ∀ s ∈ Icc s₀ 0,
    |(entries (A (clock s))).a| ≤ C*wave L⁻¹ freq₀ s + (L⁻¹)^400
  lower : ∀ s ∈ Icc s₀ 0,
    c*wave L⁻¹ freq₀ s - (L⁻¹)^400 ≤ (entries (A (clock s))).c ∧
    (entries (A (clock s))).c ≤ C*wave L⁻¹ freq₀ s + (L⁻¹)^400
  perturb : ∀ s ∈ Icc s₀ 0, Box (P (clock s)) E
  budget : ∀ s ∈ Icc s₀ 0, 8*‖M (clock s)‖+16*E ≤ H*(L⁻¹)^400

variable (G : Frame T (update F ν A P))

theorem entry_budget (hQ : 16 ≤ Q) (hL : 0 < L) (hLQ : L ≤ Q) :
    2*(Q⁻¹)^480 ≤ 1/2 ∧ 2*(Q⁻¹)^480 ≤ (L⁻¹)^400/2 := by
  have hp : 0 < Q := by linarith
  have hi : Q⁻¹ ≤ 1/4 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
  have hin := inv_pos.mpr hp
  have h1 := hi.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  constructor
  · have h' := pow_le_of_le_one hin.le h1 (by norm_num : (480:ℕ) ≠ 0)
    linarith
  · have h₂ : (Q⁻¹)^400 ≤ (L⁻¹)^400 :=
      pow_le_pow_left₀ hin.le (by simpa only [one_div] using one_div_le_one_div_of_le hL hLQ) 400
    have h₃ := (pow_le_of_le_one hin.le h1 (by norm_num : (80:ℕ) ≠ 0)).trans hi
    calc
      _ = 2*((Q⁻¹)^400*(Q⁻¹)^80) := by ring
      _ ≤ 2*((L⁻¹)^400*(1/4)) := mul_le_mul_of_nonneg_left
        (mul_le_mul h₂ h₃ (by positivity) (by positivity)) (by norm_num)
      _ = _ := by ring

/-- The real relative coordinates satisfy the complete rescaled problem,
with their entry values supplied by the early estimate. -/
theorem problem (he : Early F ν A P β Q H a) (hclock : Clock s₀ a T H clock ν)
    (hdata : LateData M A P clock s₀ c C freq₀ L E H)
    (hH : 0 < H) (hL : 0 < L) (hLQ : L ≤ Q) :
    Problem s₀ c C freq₀ L⁻¹
      (fun s => entries ((ν (clock s))⁻¹ • relativeMatrix F (N := update F ν A P) (clock s)))
      (fun s => (relative F G (clock s)).1) (fun s => (relative F G (clock s)).2) := by
  have hi := he.close G a (right_mem_Icc.mpr he.nonneg)
  have hb := entry_budget he.large hL hLQ
  refine ⟨relative_system F G hclock.maps hclock.deriv,?_,?_,?_⟩
  · intro s hs
    have hk := scaled_box F (A := A) (hclock.maps hs) hH (hclock.speed _ hs).1
      (hdata.perturb _ hs) (hdata.budget _ hs)
    exact ⟨entries (A (clock s)),hdata.trace _ hs,hdata.upper _ hs,
      hdata.diag _ hs,hdata.lower _ hs,hk.a,hk.b,hk.c,hk.d⟩
  · rw [hclock.start,← Real.norm_eq_abs]
    exact (norm_fst_le _).trans (hi.trans hb.1)
  · rw [hclock.start,← Real.norm_eq_abs]
    have h₂ := (norm_snd_le _).trans (hi.trans hb.2)
    simpa using h₂

/-- The loss in the late logarithmic comparison is at most half the
budget in (M1), leaving slack for passage through the joining time. -/
theorem late_floor {x y r : ℝ → ℝ} {D : ℝ → Entries} {K κ u U m t d : ℝ}
    (h : Late s₀ 0 c C K κ u U m t D r x y) (hd : 0 ≤ d)
    (hi : 1-d ≤ x s₀) {s : ℝ} (hs : s ∈ Icc s₀ 0) :
    1-d-t^10/2 ≤ length (x s) (y s) := by
  have ht := h.small.pos
  have hC := h.consts.Cpos
  have h₁ := h.strip.log_floor le_rfl hs.1 hs.2 h.positive _
    (fun v hv => h.strip.neg_cost (pow_nonneg ht.le 350) (Icc_subset_Icc_right hs.2 hv)
      (h.floor v (Icc_subset_Icc_right hs.2 hv)))
  have h₂ := h.small.ratio_cost h.consts h.time_hi
  have h₃ := mul_le_mul_of_nonneg_left hs.2
    (show 0 ≤ 2*C*t^78+4*t^400+2*C*t^350 by positivity)
  have he : log (x s₀) + -(t^10/2) ≤ log (x s) := by
    linarith only [h₁,h₂,h₃,sq_nonneg (2*K*t^39)]
  have hp := h.positive _ hs
  have h₄ : 1-t^10/2 ≤ exp (-(t^10/2)) := by linarith [Real.add_one_le_exp (-(t^10/2))]
  have h₅ : 0 ≤ 1-t^10/2 := by
    linarith [pow_le_one₀ ht.le h.small.one (n:=10)]
  have h₆ := (Real.exp_le_exp.mpr he)
  rw [Real.exp_add,Real.exp_log h.strip.start,Real.exp_log hp] at h₆
  calc
    _ ≤ (1-d)*(1-t^10/2) := by linarith only [show 0 ≤ d*t^10 by positivity]
    _ ≤ x s₀ * exp (-(t^10/2)) := mul_le_mul hi h₄ h₅ h.strip.start.le
    _ ≤ x s := h₆
    _ ≤ _ := by
      rw [length,Real.le_sqrt hp.le (by positivity)]
      exact le_add_of_nonneg_right (sq_nonneg _)

theorem early_length {z : ℝ × ℝ} {d : ℝ} (he : ‖z-(1,0)‖ ≤ d) :
    1-d ≤ z.1 ∧ 1-d ≤ length z.1 z.2 ∧ length z.1 z.2 ≤ 1+2*d := by
  have hx : |z.1-1| ≤ d := (norm_fst_le _).trans he
  have hy : |z.2| ≤ d := by
    have h := (norm_snd_le _).trans he
    simpa using h
  have hd := (abs_nonneg _).trans hy
  have hm := abs_le.mp hx
  have hl : |z.1| ≤ 1+d := abs_le.mpr (by constructor <;> linarith)
  refine ⟨by linarith,?_,?_⟩
  · apply le_trans (show 1-d ≤ z.1 by linarith)
    apply (le_abs_self _).trans
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · rw [length,Real.sqrt_le_iff]
    refine ⟨by linarith,?_⟩
    linarith only [sq_le_sq.mpr (hl.trans (le_abs_self _)),
      sq_le_sq.mpr (hy.trans (le_abs_self _)),hd,sq_nonneg d]

theorem mixed_budget {d e : ℝ} (hp : 0 ≤ d) (hd : d ≤ e/16)
    (h₁ : e ≤ 1/4) : 1+2*d ≤ (1+e)*(1-d-e/2) := by
  have he : 0 ≤ e := by linarith
  linarith only [hd,he,mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₁ he]

theorem Clock.preimage (h : Clock s₀ a T H clock ν)
    {s u : ℝ} (hs : s ∈ Icc s₀ 0) (hu : u ∈ Icc a (clock s)) :
    ∃ v ∈ Icc s₀ s, clock v = u := by
  have hc : ContinuousOn clock (Icc s₀ 0) := fun z hz => (h.deriv _ hz).continuousWithinAt
  apply intermediate_value_Icc hs.1 (hc.mono (Icc_subset_Icc_right hs.2))
  rw [h.start]
  exact hu

theorem join_small (hL : 16 ≤ L) (hLQ : L ≤ Q) :
    2*(Q⁻¹)^480 ≤ (L⁻¹)^10/16 ∧ (L⁻¹)^10 ≤ 1/4 := by
  have hl : 0 < L := by linarith
  have hq : 0 < Q := hl.trans_le hLQ
  have hi : Q⁻¹ ≤ L⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hl hLQ
  have hm : L⁻¹ ≤ 1/16 := (inv_le_iff_one_le_mul₀ hl).mpr (by linarith)
  have h₁ := hm.trans (by norm_num : (1:ℝ)/16 ≤ 1)
  constructor
  · have hsmall : (Q⁻¹)^470 ≤ 1/32 := by
      apply (pow_le_pow_of_le_one (by positivity) (hi.trans h₁)
        (show 2 ≤ 470 by norm_num)).trans
      exact (pow_le_pow_left₀ (by positivity) (hi.trans hm) 2).trans (by norm_num)
    calc
      _ = 2*((Q⁻¹)^10*(Q⁻¹)^470) := by ring
      _ ≤ 2*((L⁻¹)^10*(1/32)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hi 10) hsmall
          (by positivity) (by positivity)) (by norm_num)
      _ = _ := by ring
  · exact (pow_le_of_le_one (by positivity) h₁ (by norm_num : (10:ℕ) ≠ 0)).trans
      (hm.trans (by norm_num))

def relLength (v : ℝ) := length (relative F G v).1 (relative F G v).2

/-- This is the actual late strip in the rescaled clock, with the entries
computed from the two frames. -/
def MainStrip (clock : ℝ → ℝ) (s₀ c C K κ u U m L freq₀ : ℝ) :=
  Late s₀ 0 c C K κ u U m L⁻¹
    (fun s => entries ((ν (clock s))⁻¹ • relativeMatrix F (N := update F ν A P) (clock s)))
    (wave L⁻¹ freq₀) (fun s => (relative F G (clock s)).1) (fun s => (relative F G (clock s)).2)

variable {K κ u U m : ℝ}

/-- Global comparison on [0,T], including times on opposite sides of the
join. Only one factor 1+L⁻¹⁰ is spent across that join. -/
theorem global_ratio (he : Early F ν A P β Q H a) (hclock : Clock s₀ a T H clock ν)
    (hlate : MainStrip F G clock s₀ c C K κ u U m L freq₀)
    (hL : 16 ≤ L) (hLQ : L ≤ Q)
    {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w ≤ T) :
    relLength F G v ≤ (1+(L⁻¹)^10)*relLength F G w := by
  have hLp : 0 < L := by linarith
  have hQp := hLp.trans_le hLQ
  have hd : 0 ≤ 2*(Q⁻¹)^480 := by positivity
  have hm : 0 ≤ 1+(L⁻¹)^10 := by positivity
  rcases le_total v a with hve|hvl
  · obtain ⟨hjoin,hsmall⟩ := join_small hL hLQ
    have hu := (early_length (he.close G v ⟨hv,hve⟩)).2.2
    apply (hu.trans (mixed_budget hd hjoin hsmall)).trans
    apply mul_le_mul_of_nonneg_left _ hm
    rcases le_total w a with hwe|hwl
    · exact (sub_le_self _ (by positivity)).trans
        (early_length (he.close G w ⟨hv.trans hvw,hwe⟩)).2.1
    · obtain ⟨s,hs,rfl⟩ := hclock.preimage (right_mem_Icc.mpr hclock.origin)
        (show w ∈ Icc a (clock 0) from ⟨hwl,hw.trans_eq hclock.finish.symm⟩)
      apply late_floor hlate hd _ hs
      rw [hclock.start]
      exact (early_length (he.close G _ (right_mem_Icc.mpr he.nonneg))).1
  · obtain ⟨s,hs,hsw⟩ := hclock.preimage (right_mem_Icc.mpr hclock.origin)
      (show w ∈ Icc a (clock 0) from ⟨hvl.trans hvw,hw.trans_eq hclock.finish.symm⟩)
    obtain ⟨r,hr,hrv⟩ := hclock.preimage hs ⟨hvl,hvw.trans_eq hsw.symm⟩
    rw [← hrv,← hsw]
    exact Late.ratio hlate hr.1 hr.2 hs.2

theorem transfer (he : Early F ν A P β Q H a) (hclock : Clock s₀ a T H clock ν)
    (hlate : MainStrip F G clock s₀ c C K κ u U m L freq₀)
    (hL : 16 ≤ L) (hLQ : L ≤ Q) {p : ℝ} (hp : 0 ≤ p)
    (hold : ∀ v w, 0 ≤ v → v ≤ w → w ≤ T → F.g v ≤ p*F.g w) :
    (∀ v w, 0 ≤ v → v ≤ w → w ≤ T → G.g v ≤ p*(1+(L⁻¹)^10)*G.g w) ∧
    (∀ v ∈ Icc 0 T, F.g v/2 ≤ G.g v) := by
  have hr {v w : ℝ} := global_ratio (v:=v) (w:=w) F G he hclock hlate hL hLQ
  constructor
  · intro v w hv hvw hw
    exact transfer_ratio F G ⟨hv,hvw.trans hw⟩ ⟨hv.trans hvw,hw⟩ hp
      (hold v w hv hvw hw) (hr hv hvw hw)
  · intro v hv
    exact length_floor F G hv ((join_small hL hLQ).2.trans (by norm_num)) (hr le_rfl hv.1 hv.2)

variable {f₀ f₁ c₀ : ℝ}

/-- Constants are fixed before c₀ and τ. -/
abbrev Uniform (c C K κ f₀ f₁ : ℝ) :=
  Constants c C K κ (window f₁) (max 1 (1/f₀)) (Real.exp (-1))

structure Threshold (c C K κ f₀ f₁ c₀ L : ℝ) : Prop where
  large : 16 ≤ L
  small : Small c C K κ (window f₁) (max 1 (1/f₀)) (Real.exp (-1)) L⁻¹
  err : (L⁻¹)^400 ≤ c/2
  duration : L⁻¹ ≤ c₀

theorem large_scales (hu : Uniform c C K κ f₀ f₁) (hc₀ : 0 < c₀) :
    ∀ᶠ L : ℝ in atTop, Threshold c C K κ f₀ f₁ c₀ L := by
  have he : ∀ᶠ z : ℝ in nhds (0:ℝ), z^400 < c/2 := by
    have h : Continuous (fun z : ℝ => z^400) := continuous_id.pow 400
    exact h.continuousAt.eventually_lt continuousAt_const (by
      have := hu.cpos
      simp
      positivity)
  filter_upwards [eventually_ge_atTop 16,small_eventually hu,
    tendsto_inv_atTop_zero.eventually he,tendsto_inv_atTop_zero.eventually (gt_mem_nhds hc₀)]
    with L hL hs hε ht
  exact ⟨hL,hs,hε.le,ht.le⟩

theorem main_strip (he : Early F ν A P β Q H a) (hclock : Clock s₀ a T H clock ν)
    (hdata : LateData M A P clock s₀ c C freq₀ L E H)
    (hu : Uniform c C K κ f₀ f₁) (hl : Threshold c C K κ f₀ f₁ c₀ L)
    (hH : 0 < H) (hLQ : L ≤ Q) (hc₀ : c₀ ≤ 1)
    (hf₀ : 0 < f₀) (hf : f₀ ≤ freq₀) (hf' : freq₀ ≤ f₁)
    (hs : s₀ = -(c₀*L^41/freq₀)) :
    MainStrip F G clock s₀ c C K κ (window f₁) (max 1 (1/f₀)) (Real.exp (-1)) L freq₀ := by
  have hL := inv_pos.mp hl.small.pos
  have hp := problem F G he hclock hdata hH hL hLQ
  apply hp.late hu hl.small hl.err hl.duration hc₀ hf₀ hf hf' (Or.inr _)
  rw [hs]
  have := hf₀.trans_le hf
  field_simp

/-- Two-sided terminal growth for the new length. -/
theorem growth (hclock : Clock s₀ a T H clock ν) (hT : 0 ≤ T)
    (hlate : MainStrip F G clock s₀ c C K κ u U m L freq₀)
    (hf₀ : 0 < f₀) (hf : f₀ ≤ freq₀) :
    F.g T * Real.exp (c*κ*u/4*L) ≤ G.g T ∧
    G.g T ≤ F.g T * Real.exp ((2*C*(1+K)/(f₀/2)+3)*L) := by
  have hL := inv_pos.mp (Late.small hlate).pos
  have hl := Late.growth_lower hlate
  have hk : f₀/2*(L⁻¹)^40 ≤ freq₀*(L⁻¹)^40/2 := by
    linarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ (L⁻¹)^40 by positivity)]
  have hh := Late.growth_upper hlate (by positivity) hk
    (fun s _ => wave_deriv (Late.small hlate).pos _ _ s)
  have hp := length_pos (Late.positive hlate 0 (right_mem_Icc.mpr hclock.origin))
    (relative F G (clock 0)).2
  rw [hclock.finish] at hp
  rw [hclock.finish,div_inv_eq_mul] at hl hh
  rw [relative_length F G (right_mem_Icc.mpr hT)]
  have hpos := (F.positive T (right_mem_Icc.mpr hT)).le
  exact ⟨mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le hp).mp hl) hpos,
    mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp hp).mp hh) hpos⟩


/-- The concrete perturbation budget from `ou:scales`. -/
theorem perturb_budget (hQ : 0 < Q)
    (hq : Q^500 ≤ Real.exp (L ^ (1/10 : ℝ))) :
    error L/2 ≤ (Q⁻¹)^500 := by
  have he : error L ≤ (Q⁻¹)^500 := by
    rw [error,Real.exp_neg,inv_pow]
    exact one_div_le_one_div_of_le (by positivity) hq |>.trans_eq (one_div _) |>.trans'
      (one_div _).symm.le
  linarith only [he,show 0 < error L from Real.exp_pos _]

theorem old_budget {CH Hp : ℝ} (hL : 16 ≤ L) (hCH : CH ≤ L) (hQ : L^402 ≤ Q)
    (hHp : 1 ≤ Hp) (hH : H = Q * Hp)
    (hn : ‖M t‖ ≤ CH*Hp) (he : E ≤ 1) :
    8*‖M t‖+16*E ≤ H*(L⁻¹)^400 := by
  have hp : 0 < L := by linarith
  have hp' := zero_lt_one.trans_le hHp
  have h₁ := mul_le_mul_of_nonneg_right hQ hp'.le
  calc
    _ ≤ (8*L+16)*Hp := by
      linarith only [he,hn,mul_le_mul_of_nonneg_right hCH hp'.le,hHp]
    _ ≤ L^2*Hp := by
      apply mul_le_mul_of_nonneg_right _ hp'.le
      nlinarith only [hL]
    _ = L^402*Hp*(L⁻¹)^400 := by field_simp
    _ ≤ _ := by rw [hH]; exact mul_le_mul_of_nonneg_right h₁ (by positivity)

/-- The original early inputs suffice with fixed powers, involving the
500th bound from (S4) and the 500th exponential scale comparison. -/
theorem build_early {C₅₀₀ : ℝ}
    (ha : 0 ≤ a) (haT : a ≤ T) (hT : T ≤ Q)
    (hQ : 16 ≤ Q) (hH : H ≤ Q^3) (hb : 0 ≤ β ∧ β ≤ Q)
    (hp : ∀ r s, 0 ≤ r → r ≤ s → s ≤ T → F.g r ≤ 2*F.g s)
    (hm : ∀ r ∈ Icc 0 a, ‖M r‖ ≤ Q*H)
    (hv : ∀ r ∈ Icc 0 a, |ν r| ≤ 4*H)
    (hC : C₅₀₀ ≤ Q) (hs4 : ∀ r ∈ Icc 0 a, Box (A r - base β) (C₅₀₀*(Q⁻¹)^500))
    (hp' : ∀ r ∈ Icc 0 a, Box (P r) (error L/2))
    (hcomp : Q^500 ≤ Real.exp (L ^ (1/10 : ℝ))) :
    Early F ν A P β Q H a := by
  have hq : 0 < Q := by linarith
  refine ⟨ha,haT,hT,hQ,hH,hb,hp,hm,hv,fun r hr => (hs4 r hr).mono ?_,
    fun r hr => (hp' r hr).mono (perturb_budget hq hcomp)⟩
  calc
    _ ≤ Q*(Q⁻¹)^500 := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by field_simp

/-- Recover the two terminal rates and (M3) for the true perturbed
matrix N using the old frame. No angular coordinates are chosen. -/
theorem terminal_rates (hclock : Clock s₀ a T H clock ν)
    (hlate : MainStrip F G clock s₀ c C K κ u U m L freq₀)
    {s : ℝ} (hs : s ∈ Icc (0-u/(L⁻¹)^40) 0)
    (hH : 0 < H) (hχ : 0 ≤ chi (M (clock s)) (F.e (clock s)))
    (hχ' : chi (M (clock s)) (F.e (clock s)) ≤ H*(L⁻¹)^100) :
    let N := update F ν A P (clock s)
    let e := G.e (clock s)
    c*κ/8*(H*(L⁻¹)^39) ≤ chi N e ∧
      chi N e ≤ (1+3*c*κ/16+4*C*K)*(H*(L⁻¹)^39) ∧
    c*H/16 ≤ MovingFrame.shear N e ∧
      MovingFrame.shear N e ≤ H*(2*C+c*κ/8) ∧ c*H/64 ≤ ‖N‖ := by
  have ht := (Late.small hlate).pos
  have hu := (Late.consts hlate).upos
  have hs' : s ∈ Icc s₀ 0 :=
    ⟨by linarith [Late.time_lo hlate, hs.1,show 0 ≤ u/(L⁻¹)^40 by positivity],hs.2⟩
  have hv := hclock.maps hs'
  have hn := hclock.speed s hs'
  have hn' : 0 < ν (clock s) := by linarith [hn.1]
  have hp := Late.positive hlate s hs'
  have hphys := Late.physical hlate hs hH hn.1 hn.2 hχ hχ'
  obtain ⟨hr,hb⟩ := frame_rates F G hv hn'.ne' hp
  dsimp only at hphys
  rw [← hr,← hb] at hphys
  obtain ⟨l₁,u₁,l₂,u₂⟩ := hphys
  refine ⟨l₁,u₁,l₂,u₂,?_⟩
  linarith only [l₂,le_abs_self (MovingFrame.shear (update F ν A P (clock s)) (G.e (clock s))),
    shear_opNorm (update F ν A P (clock s)) (G.unit _ hv)]

end GsqgSingular.EarlyStretch
