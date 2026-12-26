/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentSeries
public import GsqgSingular.OldFieldSetup

@[expose] public section

/-!
# The prescribed moving mask in a genuine frame
-/

noncomputable section
open Set
namespace GsqgSingular.BareTangent
open MovingFrame (Frame Mat transpose)

variable {S T α w d a H q : ℝ} {M : ℝ → Mat}

def moving (F : Frame S M) (α w d a : ℝ) : Parameters where
  α := α
  δ := F.δ w
  r := fun t => F.δ w t * d
  ν := fun t => -(a / (F.δ w t)^α)
  O := fun t => transpose (F.e t)

theorem moving_valid (F : Frame S M) (ha : 1 < α) (hb : α < 2)
    (hw : 0 < w) (hd : 0 < d) (hT : T ≤ S) (a : ℝ) :
    (moving F α w d a).Valid T := by
  have hs : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hT
  have hp (t) (ht : t ∈ Icc 0 T) := F.δ_pos hw (hs ht)
  have hc : ContinuousOn (F.δ w) (Icc 0 T) :=
    (show ContinuousOn (F.δ w) (Icc 0 S) from
      fun t ht => (F.dδ w ht).continuousWithinAt).mono hs
  have he : ContinuousOn F.e (Icc 0 T) :=
    (show ContinuousOn F.e (Icc 0 S) from
      fun t ht => (F.de t ht).continuousWithinAt).mono hs
  exact ⟨ha,hb,hp,hc,fun t ht => mul_pos (hp t ht) hd,hc.mul continuousOn_const,
    (continuousOn_const.div (hc.rpow_const (fun t ht => Or.inl (hp t ht).ne'))
      (fun t ht => (Real.rpow_pos_of_pos (hp t ht) _).ne')).neg,
    fun t ht => OldField.radius_transpose (F.unit t (hs ht)),
    transpose.continuous.comp_continuousOn he⟩

theorem moving_magnitude (F : Frame S M) (ha : 1 < α) (hb : α < 2)
    (hw : 0 < w) (hd : ℝ) (hT : T ≤ S)
    (hH : 0 ≤ H) (hq : 4 ≤ q) (hH' : H ≤ q^3)
    (hg : ∀ t ∈ Icc 0 T, F.g t ≤ 2 * F.g S)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    |(moving F α w hd (H*(F.δ w S)^α)).ν t| ≤ q^4 := by
  have hs : 0 ≤ S := ht.1.trans (ht.2.trans hT)
  have hs' := F.positive S (right_mem_Icc.mpr hs)
  have ht' := F.positive t (Icc_subset_Icc_right hT ht)
  have h₁ := F.δ_pos hw (right_mem_Icc.mpr hs)
  have h₂ := F.δ_pos hw (Icc_subset_Icc_right hT ht)
  have h₃ : F.δ w S / F.δ w t ≤ 2 := by
    rw [show F.δ w S / F.δ w t = F.g t / F.g S by unfold Frame.δ; field_simp]
    exact (div_le_iff₀ hs').mpr (hg t ht)
  have h₄ : (F.δ w S / F.δ w t)^α ≤ 4 := by
    refine (Real.rpow_le_rpow (by positivity) h₃ (zero_lt_one.trans ha).le).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb.le).trans ?_
    norm_num
  change |-(H * (F.δ w S)^α / (F.δ w t)^α)| ≤ _
  rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ H * (F.δ w S)^α / (F.δ w t)^α),
    mul_div_assoc,← Real.div_rpow h₁.le h₂.le]
  exact (mul_le_mul hH' (h₄.trans hq) (by positivity) (by positivity)).trans_eq
    (pow_succ q 3).symm

end GsqgSingular.BareTangent
