/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Interaction
public import GsqgSingular.Wiener

@[expose] public section

/-! # The Fourier cost of an external transport field -/

noncomputable section
open scoped ContDiff
namespace GsqgSingular.OffCenter

/-- A Wiener norm of the two real velocity components. -/
def extWeight (m : ℕ) (v : Point → Point) : ℝ :=
  ∑' k, Decay.weight k ^ (m+1) *
    (‖fourier (fun x => (v x).1) k‖ + ‖fourier (fun x => (v x).2) k‖)

def extConstant (m : ℕ) : ℝ := (2 * (m : ℝ) + 1) * 2^m

theorem extConstant_pos (m : ℕ) : 0 < extConstant m := by
  unfold extConstant
  positivity

theorem extWeight_summable (m : ℕ) {v : Point → Point} (hv : ContDiff ℝ ∞ v)
    (hp : Periodic v) :
    Summable (fun k => Decay.weight k ^ (m+1) *
      (‖fourier (fun x => (v x).1) k‖ + ‖fourier (fun x => (v x).2) k‖)) := by
  have h₁ : SmoothPeriodic (fun x => (v x).1) :=
    ⟨hv.fst, fun x n => congrArg Prod.fst (hp x n)⟩
  have h₂ : SmoothPeriodic (fun x => (v x).2) :=
    ⟨hv.snd, fun x n => congrArg Prod.snd (hp x n)⟩
  simp_rw [mul_add]
  exact (Decay.summable_fourier h₁ _).add (Decay.summable_fourier h₂ _)

theorem extWeight_nonneg (m : ℕ) (v : Point → Point) : 0 ≤ extWeight m v :=
  tsum_nonneg fun k => mul_nonneg (pow_nonneg (Decay.weight_pos k).le _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

end GsqgSingular.OffCenter
