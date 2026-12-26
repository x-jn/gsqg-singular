/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceFramed
public import GsqgSingular.LateAnalyticRatio

@[expose] public section

/-!
# The transverse shear of a single timed row family
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.TrialChoice.admissibleTimes

open Scales FrameChain
open StripTimes (nextScale q epsilon)
open TimeChange (clock transverse)
open MovingProfile (RowFamily Timed)
open EarlyEnergy (Parameters)

variable {a : Parameters} {b c C₀ τ : ℝ} {m i : ℕ}
    {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
    {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
    {F : RowFamily a b i X}
    (hb : admissibleTimes a c τ b)
    (hy : ∀ x, (Y x).admissible c a.H τ i) (hf : F.f ∈ Icc a.lo a.hi)
    (h : Timed a C₀ c τ b m i Y θ P F) (hr : a.c ≤ 1)

def shearHat (x : X) : C(Icc (hb.motion hy hf h hr x).s 0,ℝ) :=
  ((hb i).2 hy hf h).shearHat (hb i).1 ⟨a.decay,hr⟩ (a.positive.trans_le hf.1) h.2.2.1 x

theorem hat_tracked (p r : ℕ) :
    LateAnalytic.RealTracked (P' := fun x => (hb.motion hy hf h hr x).clock a.α p r)
      (Icc (-(q (L b i)^2)) 0) (hb.shearHat hy hf h hr) :=
  ((hb i).2 hy hf h).hat_tracked (hb i).1 ⟨a.decay,hr⟩ (a.positive.trans_le hf.1)
    h.2.2.1 p r

theorem hat_difference (x : X) :
    ‖(hb.motion hy hf h hr x).shearPath - hb.shearHat hy hf h hr x‖ ≤ epsilon (L b i)^2 :=
  ((hb i).2 hy hf h).hat_difference (hb i).1 ⟨a.decay,hr⟩ (a.positive.trans_le hf.1)
    h.2.2.1 x


theorem hat_exact (x : X) {t : ℝ} (ht : t ∈ Icc (F.S x) (T b)) :
    hb.shearHat hy hf h hr x
      ⟨clock (T b) ((Y x).speed a.α i) t,(hb.exact hy hf h hr x ht).1⟩ =
      transverse (Y x).F t / (Y x).speed a.α i t :=
  ((hb i).2 hy hf h).hat_exact (hb i).1 ⟨a.decay,hr⟩ (a.positive.trans_le hf.1)
    h.2.2.1 x ht

theorem hat_scaled (x : X) {t : ℝ} (ht : t ∈ Icc (F.S x) (T b)) :
    transverse (Y x).F t = (Y x).speed a.α i t * hb.shearHat hy hf h hr x
      ⟨clock (T b) ((Y x).speed a.α i) t,(hb.exact hy hf h hr x ht).1⟩ :=
  ((hb i).2 hy hf h).hat_scaled (hb i).1 ⟨a.decay,hr⟩ (a.positive.trans_le hf.1)
    h.2.2.1 x ht

end GsqgSingular.TrialChoice.admissibleTimes
