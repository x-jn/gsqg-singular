/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartInputs
public import GsqgSingular.PreparedOldLateDefs
public import GsqgSingular.PreparedYoungPlain

@[expose] public section

/-!
# The old and young exterior potentials on the initial graph
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open StripTimes PacketBudget
open YoungStrip.Late (plain)

variable {P : Moving} {ε α K R J H M l δ : ℝ} {G : Grid} {m : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (O : Observation (domain ε) m X)

def unitStretch (P : Moving) : P.Stretch where
  lam := P.W.ω
  maxScale := 1
  large := le_rfl
  pos := P.W.ω_pos
  upper _ := le_rfl
  lower _ := (one_mul (1:ℝ)).symm.le

theorem as_plain (v : P.Paths (grid H l) (cap M l) (domain ε) m) :
    plain P.W ε M H l m v = (unitStretch P).toPlain v := by
  refine Capped.ext fun j => ?_
  exact (YoungStrip.Late.normalize_coeff v j).trans
    ((unitStretch P).coeff_toPlain v j).symm

theorem InputSize.unit {e θ : ℝ} {v : P.Paths (grid H l) (cap M l) (domain ε) m}
    (hv : InputSize P R J v) (h : Margins P R J e δ θ) :
    ‖plain P.W ε M H l m v‖ ≤ 1/256 := by
  rw [as_plain]
  have hb : (unitStretch P).maxScale^m = 1 := one_pow _
  exact hv.ordinary (unitStretch P) h (hb.trans_le h.early.1)
    (always_inScale (unitStretch P) P.J) (hb.trans_le h.late.1)

variable {f : P.Paths (grid H l) (cap M l) (domain ε) m}

theorem plain_slow {θ : ℝ} (S : P.Stretch)
    (h : Margins P R J (epsilon l) δ θ) (hs : S.maxScale^m ≤ R)
    (hf : ‖plain P.W ε M H l m f‖ ≤ epsilon l ^ 2) :
    ‖S.toPlain f‖ ≤ R * epsilon l :=
  (PreparedYoung.unit_plain S f).trans (mul_le_mul hs
    (hf.trans (pow_le_of_le_one h.early.2.1 h.small (by decide))) (norm_nonneg _) h.early.pos.le)

theorem exterior
    (h : Margins P R J (epsilon l) δ (share (ballPower α m) (nextScale l)))
    (hf : ‖plain P.W ε M H l m f‖ ≤ epsilon l ^ 2)
    {E₀ E₁ : P.Paths (grid H l) (cap M l) (domain ε) m →
      P.Paths (grid H l) (cap M l) (domain ε) m}
    (h₀ : PreparedOld.Late.Control P ε M H l m E₀)
    (h₁ : ∀ x, ‖plain P.W ε M H l m x‖ ≤ 1/64 →
      PreparedYoung.Controlled P α l m (1/32) O E₁ x)
    (v : P.Paths (grid H l) (cap M l) (domain ε) m) (hv : InputSize P R J v) :
    P.Y O (E₀ (f+v) - E₀ f) ≤ share (ballPower α m) (nextScale l) ∧
      P.Y O (E₁ (f+v)) ≤ share (ballPower α m) (nextScale l) := by
  have hf' := hf.trans ((pow_le_of_le_one h.early.2.1 h.small (by decide)).trans
    (h.tiny'.trans h.last))
  have he : ‖plain P.W ε M H l m (f+v)‖ ≤ 1/64 := by
    change ‖PreparedYoung.units P (grid H l) (cap M l) (domain ε) m (f+v)‖ ≤ 1/64
    rw [map_add]
    exact (norm_add_le ..).trans ((add_le_add hf' (hv.unit h)).trans (by norm_num))
  have hv' : ‖v‖ ≤ (epsilon l)⁻¹ := by
    refine hv.whole.trans ?_
    rw [← one_div]
    exact (le_div_iff₀ (epsilon_pos l)).mpr (h.tiny.trans (h.last.trans (by norm_num)))
  exact ⟨(h₀.start (f := f) (w := v) O (hf'.trans (by norm_num)) (he.trans (by norm_num)) hv').trans
    (h.early.direct le_rfl),(h₁ _ he).initial⟩

end GsqgSingular.LateStart
