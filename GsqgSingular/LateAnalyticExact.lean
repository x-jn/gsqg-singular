/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticPhysical

@[expose] public section

/-!
# The exact increment before division by the clock speed
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph GraphLevel

variable {P : Moving} {G : Grid} {K α ε ν β l : ℝ} {φ : ℝ → ℝ} {m : ℕ}
    (w : Propagator.StripProfile α ε φ) (hr : P.r₀ ≤ 1) (Bhat : C(P.Time,ℝ))
    {E₀ E₁ : P.Paths G K (domain ε) m → P.Paths G K (domain ε) m}
    {f v : P.Paths G K (domain ε) m} {s : P.Time} {Ψ Ψb : Field}

/-- A centered old exterior map is sufficient. Its centering term is
allowed to depend on x because it cancels in the difference. -/
def Exterior (s : P.Time) (l ν : ℝ)
    (E₀ E₁ : P.Paths G K (domain ε) m → P.Paths G K (domain ε) m)
    (f v : P.Paths G K (domain ε) m) (Ψ Ψb : Field) : Prop :=
  ∀ (x : ℝ) (y : domain ε),
    Ψ (x/l,y.val + sample (f+v) s x y) - Ψb (x/l,y.val + sample f s x y) =
      ν * sample (E₀ (f+v) - E₀ f) s x y + ν * sample (E₁ (f+v)) s x y

theorem exterior_add {Ψ₁ : Field}
    (h₀ : ∀ (x : ℝ) (y : domain ε),
      Ψb (x/l,y.val + sample (f+v) s x y) - Ψb (x/l,y.val + sample f s x y) =
        ν * sample (E₀ (f+v) - E₀ f) s x y)
    (h₁ : ∀ (x : ℝ) (y : domain ε),
      Ψ₁ (x/l,y.val + sample (f+v) s x y) = ν * sample (E₁ (f+v)) s x y) :
    Exterior s l ν E₀ E₁ f v (Ψb + Ψ₁) Ψb := by
  intro x y
  rw [Pi.add_apply,add_sub_right_comm,h₀,h₁]


theorem increment_exact (hf : Capped.Hermitian f) (hv : Capped.Hermitian v)
    (hβ : β = ν * Bhat s) (he : Exterior s l ν E₀ E₁ f v Ψ Ψb)
    (x : ℝ) (y : domain ε) :
    -(β/2)*(y.val + sample (f+v) s x y)^2 + Ψ (x/l,y.val + sample (f+v) s x y) -
      (-(β/2)*(y.val + sample f s x y)^2 + Ψb (x/l,y.val + sample f s x y)) =
      ν * sample (increment w hr Bhat E₀ E₁ f v) s x y := by
  rw [sample_increment w hr Bhat E₀ E₁ hf hv,hβ,add_sub_add_comm,he x y]
  ring

theorem increment_bands (hf : Capped.Hermitian f) (hv : Capped.Hermitian v)
    (hβ : β = ν * Bhat s) (he : Exterior s l ν E₀ E₁ f v Ψ Ψb)
    (x y : ℝ) (hy : y ∈ bands ε) :
    -(β/2)*(y + Lattice.graph P.interval (f+v) ((s,x),y))^2 +
        Ψ (x/l,y + Lattice.graph P.interval (f+v) ((s,x),y)) -
      (-(β/2)*(y + Lattice.graph P.interval f ((s,x),y))^2 +
        Ψb (x/l,y + Lattice.graph P.interval f ((s,x),y))) =
      ν * Lattice.graph P.interval (increment w hr Bhat E₀ E₁ f v) ((s,x),y) :=
  increment_exact w hr Bhat hf hv hβ he x ⟨y,bands_eq_domain ε ▸ hy⟩

end GsqgSingular.LateAnalytic
