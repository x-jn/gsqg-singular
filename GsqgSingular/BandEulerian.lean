/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandRows
public import GsqgSingular.BandScalar

@[expose] public section

/-!
# Eulerian scalar equation at a single horizontal frequency

The mode solves the scalar linearization on the whole vertical line.
The direct row and the background shear row are combined before
integration. Both vanish when the observation point is off the strip.
All integral and norm assertions below use ordinary Lebesgue measure.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.Band

variable {ε q R k B a : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}

def scalarRow (q k : ℝ) (b : ℝ → ℝ) (g : ℝ → ℂ) (t z : ℝ) : ℂ :=
  (-deriv b t : ℝ) • ((G q k |t-z| : ℂ) * g z) -
    (base q |t-z| * (-deriv b z) : ℝ) • g t

def scalarAction (q k B : ℝ) (b : ℝ → ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.I * (k : ℂ) * ((∫ z, scalarRow q k b g t z) - (B*t : ℝ) • g t)

def ScalarMode (q k B a : ℝ) (b : ℝ → ℝ) (g : ℝ → ℂ) : Prop :=
  Integrable g ∧ MemLp g 2 ∧ ¬ (g =ᵐ[volume] 0) ∧
  ∀ᵐ t, Integrable (scalarRow q k b g t) ∧ scalarAction q k B b g t = ((k*a : ℝ) : ℂ) * g t

theorem Bump.scalarRow_eq (h : Bump ε φ) (hε : ε ≤ 1/10) (q k : ℝ) (f : ℝ → ℂ) (t z : ℝ) :
    scalarRow q k (b φ) (scalarWave φ f) t z =
      (evenBump φ z)^2 • ((-deriv (b φ) t : ℝ) • graphRow q k f t z -
        shearRow q t z • scalarWave φ f t) := by
  rw [scalarRow,h.scalarWave_eq hε f z,(h.b_sign hε z).deriv]
  simp only [graphRow,shearRow,Complex.real_smul]
  push_cast
  ring

theorem Bump.scalarAction_eq (h : Bump ε φ) (hε : ε ≤ 1/10) (B : ℝ) {t : ℝ}
    (h₁ : Integrable (graphRow q k f t) (both (density φ)))
    (h₂ : Integrable (shearRow q t) (both (density φ)))
    (he : (∫ z, shearRow q t z ∂both (density φ)) = U (density φ) q t) :
    Integrable (scalarRow q k (b φ) (scalarWave φ f) t) ∧
    scalarAction q k B (b φ) (scalarWave φ f) t =
      (-deriv (b φ) t : ℝ) • graphAction (density φ) q k B f t := by
  let F := fun z => (-deriv (b φ) t : ℝ) • graphRow q k f t z -
        shearRow q t z • scalarWave φ f t
  have hr : scalarRow q k (b φ) (scalarWave φ f) t = fun z => (evenBump φ z)^2 • F z :=
    funext (h.scalarRow_eq hε q k f t)
  have hi : Integrable (fun z => (-deriv (b φ) t : ℝ) • graphRow q k f t z) (both (density φ)) :=
    h₁.smul (-deriv (b φ) t)
  have hj := h₂.smul_const (scalarWave φ f t)
  constructor
  · rw [hr]
    exact (h.graph_integrable hε).mp (hi.sub hj)
  rw [scalarAction,hr,← h.graph_integral hε F]
  unfold F
  rw [integral_sub hi hj,integral_smul,integral_smul_const,he,graphAction]
  simp only [scalarWave,Complex.real_smul]
  push_cast
  ring

theorem GraphMode.scalar (hm : GraphMode (density φ) q k B a f)
    (s : Scales q R ε) (h : Bump ε φ) :
    ScalarMode q k B a (b φ) (scalarWave φ f) := by
  have hp := h.probability
  refine ⟨h.scalarWave_integrable s.thin hm.1,h.scalarWave_memLp s.thin hm.1,
    h.scalarWave_ne_zero s.thin hm.2.1,?_⟩
  filter_upwards [(h.graph_ae s.thin).mp hm.2.2,
    (h.graph_ae s.thin).mp (shearRow_full s h.profile)] with t ht hu
  by_cases hw : evenBump φ t = 0
  · have hz : deriv (b φ) t = 0 := by rw [(h.b_sign s.thin t).deriv,hw]; ring
    have hzero : scalarWave φ f t = 0 := by simp [scalarWave,hz]
    have hr : scalarRow q k (b φ) (scalarWave φ f) t = 0 := by
      funext z
      simp [scalarRow,hz,hzero]
    simp [scalarAction,hr,hzero]
  obtain ⟨hi,he⟩ := h.scalarAction_eq s.thin B (ht hw).1 (hu hw).1 (hu hw).2
  refine ⟨hi,?_⟩
  rw [he,(ht hw).2]
  simp only [scalarWave,Complex.real_smul]
  ring

theorem Mode.scalar {x y : Space (density φ)} (hm : Mode (density φ) q k B a x y)
    (s : Scales q R ε) (h : Bump ε φ) (hx : x ≠ 0) :
    ScalarMode q k B a (b φ) (scalarWave φ (parity x y)) := by
  have hp := h.probability
  exact (hm.graph s h.profile hx).scalar s h

end GsqgSingular.Band
