/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszLatticeSpectrum

@[expose] public section

/-!
# Spectrum transfer through an invariant graph image

No closed-range property is required of the graph inclusion. For each
off-axis shift it suffices to prove the two algebraic quotient statements,
using the inverse pointwise diagonal. The ambient operators themselves
are bounded, so bijectivity is equivalent to bounded invertibility.
-/

noncomputable section
namespace GsqgSingular.Riesz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {J : E →ₗ[ℂ] F} {P : E →L[ℂ] E} {Q : F →L[ℂ] F} {z : ℂ}

structure Transfer (J : E →ₗ[ℂ] F) (P : E →L[ℂ] E) (Q : F →L[ℂ] F) (z : ℂ) : Prop where
  inj : Function.Injective J
  action : ∀ x, Q (J x) = J (P x)
  onto : ∀ f, ∃ g y, spectralShift Q z g = f + J y
  ker : ∀ g y, spectralShift Q z g = J y → ∃ x, g = J x

namespace Transfer

variable (h : Transfer J P Q z)

include h

theorem shift (x : E) : spectralShift Q z (J x) = J (spectralShift P z x) := by
  rw [spectralShift_apply,h.action,spectralShift_apply,map_sub,map_smul]

theorem bijective_iff :
    Function.Bijective (spectralShift P z) ↔ Function.Bijective (spectralShift Q z) := by
  constructor
  · intro he
    constructor
    · intro f g hh
      obtain ⟨x,hx⟩ := h.ker (f-g) 0 (by rw [map_sub,hh,sub_self,map_zero])
      have hx' : spectralShift P z x = 0 := h.inj (by rw [← h.shift,← hx,map_sub,hh,sub_self,map_zero])
      have hx₀ : x = 0 := he.1 (by rw [hx',map_zero])
      exact sub_eq_zero.mp (by rw [hx,hx₀,map_zero])
    intro f
    obtain ⟨g,y,hg⟩ := h.onto f
    obtain ⟨x,hx⟩ := he.2 y
    exact ⟨g-J x,by rw [map_sub,h.shift,hg,hx,add_sub_cancel_right]⟩
  intro hf
  constructor
  · intro x y hh
    exact h.inj (hf.1 (by rw [h.shift,h.shift,hh]))
  intro y
  obtain ⟨g,hg⟩ := hf.2 (J y)
  obtain ⟨x,rfl⟩ := h.ker g y hg
  exact ⟨x,h.inj ((h.shift _).symm.trans hg)⟩

theorem simple (hp : SimpleEigen P z) : SimpleEigen Q z := by
  obtain ⟨⟨x,hx,he,hg⟩,hj⟩ := hp
  have image (v : F) (hv : Q v = z • v) : ∃ y, v = J y ∧ P y = z • y := by
    obtain ⟨y,rfl⟩ := h.ker v 0 (by rw [spectralShift_apply,hv,sub_self,map_zero])
    exact ⟨y,rfl,h.inj (by rw [← h.action,hv,map_smul])⟩
  refine ⟨⟨J x,fun hh => hx (h.inj (hh.trans (map_zero _).symm)),
    by rw [h.action,he,map_smul],fun v hv => ?_⟩,fun v w hv hw => ?_⟩
  · obtain ⟨y,rfl,hy⟩ := image v hv
    obtain ⟨a,rfl⟩ := hg y hy
    exact ⟨a,map_smul J a x⟩
  obtain ⟨y,rfl,hy⟩ := image v hv
  obtain ⟨u,rfl⟩ := h.ker w y hw
  rw [hj y u hy (h.inj ((h.shift _).symm.trans hw)),map_zero]

variable [CompleteSpace E] [CompleteSpace F]

theorem spectrum_iff : z ∈ spectrum ℂ P ↔ z ∈ spectrum ℂ Q := by
  rw [spectrum_shift,spectrum_shift,h.bijective_iff]

end Transfer

variable [CompleteSpace E] [CompleteSpace F] {k b c d C : ℝ}

theorem BlockSpectrum.transfer (hp : BlockSpectrum P k b c d C)
    (h : ∀ z : ℂ, z.re ≠ 0 → Transfer J P Q z) : BlockSpectrum Q k b c d C := by
  refine ⟨fun z hz he => (h z hz).simple (hp.1 z hz ((h z hz).spectrum_iff.mpr he)),
    fun hk z hz => ?_,fun hk => ?_⟩
  · by_contra hn
    exact hn (hp.2.1 hk z ((h z hn).spectrum_iff.mpr hz))
  obtain ⟨r,hr,hl,he⟩ := hp.2.2 hk
  exact ⟨r,hr,hl,fun z hz => (h z hz).spectrum_iff.symm.trans (he z hz)⟩

end GsqgSingular.Riesz
